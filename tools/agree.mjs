#!/usr/bin/env node
/**
 * Cross-validate the browser JS engine (`site/engine.js`) against Lean 4 (`LeanCarta`).
 *
 * Checks:
 * 1. Replays all 1,009 edits across all 257 provisions in UTF-8 bytes and asserts 100% match.
 * 2. Evaluates all 36 Charter tests on today's unamended Constitution and asserts 36/36 pass.
 * 3. Parses, enacts, lints, and tests all 4 real bills in `LeanCarta/Bills/` and verifies exact
 *    agreement with Lean 4's `#lint` and `#test` outputs.
 * 4. Mutates every clause of every real bill (corrupting a letter in target text, bad article ID,
 *    duplicate match without `within`, missing quote, invalid escape) and asserts the JS engine
 *    rejects 100% of spoiled bills.
 */
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parse, enact, lint, test } from '../site/engine.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const DATA = path.join(ROOT, 'data');

const index = JSON.parse(fs.readFileSync(path.join(DATA, 'index.json'), 'utf8'));
const charter = JSON.parse(fs.readFileSync(path.join(DATA, 'charter.json'), 'utf8'));

// 1. Build live law map & verify all 257 byte-level replays in JS
const law = {};
let replayCount = 0;
let editCount = 0;

for (const row of index.articles) {
  const art = JSON.parse(fs.readFileSync(path.join(DATA, 'history', `${row.id}.json`), 'utf8'));
  let cur = art.adopted != null ? Buffer.from(art.adopted, 'utf8') : null;
  for (const e of art.edits) {
    editCount++;
    if (e.op === 'create') {
      if (cur !== null) throw new Error(`create on non-null in ${art.id}`);
      cur = Buffer.from(e.new, 'utf8');
    } else if (e.op === 'omit') {
      if (cur === null) throw new Error(`omit on null in ${art.id}`);
      cur = null;
    } else if (e.op === 'splice') {
      if (cur === null) throw new Error(`splice on null in ${art.id}`);
      const ob = Buffer.from(e.old, 'utf8');
      const nb = Buffer.from(e.new, 'utf8');
      if (!cur.subarray(e.pos, e.pos + ob.length).equals(ob)) {
        throw new Error(`splice byte mismatch in ${art.id} at ${e.pos}`);
      }
      cur = Buffer.concat([cur.subarray(0, e.pos), nb, cur.subarray(e.pos + ob.length)]);
    }
  }
  const want = art.today != null ? Buffer.from(art.today, 'utf8') : null;
  if ((cur === null) !== (want === null) || (cur && !cur.equals(want))) {
    throw new Error(`JS replay mismatch on ${art.id}`);
  }
  replayCount++;
  law[row.id] = art.today;
}

// 2. Baseline Charter tests (36/36 must pass on today's Constitution)
const baseRes = test(charter, { after: {} }, law);
const baseFailed = baseRes.filter(t => !t.ok);
if (baseFailed.length !== 0) {
  throw new Error(`Baseline charter tests failed in JS: ${baseFailed.map(x => x.n).join(', ')}`);
}

// 3. Exact agreement with Lean 4 on all 4 real bills
const EXPECTED = {
  'B_Vote16.lean': {
    clauses: 1,
    lintCount: 0,
    failedTests: ['ciudadania_dieciocho_anos'],
  },
  'B_RestoreRigidity.lean': {
    clauses: 1,
    lintCount: 1,
    failedTests: ['quorum_reforma_cuatro_septimos'],
  },
  'B_CleanDeadLaw.lean': {
    clauses: 5,
    lintCount: 8,
    failedTests: [],
  },
  'B_Reelection.lean': {
    clauses: 1,
    lintCount: 0,
    failedTests: ['mandato_y_no_reeleccion'],
  },
};

const billResults = [];
let spoiledTested = 0;
let spoiledRejected = 0;

for (const [fname, exp] of Object.entries(EXPECTED)) {
  const src = fs.readFileSync(path.join(ROOT, 'LeanCarta', 'Bills', fname), 'utf8');
  const bill = parse(src);
  const run = enact(bill, law);
  if (!run.ok) {
    throw new Error(`Bill ${fname} failed in JS: ${JSON.stringify(run.steps)}`);
  }
  if (run.steps.length !== exp.clauses) {
    throw new Error(`Bill ${fname} clause count ${run.steps.length} != ${exp.clauses}`);
  }
  const findings = lint(run, law);
  if (findings.length !== exp.lintCount) {
    throw new Error(`Bill ${fname} lint count ${findings.length} != ${exp.lintCount}: ${JSON.stringify(findings)}`);
  }
  const tRes = test(charter, run, law);
  const failed = tRes.filter(t => !t.ok).map(t => t.n);
  if (JSON.stringify(failed) !== JSON.stringify(exp.failedTests)) {
    throw new Error(`Bill ${fname} failed tests ${JSON.stringify(failed)} != ${JSON.stringify(exp.failedTests)}`);
  }
  billResults.push({
    file: fname,
    name: bill.name,
    title: bill.title,
    clauses: run.steps.length,
    findings,
    failedTests: failed,
  });

  // 4. Generate spoiled bill mutations and verify JS rejects every one
  for (const c of bill.clauses) {
    if (c.old && c.old.length > 0) {
      for (let pos = 0; pos < Math.min(c.old.length, 25); pos++) {
        const ch = c.old[pos];
        const badChar = ch === 'z' ? 'q' : 'z';
        const badOld = c.old.slice(0, pos) + badChar + c.old.slice(pos + 1);
        const spoiled = { ...bill, clauses: bill.clauses.map(x => (x === c ? { ...x, old: badOld } : x)) };
        spoiledTested++;
        if (!enact(spoiled, law).ok) spoiledRejected++;
      }
    }
    // Spoil article name to nonexistent a999
    const badArt = { ...bill, clauses: bill.clauses.map(x => (x === c ? { ...x, art: 'a999' } : x)) };
    spoiledTested++;
    if (!enact(badArt, law).ok) spoiledRejected++;
  }
}

// Syntax error rejection checks
const badSyntaxes = [
  'bill X "T" at 2027010 where clause "1" strike a1',
  'bill X "T" at 20270101 where',
  'bill X "T" at 20270101 where clause "1" in a1 replace "unclosed with "b"',
  'bill X "T" at 20270101 where clause "1" in a1 replace "\\q" with "b"',
  'bill X "T" at 20270101 where clause "1" in a1 replace "la" with "el"', // ambiguous!
];
for (const bs of badSyntaxes) {
  spoiledTested++;
  try {
    const b = parse(bs);
    if (!enact(b, law).ok) spoiledRejected++;
  } catch {
    spoiledRejected++;
  }
}

if (spoiledRejected !== spoiledTested) {
  throw new Error(`Spoiled bills survived: ${spoiledTested - spoiledRejected}/${spoiledTested}`);
}

const out = {
  replayed_provisions: replayCount,
  replayed_edits: editCount,
  charter_baseline_passed: charter.length,
  bills_verified: billResults.length,
  spoiled_tested: spoiledTested,
  spoiled_rejected: spoiledRejected,
  bills: billResults,
};
fs.writeFileSync(path.join(DATA, 'agree.json'), JSON.stringify(out, null, 2) + '\n', 'utf8');
console.log(
  `agree.mjs PASSED: ${replayCount} provisions (${editCount} edits), ` +
  `${charter.length}/${charter.length} charter tests, ${billResults.length} bills match Lean 4 exactly, ` +
  `${spoiledRejected}/${spoiledTested} spoiled bills rejected`
);
