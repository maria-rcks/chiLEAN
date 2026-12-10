/* LeanCarta browser engine: reimplements LeanCarta/Lang/{Bill,Lint,Test} in JS.
   Cross-validated against Lean 4 by `tools/agree.mjs`. Lean's kernel is the source of truth. */

class Bad extends Error {
  constructor(msg, at) {
    super(msg);
    this.at = at;
  }
}

function tokens(src) {
  const out = [];
  let i = 0;
  while (i < src.length) {
    const c = src[i];
    if (/\s/.test(c)) { i++; continue; }
    if (src.startsWith('--', i)) { while (i < src.length && src[i] !== '\n') i++; continue; }
    if (src.startsWith('/-', i)) {
      const j = src.indexOf('-/', i);
      if (j < 0) throw new Bad('comment never closed', i);
      i = j + 2;
      continue;
    }
    if (c === '"') {
      let s = '', j = i + 1;
      for (;;) {
        if (j >= src.length) throw new Bad('unclosed string literal', i);
        if (src[j] === '\\') {
          const e = src[j + 1], hex = { x: 2, u: 4 }[e];
          if (hex) {
            const h = src.slice(j + 2, j + 2 + hex);
            if (!new RegExp(`^[0-9a-fA-F]{${hex}}$`).test(h)) {
              throw new Bad(`\\${e} requires ${hex} hex digits`, j);
            }
            s += String.fromCharCode(parseInt(h, 16));
            j += 2 + hex;
          } else if (e === '\n' || (e === '\r' && src[j + 2] === '\n')) {
            j += e === '\n' ? 2 : 3;
            while (j < src.length && ' \t\r\n'.includes(src[j])) j++;
          } else if (e != null && 'ntr\\"\''.includes(e)) {
            s += { n: '\n', t: '\t', r: '\r' }[e] ?? e;
            j += 2;
          } else {
            throw new Bad(e == null ? 'unclosed string literal' : `unknown Lean escape \\${e}`, j);
          }
        } else if (src[j] === '"') {
          break;
        } else {
          s += src[j++];
        }
      }
      out.push({ k: 'str', v: s, at: i, end: j + 1 });
      i = j + 1;
      continue;
    }
    const m = /^[^\s"]+/.exec(src.slice(i));
    out.push({ k: 'word', v: m[0], at: i, end: i + m[0].length });
    i += m[0].length;
  }
  return out;
}

export function parse(src) {
  const b = src.search(/^[ \t]*bill[ \t]+\w+[ \t]+"/m);
  if (b < 0) throw new Bad('A bill starts with: bill MiReforma "Título" at 20270101 where', 0);
  let body = src.slice(b);
  const cut = body.search(/\n\s*(#lint|#test|end\s)/);
  if (cut >= 0) body = body.slice(0, cut);
  const T = tokens(body).map(t => ({ ...t, at: t.at + b, end: t.end + b }));
  let i = 0;
  const peek = v => T[i] && T[i].k === 'word' && T[i].v === v;
  const end = src.length;
  const word = v => {
    if (!peek(v)) throw new Bad(`expected \`${v}\`${T[i] ? `, found \`${String(T[i].v).slice(0, 24)}\`` : ''}`, T[i]?.at ?? end);
    i++;
  };
  const str = what => {
    const t = T[i];
    if (!t || t.k !== 'str') throw new Bad(`expected ${what} in "quotes"`, t?.at ?? end);
    i++;
    return t;
  };
  const ident = () => {
    const t = T[i];
    if (!t || t.k !== 'word') throw new Bad('expected an article identifier such as a19 or t12', t?.at ?? end);
    i++;
    return t;
  };
  word('bill');
  const name = ident().v;
  const title = str('title').v;
  word('at');
  const day = ident();
  if (!/^\d{8}$/.test(day.v)) throw new Bad('date must be written yyyymmdd', day.at);
  word('where');
  const clauses = [];
  while (i < T.length) {
    word('clause');
    const sec = str('clause label').v;
    const at = T[i]?.at;
    const c = { sec, at };
    if (peek('create')) {
      i++;
      const a = ident();
      c.op = 'create';
      c.art = a.v;
      c.title = str('title').v;
      c.new = str('text').v;
      c.atOld = a.at;
    } else if (peek('strike')) {
      i++;
      const a = ident();
      c.op = 'omit';
      c.art = a.v;
      c.atOld = a.at;
    } else {
      word('in');
      const a = ident();
      c.art = a.v;
      c.atArt = a.at;
      if (peek('within')) {
        i++;
        const w = str('anchor text');
        c.within = w.v;
        c.atWithin = w.at;
      }
      if (peek('replace')) {
        i++;
        const x = str('words to replace');
        word('with');
        c.op = 'replace';
        c.old = x.v;
        c.atOld = x.at;
        c.new = str('replacement words').v;
      } else if (peek('after')) {
        i++;
        const x = str('words to insert after');
        word('insert');
        c.op = 'insert';
        c.old = x.v;
        c.atOld = x.at;
        c.new = str('inserted words').v;
      } else if (peek('strike')) {
        i++;
        const x = str('words to strike');
        c.op = 'strike';
        c.old = x.v;
        c.atOld = x.at;
        c.new = '';
      } else if (peek('add')) {
        i++;
        c.op = 'add';
        c.new = str('added words').v;
      } else if (peek('substitute')) {
        i++;
        c.op = 'substitute';
        c.new = str('replacement text').v;
      } else {
        throw new Bad('expected replace, after ... insert, strike, add, or substitute', T[i]?.at ?? end);
      }
    }
    clauses.push(c);
  }
  if (!clauses.length) throw new Bad('a bill needs at least one clause', end);
  return { name, title, day: day.v, clauses };
}

export function identToId(artIdent) {
  if (/^pt\d+$/.test(artIdent)) return 'PT' + artIdent.slice(2);
  if (/^p(\d+|Final)$/.test(artIdent)) return 'P' + artIdent.slice(1);
  if (/^t\d+$/.test(artIdent)) return 'T' + artIdent.slice(1);
  if (/^a\d+(bis|ter|quater)?$/.test(artIdent)) return artIdent.slice(1);
  if (/^a[A-Za-z0-9_]+$/.test(artIdent)) return artIdent.slice(1);
  return null;
}

export function idToIdent(id) {
  if (id.startsWith('PT')) return 'pt' + id.slice(2);
  if (id.startsWith('P')) return 'p' + id.slice(1);
  if (id.startsWith('T')) return 't' + id.slice(1);
  return 'a' + id;
}

const allMatches = (t, q, from = 0) => {
  const r = [];
  if (!q) return r;
  for (let i = t.indexOf(q, from); i >= 0; i = t.indexOf(q, i + 1)) r.push(i);
  return r;
};

export function nearest(t, q) {
  let best = 0, at = 0;
  for (let i = 0; i < t.length; i++) {
    let k = 0;
    while (k < q.length && t[i + k] === q[k]) k++;
    if (k > best) { best = k; at = i; }
  }
  return best < 4 ? null : t.slice(at, at + best + 50).replace(/\n/g, ' ').replace(/\s+\S*$/, '');
}

export function enact(bill, law) {
  const after = {}, steps = [], titles = {};
  const get = id => (id in after ? after[id] : id in law ? law[id] : undefined);
  for (const c of bill.clauses) {
    const id = identToId(c.art);
    const s = {
      sec: c.sec,
      art: c.art,
      id: id ?? c.art,
      op: c.op,
      old: c.op === 'insert' ? '' : c.old || '',
      new: c.new || '',
      ok: false,
      at: c.atOld ?? c.atArt ?? c.at,
    };
    steps.push(s);
    const fail = (m, at) => { s.error = m; if (at != null) s.at = at; };
    if (!id) {
      fail(`${c.art} is not a valid article identifier (use e.g. a19, a37bis, t12).`);
      continue;
    }
    const t = get(id);
    if (c.op === 'create') {
      if (t != null || id in law) { fail(`article ${c.art} already exists`); continue; }
      after[id] = c.new;
      titles[id] = c.title;
      s.ok = true;
      s.pos = 0;
      continue;
    }
    if (t == null) { fail(`article ${c.art} does not exist on that day`, c.atArt ?? c.atOld); continue; }
    if (c.op === 'omit') { s.old = t; after[id] = null; s.ok = true; continue; }
    if (c.op === 'add') { s.pos = t.length; after[id] = t + c.new; s.ok = true; continue; }
    if (c.op === 'substitute') { s.old = t; s.pos = 0; after[id] = c.new; s.ok = true; continue; }
    let lo = 0;
    if (c.within != null) {
      const w = allMatches(t, c.within);
      if (w.length !== 1) {
        const n = nearest(t, c.within);
        fail(w.length ? `anchor appears ${w.length} times in ${c.art}` : `${c.art} has no such anchor.${n ? ` Nearest: "${n}"` : ''}`, c.atWithin);
        continue;
      }
      lo = w[0];
    }
    const h = allMatches(t, c.old, lo);
    if (!h.length) {
      const n = nearest(t, c.old);
      fail(`${c.art} has no such words.${n ? ` Nearest: "${n}"` : ''}`);
      continue;
    }
    if (h.length > 1 && c.within == null) {
      fail(`these words appear ${h.length} times in ${c.art}. Disambiguate with within "..."`);
      continue;
    }
    const p = c.op === 'insert' ? h[0] + c.old.length : h[0];
    const cut = c.op === 'insert' ? 0 : c.old.length;
    s.pos = p;
    after[id] = t.slice(0, p) + c.new + t.slice(p + cut);
    s.ok = true;
  }
  return { ok: steps.every(s => s.ok), after, steps, titles };
}

/* ---------- Chilean Spanish Linter (exact mirror of LeanCarta/Lang/Lint.lean) ---------- */
function stripToken(s) {
  const m = /^\d*/.exec(s);
  return m ? m[0] : '';
}

export function namedArticles(s) {
  const norm = s.replace(/\n/g, ' ').replace(/,/g, ' ').replace(/;/g, ' ').replace(/\./g, ' ');
  const ws = norm.split(' ').filter(x => x !== '');
  const out = [];
  let i = 0;
  while (i < ws.length) {
    const wlo = ws[i].toLowerCase();
    if (wlo === 'artículo' || wlo === 'articulo' || wlo === 'artículos' || wlo === 'articulos') {
      let j = i + 1;
      while (j < ws.length) {
        const tok = ws[j];
        const d = stripToken(tok);
        if (d !== '' && /\d/.test(d[0])) {
          if (j + 1 < ws.length && ws[j + 1].toLowerCase() === 'bis') {
            out.push(d + 'bis');
            j += 2;
          } else {
            out.push(d);
            j += 1;
          }
        } else if (['y', 'o', 'al', 'a', 'del', 'artículo', 'articulo'].includes(tok.toLowerCase())) {
          j += 1;
        } else {
          break;
        }
      }
      i = j;
    } else {
      i += 1;
    }
  }
  return out;
}

export function quorumNote(id) {
  const d = stripToken(id);
  const n = d ? parseInt(d, 10) : 0;
  if (n >= 1 && n <= 9) return 'Capítulo I (Bases de la Institucionalidad) — 4/7 vigente (Ley 21.481); históricamente 2/3';
  if (n >= 19 && n <= 23) return 'Capítulo III (Derechos y Deberes) — 4/7 vigente (Ley 21.481); históricamente 2/3';
  if (n >= 92 && n <= 94) return 'Capítulo VIII (Tribunal Constitucional) — 4/7 vigente (Ley 21.481); históricamente 2/3';
  if (n >= 101 && n <= 105) return 'Capítulo XI (Fuerzas Armadas, de Orden y Seguridad) — 4/7 vigente (Ley 21.481); históricamente 2/3';
  if (n >= 106 && n <= 107) return 'Capítulo XII (Consejo de Seguridad Nacional) — 4/7 vigente (Ley 21.481); históricamente 2/3';
  if (n >= 127 && n <= 161) return 'Capítulo XV (Reforma de la Constitución) — 4/7 vigente (Ley 21.481); históricamente 2/3';
  return null;
}

export function lint(run, law) {
  const now = id => (id in run.after ? run.after[id] : law[id]);
  const alive = id => now(id) != null;
  const before = id => law[id] != null;
  const ids = [...new Set([...Object.keys(law), ...Object.keys(run.after)])];
  const out = [], seen = new Set();
  const add = (kind, art, text) => {
    const k = `${kind}|${art}|${text}`;
    if (!seen.has(k)) { seen.add(k); out.push({ kind, art, text }); }
  };

  for (const s of run.steps) {
    const oldNamed = namedArticles(s.old);
    for (const n of namedArticles(s.new)) {
      if (!alive(n) && !oldNamed.includes(n)) {
        add('dangling', s.id, `artículo ${s.id} apunta a artículo ${n}, que no existirá`);
      }
    }
  }
  for (const id of ids) {
    const t = now(id);
    if (t == null) continue;
    for (const n of namedArticles(t)) {
      if (before(n) && !alive(n)) {
        add('dangling', id, `artículo ${id} apunta a artículo ${n}, que no existirá`);
      }
    }
  }
  for (const s of run.steps) {
    if (s.old.split(' ').length >= 8 && s.new) {
      const snippet = s.old.length > 90 ? s.old.slice(0, 87) + '...' : s.old;
      for (const id of ids) {
        const t = now(id);
        if (t != null && t.includes(s.old)) {
          add('left behind', id, `cláusula ${s.sec} reemplaza "${snippet}", pero artículo ${id} aún lo dice`);
        }
      }
    }
  }
  for (const s of run.steps) {
    const trimmed = s.new.trimStart();
    const d = stripToken(trimmed);
    let marker = null;
    if (d) {
      if (trimmed.startsWith(d + '°.-')) marker = d + '°.-';
      else if (trimmed.startsWith(d + 'º.-')) marker = d + 'º.-';
    }
    const t = run.after[s.id];
    if (marker && t != null) {
      const count = (t.split('\n' + marker).length - 1) + (t.startsWith(marker) ? 1 : 0);
      if (count > 1) add('duplicate', s.id, `artículo ${s.id} tendría dos numerales ${marker}`);
    }
  }
  for (const id of Object.keys(run.after)) {
    const w = quorumNote(id);
    if (w) add('quorum', id, `artículo ${id}: ${w}`);
  }
  return out;
}

/* ---------- Charter Test Evaluator ---------- */
export function ask(e, now) {
  switch (e[0]) {
    case 'has': return (now(e[1]) ?? '').includes(e[2]);
    case 'exists': return now(e[1]) != null;
    case 'part': {
      const t = now(e[1]) ?? '', i = t.indexOf(e[2]);
      if (i < 0) return false;
      const j = t.indexOf(e[3], i + e[2].length);
      return (j < 0 ? t.slice(i) : t.slice(i, j)).includes(e[4]);
    }
    case 'not': return !ask(e[1], now);
    case 'and': return e.slice(1).every(x => ask(x, now));
    case 'or': return e.slice(1).some(x => ask(x, now));
  }
  throw new Error('unknown charter expression: ' + e[0]);
}

export const test = (tests, run, law) =>
  tests.map(t => ({ ...t, ok: ask(t.e, id => (id in run.after ? run.after[id] : law[id])) }));

/* ---------- Word Diff ---------- */
export function diff(a, b) {
  const x = (a ?? '').split(/(\s+)/), y = (b ?? '').split(/(\s+)/);
  let p = 0, s = 0;
  while (p < x.length && p < y.length && x[p] === y[p]) p++;
  while (s < x.length - p && s < y.length - p && x[x.length - 1 - s] === y[y.length - 1 - s]) s++;
  const X = x.slice(p, x.length - s), Y = y.slice(p, y.length - s), out = [];
  const put = (w, k) => {
    const z = out[out.length - 1];
    if (z && z[1] === k) z[0] += w;
    else if (w) out.push([w, k]);
  };
  put(x.slice(0, p).join(''), 'same');
  if (X.length * Y.length < 4e6) {
    const m = Array.from({ length: X.length + 1 }, () => new Uint16Array(Y.length + 1));
    for (let i = X.length - 1; i >= 0; i--) {
      for (let j = Y.length - 1; j >= 0; j--) {
        m[i][j] = X[i] === Y[j] ? m[i + 1][j + 1] + 1 : Math.max(m[i + 1][j], m[i][j + 1]);
      }
    }
    let i = 0, j = 0;
    while (i < X.length || j < Y.length) {
      if (i < X.length && j < Y.length && X[i] === Y[j]) { put(X[i], 'same'); i++; j++; }
      else if (j >= Y.length || (i < X.length && m[i + 1][j] >= m[i][j + 1])) put(X[i++], 'old');
      else put(Y[j++], 'new');
    }
  } else {
    put(X.join(''), 'old');
    put(Y.join(''), 'new');
  }
  put(x.slice(x.length - s).join(''), 'same');
  return out;
}
