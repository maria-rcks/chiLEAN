# LeanCarta reference

Technical reference for the Lean package inside [chiLEAN](../README.md): numbers, DSL, layout and limits.

**The Constitution of Chile (`1980–2026`) formalized in pure Lean 4.**

LeanCarta encodes all 257 provisions of the *Constitución Política de la República de Chile* from `1980-08-11` (Decreto Ley 3.464) through the `2005-09-22` consolidation (Decreto 100) to `2026-04-16` (Ley 21.810) as base-256 UTF-8 natural numbers, replays all 1,009 dated edits inside Lean's kernel, checks 361 formal statements without Mathlib, `sorry`, or `native_decide`, and ships an interactive static workbench (`site/`) backed by a cross-validated JS engine.

Modeled after [`Kuberwastaken/leanvidhan`](https://github.com/Kuberwastaken/leanvidhan).

---

## Verification Summary

| Metric | Value | Source |
| --- | --- | --- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (zero Mathlib) | [`lean-toolchain`](../lean-toolchain) |
| Lean codebase | **7,397 lines** across **47 `.lean` files** (3,876 hand-written, 3,521 generated) | [`data/summary.json`](../data/summary.json) |
| Kernel-checked statements | **361 total** (`225` `theorem`, `92` `cite`, `36` Charter `test`, `8` `bill *_fits`) | [`data/summary.json`](../data/summary.json) |
| Trust boundary | `0` `sorry`, `0` `native_decide`, `0` custom axioms, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) | [`tools/audit.sh`](../tools/audit.sh), [`Audit.lean`](../Audit.lean) |
| BCN LeyChile corpus | **78 dated snapshots** (20 DL 3.464 + 58 Decreto 100), **74 reform laws**, **1,173 parliamentary bills** indexed | [`data/MANIFEST.json`](../data/MANIFEST.json), [`data/reforms.json`](../data/reforms.json), [`data/proyectos.json`](../data/proyectos.json) |
| Constitutional provisions | **257 provisions** (**224 in force today**, 149 existed in 1980, 13 unchanged since 1980) | [`LeanCarta/Const.lean`](../LeanCarta/Const.lean) |
| Byte-exact replay | **1,009 edits** replayed & provenance-accounted (`Carta.all_ok`, `Carta.all_accounted`) | [`LeanCarta/Const.lean`](../LeanCarta/Const.lean) |
| 5-way mutation testing | **4,456 / 4,471** history mutations rejected by Lean's kernel (`0` survivors in all 224 active provisions; `15` exclusively in omitted provisions) | [`LeanCarta/Tests/Mutation.lean`](../LeanCarta/Tests/Mutation.lean) |
| Internal cross-references | **186** references across 163 unique directed edges (`0` dangling in live text) | [`LeanCarta/Refs.lean`](../LeanCarta/Refs.lean), [`data/references.json`](../data/references.json) |

---

## Headline Findings

Every textual claim below is verified verbatim against the official BCN LeyChile `2026-04-16` edition by Lean's kernel (`decide +kernel`) or deterministic corpus audit (`data/faults.json`):

1. **48.0% of the live 2026 Constitution (`26,898 / 55,985 words`) is expired or superseded dead law:**
   - **32 permanent articles (`Arts. 130–161`, `11,316 words`, `20.2%`)** still regulate the two rejected constituent processes (2020 *Convención Constitucional* and 2023 *Consejo Constitucional*), accounting for 91.4% of Chapter XV's articles (32 of 35) and 95.6% of its UTF-8 bytes (`75,019 / 78,478 bytes`). Proved by `Carta.Cases.ConstituentRemnants.thirty_two_expired_articles` and `byte_share_of_chapterXV`.
   - **44 of 56 active *Disposiciones Transitorias* (`15,582 words`, `27.8%`)** are expired (42) or contradicted (2), including `T2` still waiting for the 1983 Mining Code (`Carta.Findings.t2_mining_code_1983`) and `T17` keeping Carabineros and PDI under Defense (`Carta.Findings.t17_defense_police`).
2. **Four-year or six-year President (`Art. 25` vs. `T12`):** `Art. 25` fixes the presidential term at `"cuatro años"`, while undated, unnamed active `Disposición Transitoria 12ª` (written for Ricardo Lagos in 2005) still reads verbatim `"El mandato del Presidente de la República en ejercicio será de seis años"` (`Carta.Findings.term_four_vs_six`).
3. **Compulsory vs. voluntary voting (`Art. 15` vs. `T23`):** Ley 21.524 (`2023-01-04`) restored compulsory voting in `Art. 15` (`"El sufragio será obligatorio en todas las elecciones y plebiscitos"`), without repealing 2009's `Disposición Transitoria 23ª`, which still governs `"voluntariedad del voto"` for `"artículos 15 y 18"` (`Carta.Findings.compulsory_vs_voluntary_t23`, `Carta.Cases.CompulsoryVote.t23_contradicts_a15`).
4. **4/7 quorum parity (`Art. 127` vs. `Art. 66`) & 2/3 veto asymmetry (`Art. 128`):** Ley 21.481 (`2022-08-23`) lowered every Chapter XV amendment quorum in `Art. 127` from 2/3 and 3/5 down to 4/7 (`89 / 155` deputies, `29 / 50` senators), matching `Art. 66` Organic Constitutional Laws until Ley 21.535 (`2023-01-27`) and still matching Constitutional Interpretive Laws today, while overriding a presidential veto in `Art. 128` still requires 2/3 (`104 / 155` deputies, `34 / 50` senators) (`Carta.Cases.QuorumParity.reform_equals_loc`, `camara_parity`, `senado_parity`, `Carta.Amendment.veto_override_asymmetry_2022`).
5. **1980 Gödel's loophole (`p118_forgot_chapter_xiv`):** Original 1980 `Art. 118` (`p118`) locked Chapters I, VII, X, and XI behind a double-Congress 2/3 lock yet omitted Chapter XIV (the amending chapter itself, amendable by 3/5). `Carta.Amendment.stands_iff`, `two_step_quorum_collapse`, and `chile_1980_quorum_collapse` prove a 3/5 coalition could dismantle any locked chapter in two lawful steps until Ley 18.825 (`1989-08-17`) closed the loophole (`locked1989_stands`).
6. **Unbounded State of Emergency (`Art. 42`):** `Art. 42` sets no cumulative ceiling on congressional renewals; Ley 21.654 (`2024-01-19`) introduced 30-day extensions starting from the 6th successive renewal, cutting annual congressional renewal votes in half (from 24 to 12 per year) while leaving total duration unbounded (`Carta.Cases.EmergencyLoop.unbounded_duration`, `exact_year_votes_halved`).
7. **Presidential exclusive-initiative bypass (`Art. 65` vs. `Art. 127`, `T39`, `T50`):** Parliamentary motions on `Art. 65` inc. 4 matters (such as social security) are unconditionally inadmissible as ordinary laws even with unanimous votes, yet `Art. 127` inc. 1 imports only `Art. 65` inc. 1. Congress used this path to enact AFP pension withdrawals as transitory provisions (`T39` via Ley 21.248; `T50` via Ley 21.330, opening `"Sin perjuicio de lo dispuesto en el artículo 65, inciso cuarto, número 6"`), now enactable at 4/7 (`89 / 29`, just 11 deputies and 3 senators above an ordinary absolute majority) (`Carta.Cases.TransitoryBypass.transitory_bypasses_art65`, `bypass_vote_margin`).
8. **Official BCN print typos:** `Disposición Transitoria 31ª` (Ley 21.216) spells *equilibrio* as `"Del equilibro entre mujeres y hombres"` (`Carta.Findings.typo_equilibro_t31`, `equilibro_not_equilibrio_heading`), and `Disposición Transitoria 34ª` (Ley 21.221) omits a space in `"ley Nº 18.695,orgánica"` (`Carta.Findings.typo_comma_t34`).
9. **Institutional fossils:** The abolished office of `"intendente"` (replaced on `2021-07-14`) still appears in 4 active provisions (`Art. 132`, `T11`, `T28`, `T38`; `Carta.Findings.intendente_in_four_active_provisions`), and `"pena de muerte"` remains authorized in `Arts. 9` and `19 N° 1` despite ordinary-law abolition in 2001 (`Carta.Findings.death_penalty_a19`, `death_penalty_a9`).
10. **World's first constitutionalized neurorights (`Art. 19 N° 1`, 2021):** Ley 21.383 (`2021-10-25`) added brain-activity and neurotechnology safeguards to `Art. 19 N° 1`, proved present today and absent before `2021-10-25` (`Carta.Findings.neurorights_a19`, `neurorights_absent_before_2021`, `Carta.Days.neurorights`).
11. **BCN digital apparatus quirks:** Empty `<NombreParte>` on `T51`, lowercase casing drift on `38 bis`, 139 mid-word `<span class="n">` margin-note splices, and a `2003-01-06` snapshot containing 79 formatting edits and 0 legal changes (`data/faults.json`).

---

## Quickstart

Prerequisites: [elan / Lean 4](https://github.com/leanprover/elan) (auto-selects `leanprover/lean4:v4.36.0` from `lean-toolchain`), Node.js (for `agree.mjs`), and Python 3 / [`uv`](https://docs.astral.sh/uv/) (for static site generation).

```bash
# 1. Build and kernel-verify all 47 Lean files (361 checked statements, 4,471 mutations)
lake build

# 2. Run the mechanical zero-trust audit (no sorry/native_decide/custom axioms + Audit.lean)
bash tools/audit.sh

# 3. Cross-validate the browser JS engine (site/engine.js) against Lean 4
node tools/agree.mjs

# 4. Build and serve the static interactive site locally
uv run python site/build.py && python3 -m http.server -d site/dist
```

`tools/agree.mjs` replays all 257 provisions (1,009 UTF-8 byte edits), runs all 36 Charter tests on the unamended 2026 text, checks exact agreement with Lean 4's `#lint` and `#test` across all 4 bills in `LeanCarta/Bills/`, verifies 100% rejection of spoiled bill mutations, and writes `data/agree.json`.

---

## DSL Examples

### 1. Verbatim kernel-checked quotations (`cite`)

```lean
-- LeanCarta/Findings.lean
cite president_four_years : a25 at 20260416 says "cuatro años"
cite t12_six_years : t12 at 20260416 says "El mandato del Presidente de la República en ejercicio será de seis años"
```

`cite` locates the exact UTF-8 byte offset during elaboration and emits a `decide +kernel` theorem (`Says a d (law!"...")`). If a single byte differs on that date, the file fails to compile.

### 2. Constitutional invariants (`test`)

```lean
-- LeanCarta/Charter.lean
/-- Chilean nationals acquire citizenship and voting rights at eighteen years of age (Art. 13). -/
test ciudadania_dieciocho_anos : a13.speaks now law!"hayan cumplido dieciocho años de edad"
```

All 36 `test` declarations in [`LeanCarta/Charter.lean`](../LeanCarta/Charter.lean) are proved against the `2026-04-16` Constitution via `decide +kernel` and registered for `#test`.

### 3. Constitutional reform bills, linting, and invariant testing (`bill`, `#lint`, `#test`)

```lean
-- LeanCarta/Bills/B_Vote16.lean
bill Vote16 "Reforma constitucional que rebaja la edad ciudadana y de sufragio a 16 años" at 20270101 where
  clause "único" in a13 replace "dieciocho años de edad" with "dieciséis años de edad"

#lint Vote16
#test Vote16
```

Multi-clause bills support `replace`, `after ... insert`, `strike`, `add`, `substitute`, `within "..."`, top-level `strike <art>`, and `create <art> <id> <title>`:

```lean
-- LeanCarta/Bills/B_CleanDeadLaw.lean
bill CleanDeadLaw "Reforma de depuración constitucional: deroga transitorias caducas y corrige erratas" at 20270101 where
  clause "1" strike t12
  clause "2" strike t23
  clause "3" in t31 replace "Del equilibro entre" with "Del equilibrio entre"
  clause "4" in t34 replace "18.695,orgánica" with "18.695, orgánica"
  clause "5" strike a130

#lint CleanDeadLaw
#test CleanDeadLaw
```

When elaborated, each `bill` proves `*_fits := by decide +kernel` for every touched provision (8 `*_fits` theorems across the 4 bills in `LeanCarta/Bills/`). `#lint` flags dangling cross-references (such as striking `a130` while `Arts. 131, 143` and `T33, T37, T41, T42, T51` still cite `artículo 130`), phrases left behind in other provisions, duplicate numerals, and `Art. 127` quorum status. `#test` re-evaluates all 36 Charter invariants against the amended Constitution inside Lean's kernel (`Kernel.whnf`): `Vote16` trips `ciudadania_dieciocho_anos`, `RestoreRigidity` trips `quorum_reforma_cuatro_septimos`, `Reelection` trips `mandato_y_no_reeleccion`, and `CleanDeadLaw` passes 36/36 while reporting 8 `#lint` findings.

---

## Repository Layout

```text
LeanCarta.lean              Top-level Lean library entry point
Audit.lean                  Axiom audit (`#print axioms`) across headline theorems
lakefile.toml               Lake package configuration (no external dependencies)
lean-toolchain              Pins leanprover/lean4:v4.36.0
LICENSE / NOTICE            Apache 2.0 license and BCN / Leanvidhan attribution

LeanCarta/
  Kernel/
    Text.lean               Base-256 UTF-8 Nat encoding (`enc`/`dec`, `splice_bytes`, `has_sound`)
    Syntax.lean             `law!"..."` divide-and-conquer UTF-8 literal elaborator
    History.lean            `Article`, `Edit`, `replay`, `Article.ok`, `Article.accounted`
    Cite.lean               `cite` command and `Says` predicate
    Search.lean             Kernel substring search (`Text.contains`, `Article.always_sound`)
  Lang/
    Bill.lean               `bill` DSL elaborator and kernel `*_fits` proofs
    Test.lean               `test` invariant registry and `#test` runner (`Kernel.whnf`)
    Lint.lean               `#lint` checker (dangling refs, left-behind phrases, duplicates, quorum)
    Statute.lean            `statute` command for external legislation with SHA provenance
  Const.lean                Aggregates all 257 provisions (`all_ok`, `all_accounted`)
  Const/
    CapituloI..XV.lean      Generated modules for Chapters I–XV
    TransitoriasA..B.lean   Generated modules for active Disposiciones Transitorias (1ª–56ª)
    Pre2005.lean            Generated module for 32 pre-2005 derogated provisions
  Model/
    Days.lean               Every-day timeline ribbons (`Article.follows_sound`)
    Amendment.lean          Gödel's loophole (`stands_iff`), quorum collapse, seat thresholds
    Exception.lean          States of constitutional exception (`Arts. 39–45`)
    Congress.lean           Quorums (`Art. 66`), DFL (`Art. 64`), Budget (`Art. 67`), veto & impeachment
    Transition.lean         Democratic transition enclave trajectories (`1980 → 1989 → 2005 → 2026`)
    Sunsets.lean            Dictatorship, lingering, and post-2005 transitory strata
  Cases/
    QuorumParity.lean       Art. 127 vs. Art. 66 4/7 parity and `minVotes_spec`
    CompulsoryVote.lean     Art. 15 three-regime timeline and `T23` contradiction
    EmergencyLoop.lean      Art. 42 unbounded duration and Ley 21.654 vote-halving proof
    ConstituentRemnants.lean Arts. 130–161 volume, byte share, and lifecycle bounds
    TransitoryBypass.lean   Art. 65 exclusive initiative vs. Art. 127 transitory reforms (`T39`, `T50`)
  Bills/
    B_Vote16.lean           Lower voting/citizenship age in `a13` to 16
    B_RestoreRigidity.lean  Restore 2/3 amendment quorum in `a127`
    B_CleanDeadLaw.lean     Strike `t12`, `t23`, `a130` and fix `t31` & `t34` typos
    B_Reelection.lean       Allow one immediate presidential re-election in `a25`
  Tests/
    Mutation.lean           5-way history mutation testing (`4,471` mutants, `4,456` rejected)
  Charter.lean              36 kernel-verified constitutional invariants (`test`)
  Findings.lean             Kernel proofs of contradictions, typos, fossils, and neurorights
  Refs.lean                 Kernel proofs over internal cross-references (`keyRefs_resolve`)

data/                       Parsed BCN JSON data (`MANIFEST.json`, `history/*.json`, `faults.json`,
                            `summary.json`, `charter.json`, `theorems.json`, `reforms.json`,
                            `proyectos.json`, `references.json`, `sunsets.json`, `powers.json`,
                            `concordance_2005.json`, `weave.json`)
tools/                      Pipeline & verification scripts (`fetch.py`, `parse.py`, `gen_lean.py`,
                            `audit_corpus.py`, `export.py`, `audit.sh`, `agree.mjs`)
site/                       Static 4-page web workbench (`build.py`, `engine.js`, `style.css`)
```

---

## Scope and Limits

- **Textual & structural formalization, not legal advice or case law:** LeanCarta proves exact properties of the official BCN LeyChile wording and formal abstractions of constitutional mechanisms (quorums, deadlines, durations, initiative gates). It does not model judicial interpretation by the *Tribunal Constitucional*, ordinary statutes unless explicitly imported via `statute`, or unwritten constitutional conventions.
- **Not an official edition:** LeanCarta is an independent research formalization and carries no legal authority. Always consult the official [BCN LeyChile](https://www.bcn.cl/leychile/navegar?idNorma=242302) publication and *Diario Oficial* for authoritative text.
- **Historical typography projection:** Today's `2026-04-16` text is byte-for-byte identical to BCN LeyChile (`idNorma=242302`, after stripping inline `<span class="n">` margin-note tags). Earlier snapshots filter pure BCN digitization/reflow noise and project surviving 2026 typography backwards so diffs isolate real legal edits (`tools/parse.py`).
- **Mutation survivors in omitted provisions:** All 15 mutation survivors (`Carta.Tests.fifteen_survive`) occur strictly in derogated provisions whose final state is `today = none`, where mutating the content of an earlier edit before omission still replays cleanly to `none`. Zero mutants survive in any of the 224 in-force provisions (`Carta.Tests.none_survive_in_force`).
- **Elaborator helpers (`@[implemented_by]`):** `tools/audit.sh` verifies that `@[implemented_by]` appears strictly in `LeanCarta/Kernel/Cite.lean` (byte-offset search hint) and `LeanCarta/Lang/Lint.lean` (diagnostic lint output). Neither enters the proof term of any theorem; every proved claim is reduced independently by Lean's kernel via `decide +kernel` or `Kernel.whnf`.

---

## Attribution & License

- **Code, Lean proofs, tooling, and website:** Licensed under the [Apache License, Version 2.0](../LICENSE). See [NOTICE](../NOTICE).
- **Official constitutional text:** Sourced from the **Biblioteca del Congreso Nacional de Chile (BCN) / LeyChile**:
  - [Decreto Ley 3.464 (`idNorma=7129`)](https://www.bcn.cl/leychile/navegar?idNorma=7129): 1980 Constitution and reforms through 2005 (20 snapshots).
  - [Decreto 100 (`idNorma=242302`)](https://www.bcn.cl/leychile/navegar?idNorma=242302): Consolidated text from 2005 through `2026-04-16` / Ley 21.810 (58 snapshots).
  Official Chilean constitutional and statutory texts belong to the public domain (República de Chile).
- **Inspiration:** Architecture and verification design modeled after [`Kuberwastaken/leanvidhan`](https://github.com/Kuberwastaken/leanvidhan) (Apache 2.0).
