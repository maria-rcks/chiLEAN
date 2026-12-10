<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo-light.svg" width="360" alt="chiLEAN: the constitution of Chile, type-checked">
  </picture>
</p>

<p align="center">
  The Constitution of Chile, 1980 to 2026, written as a <a href="https://lean-lang.org">Lean 4</a> program.<br>
  Every reform is replayed byte for byte and checked by Lean's kernel. This is what it found.
</p>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/tiles-dark.svg">
  <img src="assets/tiles-light.svg" width="100%" alt="48% of the text in force is dead law; 15 contradictions found, 2 proved in Lean; 1,009 edits replayed byte for byte; 361 statements checked by Lean's kernel">
</picture>

## What is wrong with it

### Half of it is dead

48.0% of the words in force today (26,898 of 55,985) are spent: they regulate things that already happened.

- **Arts. 130 to 161** still schedule the 2020 and 2023 constituent processes. Both drafts were rejected at the polls. That is 32 permanent articles and 20.2% of the text.
- **44 of the 56 transitory provisions** are expired or overridden. Transitory 2 is still waiting for the Mining Code of 1983.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/text-dark.svg">
  <img src="assets/text-light.svg" width="100%" alt="Stacked bar: 52.0% everything else, 20.2% arts. 130 to 161 spent, 27.8% transitory provisions spent. Bars by era: 1980 original 27.4%, 1989-2003 5.8%, 2005 reform 11.1%, 2007-2018 6.8%, 2019-2023 47.1%, 2024-2026 1.8%">
</picture>

### It contradicts itself

15 places where two rules in force cannot both be followed as written. **Lean** means the kernel proved both quotes are in the 2026 text. **Read** means found by reading: the quotes are machine-checked, the legal reading is not.

| # | Where | What clashes | |
| - | - | - | - |
| 1 | Art. 25 vs T12 | The presidential term is four years. Transitory 12, written for the 2005 incumbent with no name or date, still says six. | Lean |
| 2 | Art. 15 vs T23 | Voting became compulsory again in 2023. Transitory 23 still phases in the voluntary vote of 2009. | Lean |
| 3 | Art. 87 | Shortlists need an absolute majority, yet one vote picks the top three by plurality. A court of 4 has 8 votes; three majorities need 9. | Read |
| 4 | Art. 95 vs Art. 58 | Four of five electoral court judges must be sitting Supreme Court justices. Art. 58, applied to them, forbids any Treasury-paid job. | Read |
| 5 | Art. 107 vs Art. 109 | The National Security Council may adopt no resolution. It must still vote to seal its minutes and declare a danger of war. | Read |
| 6 | Art. 78 | One shortlist seat is reserved for the most senior judge. The vote then fills every seat with the top vote-getters. | Read |
| 7 | Art. 124 | Regional governors may keep teaching posts. The next paragraph ends every other post they hold. | Read |
| 8 | T28 vs Art. 127 | Adjusting one organic law takes 3/5 (93 deputies). Amending the constitution takes 4/7 (89). | Read |
| 9 | T13 vs Art. 66 | Organic laws change by absolute majority. The electoral one keeps 4/7. | Read |
| 10 | T54 vs Art. 15 | Voting fines belong to an organic constitutional law. A 2025 transitory hands them to "a law". | Read |
| 11 | T50 | When alimony orders exceed a pension withdrawal, the oldest case's court splits it. So does the judge of each case. | Read |
| 12 | T43 | The parity swap for the 7 Mapuche seats repeats "until neither sex leads by one seat". With 7 seats one always does. | Read |
| 13 | Art. 149 vs Art. 51 | Vacancies on the 2023 council follow the replacement rules of Art. 51. They are also never replaced. | Read |
| 14 | Art. 147 vs Art. 149 | Public employees elected to the council go on unpaid leave. Art. 58, applied to them, ends the job outright. | Read |
| 15 | Art. 155 | The committee may "only" declare a norm consistent or not. Two sentences later it orders a new draft. | Read |

Most of these are settled in practice by letting the specific rule win. The text still says both. Rows 8 and 9 are deliberate special quorums; they are listed because the general rule has no exception for them.

<details>
<summary><b>8 broken references</b></summary>

| Where | What is broken | |
| - | - | - |
| Arts. 52 and 53 | Both set a quorum to impeach "a regional governor". The closed list of impeachable offices has none. | Read |
| Art. 28 | "At the time that law indicates". The 1980 text named the Elections Law; a reform removed the name and kept the pointer. | Read |
| Art. 161 to Art. 159 | Cites the date in the final paragraph of Art. 159. That paragraph has no date. | Read |
| T33 to Art. 130 | Cites the sixth paragraph for the TV council agreement. It is in the fifth. | Read |
| Art. 134 to Art. 51 | Excludes paragraphs one and two. A 2020 reform added re-election limits as paragraph three, so they now apply to a one-term convention. | Read |
| Art. 160 | The vote is compulsory in the election and the plebiscite. The excuses only mention the plebiscite. | Read |
| T28 to Art. 111 | Cites the organic law named in paragraphs four and five. Only paragraph four names one. | Read |
| Art. 132, T11, T28, T38 | The intendente was abolished in 2021 and is still named in four provisions. | Lean |

</details>

<details>
<summary><b>3 typos in the official text</b></summary>

| Where | Text | |
| - | - | - |
| T31 | "Del equilibro entre mujeres y hombres" | Lean |
| T34 | "ley Nº 18.695,orgánica" | Lean |
| Art. 77 | "no podrá ser superior a cuatros años" | Read |

</details>

Every quote behind these tables is in [`data/contradictions.json`](data/contradictions.json).

### Its rules have holes

All four are proved in Lean.

- **Amending the constitution is as easy as interpreting it.** Since 2022 a reform needs 4/7 of each chamber, the same quorum as a law that interprets the constitution. Overriding a presidential veto still needs 2/3. [`QuorumParity.lean`](LeanCarta/Cases/QuorumParity.lean)
- **The state of emergency never has to end.** Art. 42 caps each renewal and never caps the number of renewals. [`EmergencyLoop.lean`](LeanCarta/Cases/EmergencyLoop.lean)
- **Congress can spend through the back door.** Pension bills are reserved to the President as ordinary law. As transitory provisions they are not, which is how the pension withdrawals passed. [`TransitoryBypass.lean`](LeanCarta/Cases/TransitoryBypass.lean)
- **The 1980 lock forgot to lock itself.** The original Art. 118 protected four chapters with a double-congress rule and left out the chapter containing Art. 118. A 3/5 coalition could remove the lock and then anything behind it. Closed in 1989. [`Amendment.lean`](LeanCarta/Model/Amendment.lean)

## How it works

1. `tools/fetch.py` downloads all 78 dated versions of the constitution from [BCN LeyChile](https://www.bcn.cl/leychile/navegar?idNorma=242302) and records a SHA-256 for each.
2. `tools/parse.py` diffs consecutive versions into 1,009 exact edits across 257 provisions.
3. `tools/gen_lean.py` writes them as Lean. Text is one big number (its UTF-8 bytes in base 256), so splicing and quoting are arithmetic the kernel can check.
4. `lake build` replays every edit from the 1980 original and proves the result equals today's text, byte for byte.
5. A mutation test breaks each edit five ways. The kernel rejects 4,456 of 4,471 broken histories. The 15 survivors are all in repealed provisions.

No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

On top of the text sits a small language. This line fails to compile if a single byte of Art. 25 differs on that date:

```lean
cite president_four_years : a25 at 20260416 says "cuatro años"
```

And a reform bill is checked against the text it amends, then against 36 invariants:

```lean
bill Vote16 "Reforma constitucional que rebaja la edad ciudadana y de sufragio a 16 años" at 20270101 where
  clause "único" in a13 replace "dieciocho años de edad" with "dieciséis años de edad"

#lint Vote16
#test Vote16
```

## Run it

Needs [elan](https://github.com/leanprover/elan), Node.js and [uv](https://docs.astral.sh/uv/).

```bash
lake build                      # replay and prove everything
bash tools/audit.sh             # no sorry, no native_decide, standard axioms only
node tools/agree.mjs            # the browser engine agrees with Lean
uv run python site/build.py     # build the interactive site into site/dist
```

The Lean package is named `LeanCarta`. DSL, file layout and limits are in [docs/REFERENCE.md](docs/REFERENCE.md).

## How it was made

- Follows the design of [leanvidhan](https://github.com/Kuberwastaken/leanvidhan), which did this for the Constitution of India.
- The text is the official one. Today's edition matches BCN byte for byte. For older editions the parser drops typography-only changes, so diffs show legal edits and nothing else.
- Findings marked **Lean** are theorems. Delete the quote from the text and the build fails.
- Findings marked **Read** came from an AI-assisted reading of all 224 provisions in force. `tools/readme_assets.py` checks each quote against the text. No lawyer has reviewed the readings.
- The images above are generated from `data/` by `tools/readme_assets.py`.

## Limits

This is a model of the wording. It knows nothing about case law, the Constitutional Court, or how practice resolves a clash. It is not an official edition and not legal advice.

## Sources and license

Code and proofs: [Apache 2.0](LICENSE). Constitutional text: public domain, from the Biblioteca del Congreso Nacional de Chile ([Decreto Ley 3.464](https://www.bcn.cl/leychile/navegar?idNorma=7129), [Decreto 100](https://www.bcn.cl/leychile/navegar?idNorma=242302)). See [NOTICE](NOTICE).
