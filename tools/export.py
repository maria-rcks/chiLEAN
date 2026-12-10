#!/usr/bin/env python3
"""Export Charter AST (`data/charter.json`), theorem catalog (`data/theorems.json`),
and project summary (`data/summary.json`) from the Lean source files.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
LEAN_DIR = ROOT / "LeanCarta"


def ident_to_id(ident: str) -> str:
    if ident.startswith("pt"):
        return "PT" + ident[2:]
    if ident.startswith("p"):
        return "P" + ident[1:]
    if ident.startswith("t"):
        return "T" + ident[1:]
    if ident.startswith("a"):
        return ident[1:]
    return ident


def unescape_lean_str(raw: str) -> str:
    out: list[str] = []
    i = 0
    while i < len(raw):
        if raw[i] == "\\" and i + 1 < len(raw):
            nxt = raw[i + 1]
            if nxt == "n":
                out.append("\n"); i += 2
            elif nxt == "t":
                out.append("\t"); i += 2
            elif nxt == "r":
                out.append("\r"); i += 2
            elif nxt in ('"', "\\", "'"):
                out.append(nxt); i += 2
            else:
                out.append(nxt); i += 2
        else:
            out.append(raw[i]); i += 1
    return "".join(out)


def parse_charter_expr(expr: str):
    """Compile a Charter.lean boolean expression into a JS-evaluable JSON AST."""
    s = expr.strip()
    # Strip outer parens if they match
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        in_str = False
        esc = False
        wraps = True
        for i, ch in enumerate(s):
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and i < len(s) - 1:
                        wraps = False
                        break
        if wraps:
            s = s[1:-1].strip()
        else:
            break

    # Split at top-level || then &&
    for op, tag in (("||", "or"), ("&&", "and")):
        parts = []
        depth = 0
        in_str = False
        esc = False
        start = 0
        i = 0
        while i < len(s):
            ch = s[i]
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                elif depth == 0 and s[i : i + 2] == op:
                    parts.append(s[start:i].strip())
                    i += 2
                    start = i
                    continue
            i += 1
        if parts:
            parts.append(s[start:].strip())
            return [tag, *[parse_charter_expr(p) for p in parts]]

    if s.startswith("!"):
        return ["not", parse_charter_expr(s[1:])]

    # ((a19.on now).getD Text.empty).between law!"A" law!"B" |>.contains law!"C"
    # or (((a19.on now).getD Text.empty).between law!"A" law!"B").contains law!"C"
    m_part = re.match(
        r'^\(+\s*(\w+)\.on\s+now\s*\)\.getD\s+Text\.empty\s*\)\.between\s+law!"((?:[^"\\]|\\.)*)"\s+law!"((?:[^"\\]|\\.)*)"\s*(?:\|\>\.contains|\)\.contains)\s+law!"((?:[^"\\]|\\.)*)"$',
        s,
        re.S,
    )
    if m_part:
        return [
            "part",
            ident_to_id(m_part.group(1)),
            unescape_lean_str(m_part.group(2)),
            unescape_lean_str(m_part.group(3)),
            unescape_lean_str(m_part.group(4)),
        ]

    # aN.speaks now law!"..."
    m_has = re.match(r'^(\w+)\.speaks\s+now\s+law!"((?:[^"\\]|\\.)*)"$', s, re.S)
    if m_has:
        return ["has", ident_to_id(m_has.group(1)), unescape_lean_str(m_has.group(2))]

    # (aN.on now).isSome
    m_ex = re.match(r'^\(?(\w+)\.on\s+now\)?\.isSome$', s)
    if m_ex:
        return ["exists", ident_to_id(m_ex.group(1))]

    raise ValueError(f"Unsupported Charter expression: {s!r}")


def export_charter() -> list[dict]:
    src = (LEAN_DIR / "Charter.lean").read_text(encoding="utf-8")
    tests: list[dict] = []
    section = "General"
    lines = src.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        m_sec = re.match(r"^/-!\s*##\s*(.+?)\s*-/$", line.strip())
        if m_sec:
            section = m_sec.group(1).strip()
            i += 1
            continue
        if line.strip().startswith("/--"):
            doc_lines = [line.strip()]
            while not doc_lines[-1].endswith("-/") and i + 1 < len(lines):
                i += 1
                doc_lines.append(lines[i].strip())
            doc = " ".join(doc_lines)
            doc = re.sub(r"^/--\s*", "", doc)
            doc = re.sub(r"\s*-/$", "", doc).strip()
            # Next line(s) may be `test name : expr`
            j = i + 1
            while j < len(lines) and not lines[j].strip():
                j += 1
            if j < len(lines) and lines[j].lstrip().startswith("test "):
                block = [lines[j].strip()]
                k = j + 1
                while k < len(lines) and lines[k].strip() and not lines[k].strip().startswith(("/--", "/-!", "test ", "end ")):
                    block.append(lines[k].strip())
                    k += 1
                full = " ".join(block)
                m_t = re.match(r"^test\s+(\w+)\s*:\s*(.+)$", full)
                if not m_t:
                    raise ValueError(f"Could not parse test declaration: {full!r}")
                name, expr_str = m_t.group(1), m_t.group(2)
                ast = parse_charter_expr(expr_str)
                tests.append({"n": name, "d": doc, "s": section, "e": ast, "line": j + 1})
                i = k
                continue
        i += 1
    return tests


def export_theorems() -> dict:
    items: list[dict] = []
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    total_lines = 0
    hand_lines = 0
    gen_lines = 0
    theorem_count = 0
    cite_count = 0
    test_count = 0
    bill_fits_count = 0

    for f in lean_files:
        rel = str(f.relative_to(ROOT))
        text = f.read_text(encoding="utf-8")
        lc = text.count("\n")
        total_lines += lc
        is_gen = rel.startswith("LeanCarta/Const/") or rel in ("LeanCarta/Const.lean", "LeanCarta/Refs.lean", "LeanCarta/Findings.lean")
        if is_gen:
            gen_lines += lc
        else:
            hand_lines += lc

        lines = text.splitlines()
        ns = "Carta"
        in_block = 0
        for idx, raw in enumerate(lines):
            s = raw.strip()
            if in_block > 0:
                in_block += s.count("/-") - s.count("-/")
                if in_block < 0:
                    in_block = 0
                continue
            if s.startswith("/-"):
                opens = s.count("/-")
                closes = s.count("-/")
                in_block = max(0, opens - closes)
                continue
            if s.startswith("--"):
                continue
            m_ns = re.match(r"^namespace\s+([\w.]+)", s)
            if m_ns:
                ns = m_ns.group(1)

            # Grab preceding doc comment if any
            doc = ""
            if idx > 0 and lines[idx - 1].strip().endswith("-/"):
                k = idx - 1
                buf = []
                while k >= 0:
                    buf.append(lines[k].strip())
                    if lines[k].strip().startswith("/--"):
                        doc = " ".join(reversed(buf))
                        doc = re.sub(r"^/--\s*", "", doc)
                        doc = re.sub(r"\s*-/$", "", doc).strip()
                        break
                    if lines[k].strip().startswith("/-"):
                        break
                    k -= 1

            m_thm = re.match(r"^(?:@\[[^\]]+\]\s+)?theorem\s+([\w'.]+)\b", s)
            m_cite = re.match(r"^cite\s+([\w']+)\s*:\s*(\w+)\s+at\s+(\d+)\s+says\s+\"((?:[^\"\\]|\\.)*)\"", s)
            m_test = re.match(r"^test\s+([\w']+)\s*:", s)
            if m_thm:
                theorem_count += 1
                items.append({
                    "kind": "theorem",
                    "name": m_thm.group(1),
                    "ns": ns,
                    "file": rel,
                    "line": idx + 1,
                    "doc": doc,
                    "generated": is_gen,
                })
            elif m_cite:
                cite_count += 1
                items.append({
                    "kind": "cite",
                    "name": m_cite.group(1),
                    "ns": ns,
                    "art": ident_to_id(m_cite.group(2)),
                    "day": int(m_cite.group(3)),
                    "quote": unescape_lean_str(m_cite.group(4)),
                    "file": rel,
                    "line": idx + 1,
                    "doc": doc,
                    "generated": is_gen,
                })
            elif m_test:
                test_count += 1
                items.append({
                    "kind": "test",
                    "name": m_test.group(1),
                    "ns": ns,
                    "file": rel,
                    "line": idx + 1,
                    "doc": doc,
                    "generated": False,
                })

        if rel.startswith("LeanCarta/Bills/"):
            # Each touched unique article in `clause` lines generates a `*_fits` theorem in `bill` elaborator
            clause_lines = [l for l in lines if l.strip().startswith("clause ")]
            touched = set(re.findall(r"\b(?:in|strike|create)\s+([a-zA-Z]\w*)", "\n".join(clause_lines)))
            bill_fits_count += len(touched)

    # Include root LeanCarta.lean and Audit.lean in total_lines if present
    for extra in ("LeanCarta.lean", "Audit.lean"):
        ep = ROOT / extra
        if ep.exists():
            lc = ep.read_text(encoding="utf-8").count("\n")
            total_lines += lc
            hand_lines += lc

    return {
        "lean_files": len(lean_files),
        "total_lines": total_lines,
        "hand_lines": hand_lines,
        "generated_lines": gen_lines,
        "theorem_decls": theorem_count,
        "cite_decls": cite_count,
        "test_decls": test_count,
        "bill_fits_decls": bill_fits_count,
        "total_checked_statements": theorem_count + cite_count + test_count + bill_fits_count,
        "items": items,
    }


def main() -> int:
    charter = export_charter()
    (DATA / "charter.json").write_text(
        json.dumps(charter, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    theorems = export_theorems()
    (DATA / "theorems.json").write_text(
        json.dumps(theorems, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    idx = json.loads((DATA / "index.json").read_text(encoding="utf-8"))
    faults = json.loads((DATA / "faults.json").read_text(encoding="utf-8"))
    reforms = json.loads((DATA / "reforms.json").read_text(encoding="utf-8"))
    refs = json.loads((DATA / "references.json").read_text(encoding="utf-8"))
    proyectos = json.loads((DATA / "proyectos.json").read_text(encoding="utf-8"))
    sunsets = json.loads((DATA / "sunsets.json").read_text(encoding="utf-8"))

    summary = {
        "project": "LeanCarta",
        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "first_version": idx["first_version"],
        "latest_version": idx["latest_version"],
        "total_versions": idx["total_versions"],
        "total_reforms": reforms["total_reforms"],
        "total_proyectos": proyectos["total"],
        "total_provisions": idx["total_provisions"],
        "in_force_today": idx["in_force_today"],
        "existed_1980": idx["existed_1980"],
        "unchanged_since_1980": idx["unchanged_since_1980"],
        "total_edits": idx["total_edits"],
        "mutants_total": 4471,
        "mutants_rejected": 4456,
        "mutants_survived_in_force": 0,
        "mutants_survived_omitted": 15,
        "charter_tests": len(charter),
        "internal_refs_today": refs["total_internal_refs_today"],
        "faults_total": faults["total"],
        "dead_law_summary": faults["dead_law_summary"],
        "transitories_status": sunsets["status_counts"],
        "lean_files": theorems["lean_files"],
        "lean_lines": theorems["total_lines"],
        "lean_hand_lines": theorems["hand_lines"],
        "lean_generated_lines": theorems["generated_lines"],
        "theorem_decls": theorems["theorem_decls"],
        "cite_decls": theorems["cite_decls"],
        "test_decls": theorems["test_decls"],
        "bill_fits_decls": theorems["bill_fits_decls"],
        "total_checked_statements": theorems["total_checked_statements"],
    }
    (DATA / "summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    print(f"exported {len(charter)} charter tests -> data/charter.json")
    print(f"exported {theorems['total_checked_statements']} checked Lean statements "
          f"(theorems={theorems['theorem_decls']}, cites={theorems['cite_decls']}, "
          f"tests={theorems['test_decls']}, bill_fits={theorems['bill_fits_decls']})")
    print(f"total Lean lines: {theorems['total_lines']:,} (hand={theorems['hand_lines']:,}, generated={theorems['generated_lines']:,})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
