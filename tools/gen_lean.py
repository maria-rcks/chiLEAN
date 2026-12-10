#!/usr/bin/env python3
"""Generate Lean 4 constitution modules from data/history/*.json.

Produces:
- LeanCarta/Const/CapituloI.lean .. CapituloXV.lean
- LeanCarta/Const/TransitoriasA.lean, TransitoriasB.lean
- LeanCarta/Const/Pre2005.lean
- LeanCarta/Const.lean (aggregating all 257 provisions with `all_ok` and `all_accounted`)
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
HIST_DIR = DATA / "history"
CONST_DIR = ROOT / "LeanCarta" / "Const"


def lean_str(s: str) -> str:
    """Escape a Python string into a Lean 4 string literal (preserving UTF-8 accents cleanly)."""
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ord(ch) < 32:
            out.append(f"\\x{ord(ch):02x}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def lean_ident(art_id: str) -> str:
    """Map canonical article ID to a clean Lean identifier."""
    if art_id.startswith("PT"):
        return "pt" + art_id[2:]
    if art_id.startswith("P"):
        return "p" + art_id[1:]
    if art_id.startswith("T"):
        return "t" + art_id[1:]
    return "a" + art_id


def lean_source(src: dict) -> str:
    kind = src.get("kind", "instrument")
    if kind == "reforma":
        return f".reforma {int(src['ley'])}"
    if kind == "decreto":
        return f".decreto {int(src['num'])}"
    if kind == "rectificacion":
        return f".rectificacion {int(src['num'])}"
    if kind == "print":
        return ".print"
    return f".instrument {lean_str(src.get('name') or src.get('label') or '')}"


def lean_edit(e: dict) -> str:
    src = lean_source(e["source"])
    sec = lean_str(e["source"].get("sec", ""))
    day = int(e["day"])
    op = e["op"]
    if op == "create":
        op_s = f".create law!{lean_str(e['new'])}"
    elif op == "omit":
        op_s = ".omit"
    elif op == "splice":
        op_s = f".splice {int(e['pos'])} law!{lean_str(e['old'])} law!{lean_str(e['new'])}"
    else:
        raise ValueError(f"Unknown op {op}")
    return f"    ⟨{src}, {sec}, {day}, {op_s}⟩"


MODULE_ORDER = [
    ("CapI", "CapituloI", "capituloI"),
    ("CapII", "CapituloII", "capituloII"),
    ("CapIII", "CapituloIII", "capituloIII"),
    ("CapIV", "CapituloIV", "capituloIV"),
    ("CapV", "CapituloV", "capituloV"),
    ("CapVI", "CapituloVI", "capituloVI"),
    ("CapVII", "CapituloVII", "capituloVII"),
    ("CapVIII", "CapituloVIII", "capituloVIII"),
    ("CapIX", "CapituloIX", "capituloIX"),
    ("CapX", "CapituloX", "capituloX"),
    ("CapXI", "CapituloXI", "capituloXI"),
    ("CapXII", "CapituloXII", "capituloXII"),
    ("CapXIII", "CapituloXIII", "capituloXIII"),
    ("CapXIV", "CapituloXIV", "capituloXIV"),
    ("CapXV", "CapituloXV", "capituloXV"),
    ("TransitoriasA", "TransitoriasA", "transitoriasA"),
    ("TransitoriasB", "TransitoriasB", "transitoriasB"),
    ("Pre2005", "Pre2005", "pre2005"),
]


def assign_bucket(art: dict) -> str:
    ck = art["chapter_key"]
    if ck == "Transitorias":
        num = int(art["id"][1:])
        return "TransitoriasA" if num <= 28 else "TransitoriasB"
    return ck


def main() -> int:
    CONST_DIR.mkdir(parents=True, exist_ok=True)
    for old_f in CONST_DIR.glob("*.lean"):
        old_f.unlink()

    idx = json.loads((DATA / "index.json").read_text(encoding="utf-8"))
    buckets: dict[str, list[dict]] = {b: [] for b, _, _ in MODULE_ORDER}

    for row in idx["articles"]:
        art = json.loads((HIST_DIR / f"{row['id']}.json").read_text(encoding="utf-8"))
        b = assign_bucket(art)
        if b not in buckets:
            raise ValueError(f"Unexpected chapter bucket {b!r} for article {art['id']}")
        buckets[b].append(art)

    active_mods: list[tuple[str, str, int]] = []
    total_arts = 0
    total_edits = 0

    for bkey, mod_name, list_name in MODULE_ORDER:
        arts = buckets[bkey]
        if not arts:
            continue
        active_mods.append((mod_name, list_name, len(arts)))
        chap_title = arts[0]["chapter_title"]
        lines = [
            "import LeanCarta.Kernel.Syntax",
            "import LeanCarta.Kernel.History",
            "/-!",
            f"# {chap_title}",
            "",
            "Generated from official BCN LeyChile snapshots (1980–2026) by `tools/gen_lean.py`.",
            "-/",
            "",
            "namespace Carta",
            "",
        ]
        idents: list[str] = []
        for a in arts:
            ident = lean_ident(a["id"])
            idents.append(ident)
            total_arts += 1
            total_edits += len(a["edits"])
            adopted = "none" if a["adopted"] is None else f"some law!{lean_str(a['adopted'])}"
            today = "none" if a["today"] is None else f"some law!{lean_str(a['today'])}"
            if a["edits"]:
                edits_block = "[\n" + ",\n".join(lean_edit(e) for e in a["edits"]) + "]"
            else:
                edits_block = "[]"
            lines.extend([
                f"def {ident} : Article where",
                f"  id := {lean_str(a['id'])}",
                f"  title := {lean_str(a['title'])}",
                f"  chapter := {lean_str(a['chapter_key'])}",
                f"  adopted := {adopted}",
                f"  edits := {edits_block}",
                f"  today := {today}",
                "",
            ])

        lines.append(f"def {list_name} : List Article := [{', '.join(idents)}]")
        lines.append("")
        lines.append(f"theorem {list_name}_ok : {list_name}.all Article.ok = true := by decide +kernel")
        lines.append(f"theorem {list_name}_accounted : {list_name}.all Article.accounted = true := by decide +kernel")
        lines.append("")
        lines.append("end Carta")
        lines.append("")

        (CONST_DIR / f"{mod_name}.lean").write_text("\n".join(lines), encoding="utf-8")

    # Write aggregator LeanCarta/Const.lean
    agg = [f"import LeanCarta.Const.{mod}" for mod, _, _ in active_mods]
    agg.extend([
        "/-!",
        "# Complete Chilean Constitution (1980–2026)",
        "",
        f"All {total_arts} provisions ({total_edits} dated edits across 78 official BCN versions).",
        "Generated by `tools/gen_lean.py`.",
        "-/",
        "",
        "namespace Carta",
        "",
        "def constitution : List Article :=",
        "  " + " ++ ".join(lst for _, lst, _ in active_mods),
        "",
        "def chapters : List (String × List Article) := [",
        *[f"  ({lean_str(mod)}, {lst})," for mod, lst, _ in active_mods[:-1]],
        f"  ({lean_str(active_mods[-1][0])}, {active_mods[-1][1]})",
        "]",
        "",
        "theorem all_ok : constitution.all Article.ok = true := by",
        "  simp [constitution, " + ", ".join(f"{lst}_ok" for _, lst, _ in active_mods) + "]",
        "",
        "theorem all_accounted : constitution.all Article.accounted = true := by",
        "  simp [constitution, " + ", ".join(f"{lst}_accounted" for _, lst, _ in active_mods) + "]",
        "",
        "end Carta",
        "",
    ])
    (ROOT / "LeanCarta" / "Const.lean").write_text("\n".join(agg), encoding="utf-8")
    print(f"generated {len(active_mods)} chapter modules + Const.lean ({total_arts} provisions, {total_edits} edits)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
