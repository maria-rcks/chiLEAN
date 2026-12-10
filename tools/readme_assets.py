"""Generate the README images in assets/ from data/summary.json, data/weave.json
and data/contradictions.json (whose quotes are checked against the text first).

Usage: uv run python tools/readme_assets.py
Writes logo, tiles and text charts as light and dark SVGs. No dependencies.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "assets"
FONT = "ui-sans-serif, system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"

THEMES = {
    "light": dict(ink="#1f2328", muted="#59636e", line="#d1d9e0", track="#eff2f5",
                  s1="#257de0", s2="#f47230", s3="#00b894"),
    "dark": dict(ink="#f0f6fc", muted="#9198a1", line="#3d444d", track="#21262d",
                 s1="#338ced", s2="#e76624", s3="#00a888"),
}

# Words are attributed to the reform era that last wrote them (data/weave.json).
ERAS = [
    ("1980 original", [0]),
    ("1989–2003", [1, 2]),
    ("2005 reform", [3]),
    ("2007–2018", [4]),
    ("2019–2023", [5]),
    ("2024–2026", [6]),
]


def svg(width, height, body, label):
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
        f'width="{width}" height="{height}" role="img" aria-label="{label}" '
        f'font-family="{FONT}">\n{body}\n</svg>\n'
    )


def logo(t):
    # Flag mark: blue canton with a white star, white fly, red lower half.
    star = "M0,-6.2 1.46,-2.01 5.9,-1.92 2.36,0.77 3.64,5.02 0,2.48 -3.64,5.02 -2.36,0.77 -5.9,-1.92 -1.46,-2.01Z"
    body = f"""  <defs><clipPath id="f"><rect x="210" y="8" width="60" height="40" rx="6"/></clipPath></defs>
  <g clip-path="url(#f)">
    <rect x="210" y="8" width="60" height="20" fill="#ffffff"/>
    <rect x="210" y="28" width="60" height="20" fill="#d52b1e"/>
    <rect x="210" y="8" width="20" height="20" fill="#0039a6"/>
    <path d="{star}" transform="translate(220 18.4)" fill="#ffffff"/>
  </g>
  <rect x="210.5" y="8.5" width="59" height="39" rx="5.5" fill="none" stroke="{t['line']}"/>
  <text x="240" y="106" text-anchor="middle" font-size="56" letter-spacing="-1.5" fill="{t['ink']}"><tspan font-weight="300">chi</tspan><tspan font-weight="800">LEAN</tspan></text>
  <text x="240" y="134" text-anchor="middle" font-size="15" fill="{t['muted']}">the constitution of chile, type-checked</text>"""
    return svg(480, 148, body, "chiLEAN: the constitution of Chile, type-checked")


def load_findings():
    """Read data/contradictions.json and refuse any quote that is not verbatim in the text."""
    doc = json.loads((ROOT / "data/contradictions.json").read_text(encoding="utf-8"))
    for f in doc["findings"]:
        for q in f["quotes"]:
            text = json.loads((ROOT / f"data/history/{q['provision']}.json").read_text(encoding="utf-8"))["today"] or ""
            if q["text"] not in text:
                raise SystemExit(f"finding {f['id']}: quote not in {q['provision']}: {q['text']!r}")
    return doc["findings"]


def tiles(t, s, findings):
    dead = s["dead_law_summary"]["combined_dead_pct"]
    clashes = [f for f in findings if f["kind"] == "contradiction"]
    proved = sum(f["grade"] == "lean" for f in clashes)
    items = [
        (f"{dead:.0f}%", "of the text in force", "is dead law"),
        (f"{len(clashes)}", "contradictions found,", f"{proved} proved in Lean"),
        (f"{s['total_edits']:,}", "edits replayed", "byte for byte"),
        (f"{s['total_checked_statements']}", "statements checked", "by Lean's kernel"),
    ]
    w, gap = 201, 12
    parts = []
    for i, (value, l1, l2) in enumerate(items):
        x = i * (w + gap)
        parts.append(
            f'  <rect x="{x + .5}" y=".5" width="{w - 1}" height="109" rx="8" fill="none" stroke="{t["line"]}"/>\n'
            f'  <text x="{x + 18}" y="48" font-size="34" font-weight="700" letter-spacing="-.8" fill="{t["ink"]}">{value}</text>\n'
            f'  <text x="{x + 18}" y="72" font-size="13" fill="{t["muted"]}">{l1}</text>\n'
            f'  <text x="{x + 18}" y="90" font-size="13" fill="{t["muted"]}">{l2}</text>'
        )
    return svg(840, 110, "\n".join(parts), "Headline numbers: " + "; ".join(f"{v} {a} {b}" for v, a, b in items))


def charts(t, s, weave):
    total = s["dead_law_summary"]["total_words"]
    ch15 = s["dead_law_summary"]["ch15_expired_words"]
    trans = s["dead_law_summary"]["transitories_expired_words"]
    rest = total - ch15 - trans
    W = 840
    out = [f'  <text x="0" y="16" font-size="15" font-weight="600" fill="{t["ink"]}">The {total:,} words in force today, by status</text>']

    # Stacked bar: 2px gaps between segments, rounded outer ends.
    segs = [("Everything else", rest, t["s1"]), ("Arts. 130–161, spent", ch15, t["s2"]),
            ("Transitory provisions, spent", trans, t["s3"])]
    out.append(f'  <defs><clipPath id="bar"><rect x="0" y="30" width="{W}" height="26" rx="4"/></clipPath></defs>')
    out.append('  <g clip-path="url(#bar)">')
    x = 0.0
    starts = []
    for name, words, color in segs:
        width = words / total * W
        starts.append(x)
        out.append(f'    <rect x="{x + 1:.1f}" y="30" width="{width - 2:.1f}" height="26" fill="{color}"><title>{name}: {words:,} words ({words / total:.1%})</title></rect>')
        x += width
    out.append("  </g>")
    for (name, words, color), x0 in zip(segs, starts):
        out.append(f'  <rect x="{x0 + 1:.1f}" y="67" width="10" height="10" rx="2" fill="{color}"/>')
        out.append(f'  <text x="{x0 + 17:.1f}" y="76" font-size="13" fill="{t["ink"]}">{name}</text>')
        out.append(f'  <text x="{x0 + 17:.1f}" y="94" font-size="13" fill="{t["muted"]}">{words / total:.1%} · {words:,} words</text>')

    # Horizontal bars: one hue, time-ordered, value at the bar end.
    counts = {}
    for art in weave["articles"]:
        for era, n in art["rle"]:
            counts[era] = counts.get(era, 0) + n
    rows = [(label, sum(counts.get(e, 0) for e in ids)) for label, ids in ERAS]
    top = 136
    out.append(f'  <text x="0" y="{top}" font-size="15" font-weight="600" fill="{t["ink"]}">The same words, by the reform era that wrote them</text>')
    label_w, value_w = 112, 150
    scale = (W - label_w - value_w) / max(n for _, n in rows)
    for i, (label, n) in enumerate(rows):
        y = top + 16 + i * 26
        width = max(n * scale, 2)
        out.append(f'  <text x="0" y="{y + 12}" font-size="13" fill="{t["ink"]}">{label}</text>')
        out.append(f'  <rect x="{label_w}" y="{y}" width="{width:.1f}" height="16" rx="4" fill="{t["s1"]}"><title>{label}: {n:,} words ({n / total:.1%})</title></rect>')
        out.append(f'  <text x="{label_w + width + 8:.1f}" y="{y + 12}" font-size="13" fill="{t["muted"]}">{n / total:.1%} · {n:,}</text>')
    foot = top + 16 + len(rows) * 26 + 14
    out.append(f'  <line x1="{label_w - .5}" y1="{top + 12}" x2="{label_w - .5}" y2="{foot - 14}" stroke="{t["line"]}"/>')
    out.append(f'  <text x="0" y="{foot + 6}" font-size="12" fill="{t["muted"]}">Source: BCN LeyChile, edition of {s["latest_version"]}. Spent = expired or superseded. Counts from data/summary.json and data/weave.json.</text>')
    return svg(W, foot + 14, "\n".join(out), "Share of the constitution's words that are spent, and which reform era wrote the words in force")


def main():
    summary = json.loads((ROOT / "data/summary.json").read_text(encoding="utf-8"))
    weave = json.loads((ROOT / "data/weave.json").read_text(encoding="utf-8"))
    findings = load_findings()
    OUT.mkdir(exist_ok=True)
    for name, t in THEMES.items():
        (OUT / f"logo-{name}.svg").write_text(logo(t), encoding="utf-8")
        (OUT / f"tiles-{name}.svg").write_text(tiles(t, summary, findings), encoding="utf-8")
        (OUT / f"text-{name}.svg").write_text(charts(t, summary, weave), encoding="utf-8")
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("*.svg"))))


if __name__ == "__main__":
    main()
