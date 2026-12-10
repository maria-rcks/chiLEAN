#!/usr/bin/env python3
"""Build the static interactive LeanCarta website into `site/dist/`.

Copies `site/style.css`, `site/engine.js`, bundles compact JSON payloads from `data/`,
and emits 4 clean static pages:
- `site/dist/index.html`         (Home: Cloth of Threads, Dead-Law Audit, Faults, Ribbons, Powers, Cases, Base-256)
- `site/dist/write/index.html`   (Live Reform Bill Workbench with JS engine, #lint, #test, diff & standalone .lean export)
- `site/dist/explore/index.html` (1980-2026 Amendment & Article Explorer for all 257 provisions)
- `site/dist/library/index.html` (Searchable Catalog of all 361 kernel-checked statements)
"""

from __future__ import annotations

import html
import json
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
SITE = ROOT / "site"
DIST = SITE / "dist"


def nav_html(active: str, prefix: str = "") -> str:
    links = [
        ("home", f"{prefix}index.html", "Hallazgos"),
        ("write", f"{prefix}write/index.html", "Escribir reforma"),
        ("explore", f"{prefix}explore/index.html", "Explorar 1980–2026"),
        ("library", f"{prefix}library/index.html", "Biblioteca de pruebas"),
    ]
    nav_items = "".join(
        f'<a href="{href}" class="{"active" if k == active else ""}">{lbl}</a>'
        for k, href, lbl in links
    )
    return f"""<header class="topbar">
  <div class="topbar-inner">
    <a class="brand" href="{prefix}index.html">LeanCarta <span>Constitución de Chile · Lean 4</span></a>
    <nav class="nav">{nav_items}</nav>
  </div>
</header>"""


def footer_html(summary: dict) -> str:
    return f"""<footer>
  <div class="wrap">
    <strong>LeanCarta</strong> — Formalización de la Constitución Política de la República de Chile ({summary['first_version']} a {summary['latest_version']}) en Lean 4.36 puro (sin Mathlib, 0 <code>sorry</code>, 0 <code>native_decide</code>).<br>
    Fuente oficial: Biblioteca del Congreso Nacional de Chile (BCN LeyChile, DL 3.464 y Decreto 100). Código y pruebas bajo licencia Apache 2.0; el texto constitucional pertenece al dominio público. No constituye texto oficial ni asesoría jurídica.
  </div>
</footer>"""


def page_shell(title: str, active: str, prefix: str, body: str, summary: dict, script_html: str = "") -> str:
    return f"""<!doctype html>
<html lang="es">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <title>{html.escape(title)}</title>
  <link rel="stylesheet" href="{prefix}style.css">
</head>
<body>
{nav_html(active, prefix)}
{body}
{footer_html(summary)}
{script_html}
</body>
</html>
"""


def build_home(summary: dict, faults: dict) -> str:
    dl = summary["dead_law_summary"]
    live_pct = round(100 - dl["combined_dead_pct"], 1)
    ch15_pct = round(100 * dl["ch15_expired_words"] / dl["total_words"], 1)
    tr_pct = round(100 * dl["transitories_expired_words"] / dl["total_words"], 1)

    body = f"""<main class="wrap">
  <div class="hero">
    <div class="eyebrow">Verificación formal · BCN LeyChile {summary['first_version']} → {summary['latest_version']}</div>
    <h1>La Constitución de Chile, y cada reforma desde 1980, como código que un computador verifica.</h1>
    <p class="lead">
      Los {summary['total_provisions']} artículos y disposiciones transitorias de la Carta de 1980 (DL 3.464 y Decreto 100),
      sus {summary['total_versions']} versiones oficiales y {summary['total_reforms']} leyes de reforma constitucional
      en {summary['lean_lines']:,} líneas de Lean 4 puro — con {summary['total_checked_statements']} proposiciones verificadas por el kernel y 0 <code>sorry</code>.
    </p>
    <div class="stats-row">
      <div class="stat-card">
        <div class="stat-val">{summary['lean_lines']:,}</div>
        <div class="stat-lbl">Líneas de Lean 4.36 puro</div>
        <div class="stat-sub">{summary['lean_hand_lines']:,} a mano · {summary['lean_generated_lines']:,} generadas · sin Mathlib</div>
      </div>
      <div class="stat-card">
        <div class="stat-val">{summary['total_checked_statements']}</div>
        <div class="stat-lbl">Proposiciones verificadas (0 sorry)</div>
        <div class="stat-sub">{summary['theorem_decls']} teoremas · {summary['cite_decls']} citas · {summary['test_decls']} tests · {summary['bill_fits_decls']} proyectos</div>
      </div>
      <div class="stat-card">
        <div class="stat-val">{summary['mutants_rejected']:,} / {summary['mutants_total']:,}</div>
        <div class="stat-lbl">Mutaciones de historia rechazadas</div>
        <div class="stat-sub">0 sobrevivientes en las {summary['in_force_today']} normas vigentes</div>
      </div>
      <div class="stat-card">
        <div class="stat-val">{summary['total_versions']} versiones</div>
        <div class="stat-lbl">{summary['total_reforms']} reformas · {summary['total_edits']:,} ediciones exactas</div>
        <div class="stat-sub">100% replay byte a byte (1980–2026)</div>
      </div>
    </div>

    <div class="cloth-card">
      <div class="cloth-head">
        <div>
          <div class="cloth-title">Tejido constitucional: {dl['total_words']:,} palabras vigentes por época de redacción</div>
          <div class="cloth-sub">Cada hebra representa palabras de los {summary['in_force_today']} preceptos activos hoy, coloreadas por la reforma que las escribió (calculado con <code>Article.blame</code>).</div>
        </div>
        <div class="cloth-controls">
          <button class="btn btn-dark" id="play-btn">▶ Reproducir 1980–2026</button>
          <input type="range" id="year-slider" min="1980" max="2026" value="2026" aria-label="Año constitucional">
          <span id="year-label" style="font-family:var(--mono);font-size:13px;min-width:44px">2026</span>
        </div>
      </div>
      <canvas id="weave-canvas" width="1060" height="290"></canvas>
      <div class="cloth-legend" id="weave-legend"></div>
      <div class="cloth-hover">
        <span id="weave-tip">Pasa el cursor sobre cualquier franja para inspeccionar el artículo y su época.</span>
        <span id="weave-era-stats"></span>
      </div>
    </div>
  </div>

  <section id="dead-law">
    <h2>El {dl['combined_dead_pct']}% del texto vigente hoy es derecho caduco o superado</h2>
    <p class="sec-lead">
      Solo el 27,4% de las palabras de la Constitución actual (15.361 de {dl['total_words']:,}) sobrevive desde 1980.
      En contraste, {dl['combined_dead_words']:,} palabras ({dl['combined_dead_pct']}%) corresponden a los dos procesos constituyentes rechazados
      (Arts. 130–161) y a {summary['transitories_status']['expired'] + summary['transitories_status']['contradicted']} disposiciones transitorias expiradas o contradichas.
    </p>
    <div class="dead-bar" aria-label="Proporción de texto vigente vs derecho caduco">
      <div class="dead-seg" style="width:{live_pct}%;background:#217a3c">Operativo · {live_pct}%</div>
      <div class="dead-seg" style="width:{ch15_pct}%;background:#c93b2b">Arts. 130–161 caducos · {ch15_pct}%</div>
      <div class="dead-seg" style="width:{tr_pct}%;background:#a97312">44 Transitorias caducas · {tr_pct}%</div>
    </div>
    <div class="dead-meta">
      <span><strong>32 de 35 artículos</strong> del Capítulo XV ({ch15_pct}% de la Constitución, &gt;95% de los bytes del Capítulo XV) regulan plebiscitos de 2020 y 2023 ya rechazados.</span>
      <span>Verificado en <code>Carta.Cases.ConstituentRemnants.thirty_two_expired_articles</code>.</span>
    </div>
  </section>

  <section id="faults">
    <h2>{faults['total']} hallazgos verificados en el texto oficial ({summary['latest_version']})</h2>
    <p class="sec-lead">
      Contradicciones literales, erratas en el texto oficial de BCN, cargos abolidos, normas caducas y colapsos de quórum — cada afirmación vinculada a su teorema o auditoría mecánica.
    </p>
    <div class="filter-row" id="fault-filters"></div>
    <div class="grid-2" id="faults-grid"></div>
  </section>

  <section id="ribbons">
    <h2>Líneas de tiempo probadas para cada día desde 1980</h2>
    <p class="sec-lead">
      Con <code>Article.follows_sound</code>, una afirmación sobre todos los días <code>d ≥ 19800811</code> se reduce a verificar las versiones históricas finitas en el kernel de Lean.
    </p>
    <div class="ribbon-list" id="ribbons-list"></div>
  </section>

  <section id="cases">
    <h2>Seis teoremas y casos constitucionales probados en Lean</h2>
    <p class="sec-lead">Cada modelo parte de citas verificadas por el compilador (<code>cite</code>) y prueba consecuencias lógicas y aritméticas sin <code>sorry</code>.</p>
    <div class="grid-3">
      <div class="card">
        <div class="card-head"><h3>La laguna de Gödel en Chile (1980)</h3><span class="badge b-proved">proved</span></div>
        <p>El Art. 118 original blindó los Capítulos I, VII, X y XI con doble Congreso, pero olvidó proteger el propio Capítulo XIV de reforma — permitiendo desmontar el cerrojo en dos pasos lícitos hasta la reforma de 1989.</p>
        <span class="thm-tag">Amendment.chile_1980_quorum_collapse</span>
      </div>
      <div class="card">
        <div class="card-head"><h3>Paridad 4/7: Constitución = Ley Interpretativa</h3><span class="badge b-proved">proved</span></div>
        <p>La Ley 21.481 (2022) rebajó toda reforma constitucional a 4/7 (89 diputados, 29 senadores: -15 y -5 respecto de 2/3), igualando el quórum de leyes interpretativas (Art. 66) y, entre 2022 y 2023, el de leyes orgánicas.</p>
        <span class="thm-tag">Cases.QuorumParity.camara_parity</span>
      </div>
      <div class="card">
        <div class="card-head"><h3>Ida y vuelta del voto obligatorio</h3><span class="badge b-proved">proved</span></div>
        <p>El Art. 15 fue obligatorio (1980–2009), voluntario (2009–2023, Ley 20.337) y volvió a ser obligatorio (2023, Ley 21.524). Pero la Transitoria 23ª sigue rigiendo la «voluntariedad del voto» en el texto vigente.</p>
        <span class="thm-tag">Cases.CompulsoryVote.t23_contradicts_a15</span>
      </div>
      <div class="card">
        <div class="card-head"><h3>Estado de Emergencia sin techo</h3><span class="badge b-proved">proved</span></div>
        <p>El Art. 42 limita cada prórroga a 15 días y a 30 días desde la sexta (Ley 21.654), reduciendo a la mitad las votaciones anuales (24 → 12), pero sin fijar límite acumulado: puede prolongarse indefinidamente.</p>
        <span class="thm-tag">Cases.EmergencyLoop.unbounded_duration</span>
      </div>
      <div class="card">
        <div class="card-head"><h3>El bypass por Transitoria (Retiros AFP)</h3><span class="badge b-proved">proved</span></div>
        <p>Las mociones parlamentarias sobre seguridad social están bloqueadas por el Art. 65 inc. 4° N° 6, pero la vía de reforma transitoria del Art. 127 (T39, T50) sortea la iniciativa exclusiva presidencial con 4/7.</p>
        <span class="thm-tag">Cases.TransitoryBypass.transitory_bypasses_art65</span>
      </div>
      <div class="card">
        <div class="card-head"><h3>Enclaves 1980 → 2005: de 5 a 0</h3><span class="badge b-proved">proved</span></div>
        <p>Rastreamos 5 enclaves autoritarios (Art. 8, senadores vitalicios, FF.AA. garantes, COSENA) y 3 garantías democráticas: los enclaves caen [5, 4, 0, 0] mientras las garantías suben [0, 1, 2, 3].</p>
        <span class="thm-tag">Transition.enclave_count_trajectory</span>
      </div>
    </div>
  </section>

  <section id="powers">
    <h2>Evolución de actores institucionales (1980–2026)</h2>
    <p class="sec-lead">Frecuencia de menciones constitucionales de cada órgano a lo largo de las {summary['total_versions']} versiones oficiales desde 1980 hasta 2026.</p>
    <div class="chart-box" id="powers-chart"></div>
  </section>

  <section id="base256">
    <h2>Cómo funciona: el texto como número en base 256</h2>
    <p class="sec-lead">
      Cada artículo se almacena como un único natural <code>Nat</code> formado por sus bytes UTF-8 en base 256.
      Cortar una cláusula o verificar una cita se vuelve división y módulo en el kernel de Lean (<code>Text.splice_bytes</code>).
    </p>
    <div class="num-widget">
      <div>
        <label for="b256-in" style="display:block;font-size:12.5px;font-weight:600;margin-bottom:6px">Escribe texto en español (UTF-8):</label>
        <input id="b256-in" class="num-input" value="república" maxlength="40">
        <p style="font-size:12.5px;color:var(--muted);margin-top:8px">
          Incluso los acentos (<code>ú</code> = bytes <code>195, 186</code>) se codifican sin pérdida. En Lean, <code>law!"república"</code> construye exactamente este <code>Text</code>.
        </p>
      </div>
      <div class="num-out" id="b256-out"></div>
    </div>
  </section>

  <section>
    <h2>Prueba una reforma en tu navegador</h2>
    <p class="sec-lead">
      Edita cualquier artículo de la Constitución con el lenguaje <code>bill</code>, revisa referencias rotas con <code>#lint</code> y ejecuta las {summary['charter_tests']} pruebas constitucionales de <code>Charter.lean</code> al instante.
    </p>
    <div style="display:flex;gap:10px;flex-wrap:wrap">
      <a class="btn btn-primary" href="write/index.html">Abrir editor de reformas →</a>
      <a class="btn" href="explore/index.html">Explorar los {summary['total_provisions']} artículos (1980–2026)</a>
      <a class="btn" href="library/index.html">Ver las {summary['total_checked_statements']} proposiciones verificadas</a>
    </div>
  </section>
</main>"""

    script = r"""<script type="module">
const [weave, faultsData, powersData] = await Promise.all([
  fetch('data/weave.json').then(r => r.json()),
  fetch('data/faults.json').then(r => r.json()),
  fetch('data/powers.json').then(r => r.json()),
]);

/* ---------- 1. Cloth of Threads Canvas ---------- */
const canvas = document.getElementById('weave-canvas');
const ctx = canvas.getContext('2d');
const slider = document.getElementById('year-slider');
const yearLabel = document.getElementById('year-label');
const tip = document.getElementById('weave-tip');
const eraStatsEl = document.getElementById('weave-era-stats');
const legendEl = document.getElementById('weave-legend');
const playBtn = document.getElementById('play-btn');

const ERA_MAX_YEAR = [1980, 1989, 2003, 2005, 2018, 2023, 2026];
const hiddenEras = new Set();
let segments = [];

function drawWeave(maxYear) {
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const W = canvas.clientWidth || 1060;
  const H = 290;
  if (canvas.width !== Math.round(W * dpr) || canvas.height !== Math.round(H * dpr)) {
    canvas.width = Math.round(W * dpr);
    canvas.height = Math.round(H * dpr);
  }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.fillStyle = '#0e0d0b';
  ctx.fillRect(0, 0, W, H);

  const rows = 28;
  const rowH = (H - 16) / rows;
  const barH = Math.max(3, rowH * 0.64);
  const totalWords = weave.total_words;
  const totalPx = rows * (W - 20);
  const pxPerWord = totalPx / totalWords;

  let cursor = 0;
  let visibleWords = 0;
  segments = [];

  for (const art of weave.articles) {
    for (const [ei, count] of art.rle) {
      const eraYear = ERA_MAX_YEAR[ei];
      const active = eraYear <= maxYear && !hiddenEras.has(ei);
      const lenPx = count * pxPerWord;
      if (active) {
        visibleWords += count;
        ctx.fillStyle = weave.eras[ei].color;
        let rem = lenPx;
        let cur = cursor;
        while (rem > 0.1) {
          const row = Math.floor(cur / (W - 20));
          if (row >= rows) break;
          const x = 10 + (cur - row * (W - 20));
          const avail = (W - 10) - x;
          const take = Math.min(rem, avail);
          const y = 8 + row * rowH + (rowH - barH) / 2;
          ctx.fillRect(x, y, Math.max(0.7, take), barH);
          if (take >= 1.5) segments.push({ x, y, w: take, h: barH, art: art.title, id: art.id, era: weave.eras[ei].label, count });
          cur += take;
          rem -= take;
        }
      }
      cursor += lenPx;
    }
    cursor += 1.4; // subtle gap between articles
  }
  const pct = (100 * visibleWords / totalWords).toFixed(1);
  eraStatsEl.textContent = `${visibleWords.toLocaleString('es-CL')} / ${totalWords.toLocaleString('es-CL')} palabras visibles (${pct}%)`;
}

weave.eras.forEach((era, idx) => {
  const tot = weave.totals[era.id] || 0;
  const pct = (100 * tot / weave.total_words).toFixed(1);
  const el = document.createElement('span');
  el.className = 'leg-item';
  el.innerHTML = `<span class="swatch" style="background:${era.color}"></span>${era.label} (${pct}%)`;
  el.onclick = () => {
    if (hiddenEras.has(idx)) { hiddenEras.delete(idx); el.classList.remove('dim'); }
    else { hiddenEras.add(idx); el.classList.add('dim'); }
    drawWeave(+slider.value);
  };
  legendEl.appendChild(el);
});

slider.addEventListener('input', () => {
  yearLabel.textContent = slider.value;
  drawWeave(+slider.value);
});

let timer = null;
playBtn.addEventListener('click', () => {
  if (timer) { clearInterval(timer); timer = null; playBtn.textContent = '▶ Reproducir 1980–2026'; return; }
  slider.value = '1980';
  yearLabel.textContent = '1980';
  drawWeave(1980);
  playBtn.textContent = '⏸ Pausar';
  timer = setInterval(() => {
    const nxt = +slider.value + 1;
    if (nxt > 2026) { clearInterval(timer); timer = null; playBtn.textContent = '▶ Reproducir 1980–2026'; return; }
    slider.value = String(nxt);
    yearLabel.textContent = String(nxt);
    drawWeave(nxt);
  }, 110);
});

canvas.addEventListener('mousemove', e => {
  const r = canvas.getBoundingClientRect();
  const mx = e.clientX - r.left, my = e.clientY - r.top;
  const hit = segments.find(s => mx >= s.x && mx <= s.x + s.w && my >= s.y - 2 && my <= s.y + s.h + 2);
  if (hit) tip.textContent = `${hit.art} · ${hit.era} (${hit.count} palabras en este tramo)`;
});

drawWeave(2026);
window.addEventListener('resize', () => drawWeave(+slider.value));

/* ---------- 2. Faults Filter & Grid ---------- */
const families = ['Todos', ...new Set(faultsData.faults.map(f => f.family))];
let activeFam = 'Todos';
const filterRow = document.getElementById('fault-filters');
const faultsGrid = document.getElementById('faults-grid');

function renderFaults() {
  filterRow.innerHTML = '';
  for (const fam of families) {
    const b = document.createElement('button');
    b.className = 'pill' + (fam === activeFam ? ' active' : '');
    const cnt = fam === 'Todos' ? faultsData.faults.length : faultsData.faults.filter(f => f.family === fam).length;
    b.textContent = `${fam} (${cnt})`;
    b.onclick = () => { activeFam = fam; renderFaults(); };
    filterRow.appendChild(b);
  }
  const items = activeFam === 'Todos' ? faultsData.faults : faultsData.faults.filter(f => f.family === activeFam);
  faultsGrid.innerHTML = items.map(f => {
    const famCls = 'b-' + f.family.toLowerCase();
    const grCls = f.grade === 'proved' ? 'b-proved' : 'b-mechanical';
    return `<div class="card">
      <div class="card-head">
        <h3>${f.head}</h3>
        <div style="display:flex;gap:5px">
          <span class="badge ${famCls}">${f.family}</span>
          <span class="badge ${grCls}">${f.grade}</span>
        </div>
      </div>
      <p>${f.why}</p>
      <div style="margin-top:8px;display:flex;justify-content:space-between;align-items:center;gap:8px;flex-wrap:wrap">
        <span style="font-family:var(--mono);font-size:11px;color:var(--muted)">Art. ${f.art}${f.other_art ? ' / ' + f.other_art : ''} · desde ${f.since}</span>
        ${f.thm ? `<span class="thm-tag">${f.thm}</span>` : ''}
      </div>
    </div>`;
  }).join('');
}
renderFaults();

/* ---------- 3. Kernel-Proved Timeline Ribbons ---------- */
const RIBBONS = [
  { label: 'Art. 8 — Proscripción ideológica', thm: 'Days.class_struggle_ban', ranges: [[1980, 1989.63, '#c93b2b']], dates: '1980–1989' },
  { label: 'Art. 8 — Principio de probidad', thm: 'Days.probity_principle', ranges: [[2005.65, 2026.3, '#217a3c']], dates: '2005–hoy' },
  { label: 'Art. 5 inc. 2° — Tratados de DD.HH.', thm: 'Days.human_rights_treaties', ranges: [[1989.63, 2026.3, '#2358b8']], dates: '1989–hoy' },
  { label: 'Art. 15 — Sufragio obligatorio', thm: 'Days.compulsory_vote', ranges: [[1980, 2009.25, '#1d8078'], [2023.01, 2026.3, '#1d8078']], dates: '1980–09 · 2023–hoy' },
  { label: 'Art. 25 — Mandato presidencial (8 / 6 / 4 años)', thm: 'Days.presidential_term_partition', ranges: [[1980, 1994.17, '#c93b2b'], [1994.17, 2005.65, '#a97312'], [2005.65, 2026.3, '#217a3c']], dates: '8a · 6a · 4a' },
  { label: 'Art. 49 — Senadores designados y vitalicios', thm: 'Days.life_senators', ranges: [[1980, 2005.65, '#c93b2b']], dates: '1980–2005' },
  { label: 'Art. 101 — FF.AA. "garantes del orden"', thm: 'Days.armed_forces_guarantors', ranges: [[1980, 2005.65, '#c93b2b']], dates: '1980–2005' },
  { label: 'Art. 19 N° 12 — Censura cinematográfica', thm: 'Days.film_censorship', ranges: [[1980, 2001.65, '#c93b2b']], dates: '1980–2001' },
  { label: 'Art. 127 — Quórum reforma: 2/3 → 4/7', thm: 'Days.amendment_four_sevenths', ranges: [[1989.63, 2022.64, '#a97312'], [2022.64, 2026.3, '#6b46c1']], dates: '2/3 → 4/7 (2022)' },
  { label: 'Art. 19 N° 1 — Neuroderechos (pionero mundial)', thm: 'Days.neurorights', ranges: [[2021.82, 2026.3, '#6b46c1']], dates: '2021–hoy' },
];
const minY = 1980, maxY = 2026.3;
document.getElementById('ribbons-list').innerHTML = RIBBONS.map(r => {
  const bars = r.ranges.map(([a, b, col]) => {
    const left = ((a - minY) / (maxY - minY) * 100).toFixed(2);
    const width = ((b - a) / (maxY - minY) * 100).toFixed(2);
    return `<div class="ribbon-bar" style="left:${left}%;width:${width}%;background:${col}"></div>`;
  }).join('');
  return `<div class="ribbon-row">
    <div class="ribbon-lbl">${r.label}<small>${r.thm}</small></div>
    <div class="ribbon-track">${bars}</div>
    <div class="ribbon-dates">${r.dates}</div>
  </div>`;
}).join('');

/* ---------- 4. Institutional Powers SVG Chart ---------- */
const SHOW_ACTORS = [
  { id: 'Presidente', label: 'Presidente de la República', color: '#c93b2b' },
  { id: 'Congreso', label: 'Congreso Nacional', color: '#2358b8' },
  { id: 'Senado', label: 'Senado', color: '#1d8078' },
  { id: 'TC', label: 'Tribunal Constitucional', color: '#6b46c1' },
  { id: 'SERVEL', label: 'SERVEL / TRICEL', color: '#a97312' },
  { id: 'COSENA', label: 'COSENA', color: '#5f5b53' },
];
const pts = powersData.series;
const toYr = d => +String(d).slice(0,4) + (+String(d).slice(4,6)-1)/12;
const maxVal = Math.max(...pts.flatMap(p => SHOW_ACTORS.map(a => p.actors[a.id] || 0)));
const W = 1020, H = 260, padL = 44, padR = 230, padT = 18, padB = 30;
const sx = d => padL + ((toYr(d) - 1980) / (2026.5 - 1980)) * (W - padL - padR);
const sy = v => H - padB - (v / (maxVal * 1.08)) * (H - padT - padB);

let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Evolución de menciones institucionales 1980-2026">`;
for (let y = 0; y <= maxVal; y += 50) {
  const py = sy(y).toFixed(1);
  svg += `<line x1="${padL}" y1="${py}" x2="${W - padR}" y2="${py}" stroke="#ece6db" />`;
  svg += `<text x="${padL - 8}" y="${+py + 4}" text-anchor="end" font-size="11" fill="#6f6a60" font-family="monospace">${y}</text>`;
}
for (const yr of [1980, 1989, 1995, 2005, 2015, 2020, 2026]) {
  const px = sx(yr * 10000 + 101).toFixed(1);
  svg += `<line x1="${px}" y1="${padT}" x2="${px}" y2="${H - padB}" stroke="#f0ebe2" stroke-dasharray="3,3" />`;
  svg += `<text x="${px}" y="${H - 10}" text-anchor="middle" font-size="11" fill="#6f6a60" font-family="monospace">${yr}</text>`;
}
SHOW_ACTORS.forEach((act, idx) => {
  const dAttr = pts.map((p, i) => `${i === 0 ? 'M' : 'L'}${sx(p.day).toFixed(1)},${sy(p.actors[act.id] || 0).toFixed(1)}`).join(' ');
  svg += `<path d="${dAttr}" fill="none" stroke="${act.color}" stroke-width="2.2" />`;
  const last = pts[pts.length - 1].actors[act.id] || 0;
  const ly = padT + 14 + idx * 24;
  svg += `<rect x="${W - padR + 14}" y="${ly - 8}" width="10" height="10" rx="2" fill="${act.color}" />`;
  svg += `<text x="${W - padR + 30}" y="${ly + 1}" font-size="11.5" fill="#1a1917">${act.label} (${last})</text>`;
});
svg += `</svg>`;
document.getElementById('powers-chart').innerHTML = svg;

/* ---------- 5. Base-256 Live Widget ---------- */
const bIn = document.getElementById('b256-in');
const bOut = document.getElementById('b256-out');
const enc = new TextEncoder();
function renderB256() {
  const s = bIn.value;
  const bytes = Array.from(enc.encode(s));
  let num = 0n, mul = 1n;
  for (const b of bytes) { num += BigInt(b) * mul; mul *= 256n; }
  bOut.innerHTML =
    `<span class="k">-- Lean 4 Text literal</span>\n` +
    `law!"${s.replace(/\\/g,'\\\\').replace(/"/g,'\\"')}"\n\n` +
    `<span class="k">len   :=</span> <span class="v">${bytes.length}</span> bytes UTF-8\n` +
    `<span class="k">bytes :=</span> [${bytes.join(', ')}]\n` +
    `<span class="k">code  :=</span> <span class="v">${num.toString()}</span>`;
}
bIn.addEventListener('input', renderB256);
renderB256();
</script>"""
    return page_shell("LeanCarta — Constitución de Chile en Lean 4", "home", "", body, summary, script)


def build_write(summary: dict, presets: list[dict]) -> str:
    presets_json = json.dumps(presets, ensure_ascii=False)
    body = f"""<main class="wrap" style="padding-top:26px">
  <div class="eyebrow">Motor dual JS + Lean 4 · verificado por tools/agree.mjs</div>
  <h1 style="font-size:34px">Escribir y verificar una reforma constitucional</h1>
  <p class="lead" style="font-size:15.5px;margin-bottom:18px">
    Redacta una reforma usando la sintaxis <code>bill</code> de LeanCarta. Cada cláusula se verifica contra el texto vigente de BCN LeyChile ({summary['latest_version']}), ejecuta el linter <code>#lint</code> y corre los {summary['charter_tests']} invariantes de <code>Charter.lean</code>.
  </p>

  <div class="toolbar">
    <span style="font-size:12.5px;font-weight:600;color:var(--muted)">Proyectos de ejemplo:</span>
    <div id="preset-btns" style="display:flex;gap:6px;flex-wrap:wrap"></div>
    <button class="btn btn-primary" id="dl-lean" style="margin-left:auto">⬇ Descargar .lean</button>
  </div>

  <div class="wb-grid">
    <div>
      <div class="panel">
        <h3><span>Código de reforma (<code>LeanCarta.Lang.Bill</code>)</span><span id="status-badge" class="badge b-pass">OK</span></h3>
        <textarea id="bill-editor" class="code-editor" spellcheck="false"></textarea>
        <div id="clause-status" style="margin-top:10px;font-size:12.5px"></div>
      </div>

      <div class="panel">
        <h3><span>Salida de <code>#lint</code></span><span id="lint-count" class="badge b-mechanical">0</span></h3>
        <div id="lint-out" style="font-size:13px"></div>
      </div>
    </div>

    <div>
      <div class="panel">
        <h3>Vista previa del cambio (diff)</h3>
        <div id="diff-out" class="diff-box"></div>
      </div>

      <div class="panel">
        <h3><span>Invariantes de <code>Charter.lean</code> (<code>#test</code>)</span><span id="test-summary" class="badge b-pass">36 / 36</span></h3>
        <div id="tests-out" style="max-height:360px;overflow-y:auto"></div>
      </div>
    </div>
  </div>
</main>"""

    script = rf"""<script type="module">
import {{ parse, enact, lint, test, diff }} from '../engine.js';

const PRESETS = {presets_json};
const [law, charter] = await Promise.all([
  fetch('../data/law.json').then(r => r.json()),
  fetch('../data/charter.json').then(r => r.json()),
]);

const editor = document.getElementById('bill-editor');
const presetBox = document.getElementById('preset-btns');
const statusBadge = document.getElementById('status-badge');
const clauseStatus = document.getElementById('clause-status');
const lintCount = document.getElementById('lint-count');
const lintOut = document.getElementById('lint-out');
const diffOut = document.getElementById('diff-out');
const testSummary = document.getElementById('test-summary');
const testsOut = document.getElementById('tests-out');
const dlBtn = document.getElementById('dl-lean');

PRESETS.forEach((p, idx) => {{
  const b = document.createElement('button');
  b.className = 'btn';
  b.textContent = p.label;
  b.onclick = () => {{ editor.value = p.code; run(); }};
  presetBox.appendChild(b);
  if (idx === 0) editor.value = p.code;
}});

function esc(s) {{ return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }}

function run() {{
  try {{
    const bill = parse(editor.value);
    const res = enact(bill, law);
    if (!res.ok) {{
      statusBadge.className = 'badge b-fail';
      statusBadge.textContent = 'ERROR EN CLÁUSULA';
      clauseStatus.innerHTML = res.steps.map(s =>
        s.ok ? `<div style="color:var(--green)">✓ cláusula "${{esc(s.sec)}}" (${{esc(s.art)}}) calza</div>`
             : `<div style="color:var(--accent)">✗ cláusula "${{esc(s.sec)}}": ${{esc(s.error)}}</div>`
      ).join('');
      lintCount.textContent = '—';
      lintOut.innerHTML = '<span style="color:var(--muted)">Corrige las cláusulas para ejecutar #lint.</span>';
      diffOut.innerHTML = '<span style="color:var(--muted)">Sin vista previa hasta que todas las cláusulas calcen.</span>';
      return;
    }}
    statusBadge.className = 'badge b-pass';
    statusBadge.textContent = `${{res.steps.length}} CLÁUSULAS OK`;
    clauseStatus.innerHTML = res.steps.map(s =>
      `<div style="color:var(--green)">✓ cláusula "${{esc(s.sec)}}" (${{esc(s.art)}} · ${{esc(s.op)}}) calza byte a byte</div>`
    ).join('');

    const findings = lint(res, law);
    lintCount.textContent = `${{findings.length}} hallazgos`;
    lintCount.className = 'badge ' + (findings.some(f => f.kind === 'dangling') ? 'b-fail' : 'b-mechanical');
    lintOut.innerHTML = findings.length
      ? findings.map(f => `<div style="padding:5px 0;border-bottom:1px solid var(--surface-alt)"><span class="badge b-${{f.kind === 'dangling' ? 'logic' : 'mechanical'}}">${{esc(f.kind)}}</span> ${{esc(f.text)}}</div>`).join('')
      : '<span style="color:var(--green)">Sin advertencias de referencias rotas, duplicados ni quórum especial.</span>';

    const touched = Object.keys(res.after);
    diffOut.innerHTML = touched.map(id => {{
      const before = law[id] ?? '(no existía)';
      const after = res.after[id] ?? '(DEROGADO)';
      const chunks = diff(before, after).map(([txt, k]) =>
        k === 'same' ? esc(txt) : `<span class="diff-${{k}}">${{esc(txt)}}</span>`
      ).join('');
      return `<div style="margin-bottom:16px"><div style="font-family:var(--mono);font-size:11.5px;color:var(--blue);margin-bottom:4px">Artículo ${{esc(id)}}</div>${{chunks}}</div>`;
    }}).join('');

    const tRes = test(charter, res, law);
    const failed = tRes.filter(t => !t.ok);
    testSummary.textContent = `${{tRes.length - failed.length}} / ${{tRes.length}} vigentes`;
    testSummary.className = 'badge ' + (failed.length ? 'b-fail' : 'b-pass');
    const ordered = [...failed, ...tRes.filter(t => t.ok)];
    testsOut.innerHTML = ordered.map(t =>
      `<div class="test-item ${{t.ok ? '' : 'failed'}}">
        <span class="badge ${{t.ok ? 'b-pass' : 'b-fail'}}">${{t.ok ? '✓' : '✗'}}</span>
        <div><strong><code>${{esc(t.n)}}</code></strong> <span style="color:var(--muted);font-size:11.5px">(${{esc(t.s)}})</span><div style="color:var(--muted);font-size:12.5px">${{esc(t.d)}}</div></div>
      </div>`
    ).join('');
  }} catch (err) {{
    statusBadge.className = 'badge b-fail';
    statusBadge.textContent = 'SINTAXIS';
    clauseStatus.innerHTML = `<div style="color:var(--accent)">✗ ${{esc(err.message)}}</div>`;
  }}
}}

editor.addEventListener('input', run);
dlBtn.addEventListener('click', () => {{
  const content = `import LeanCarta.Charter\nimport LeanCarta.Lang.Lint\n\nnamespace Carta\n\n${{editor.value.trim()}}\n\nend Carta\n`;
  const blob = new Blob([content], {{ type: 'text/plain;charset=utf-8' }});
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = 'MiReforma.lean';
  a.click();
}});
run();
</script>"""
    return page_shell("Escribir reforma — LeanCarta", "write", "../", body, summary, script)


def build_explore(summary: dict) -> str:
    body = f"""<main class="wrap" style="padding-top:26px">
  <div class="eyebrow">Archivo histórico completo · 1980–2026</div>
  <h1 style="font-size:34px">Explorar los {summary['total_provisions']} artículos y sus {summary['total_edits']:,} reformas</h1>
  <p class="lead" style="font-size:15.5px;margin-bottom:18px">
    Inspecciona cualquier artículo permanente, disposición transitoria o precepto derogado antes de 2005 (como el antiguo Art. 8 o las transitorias de 1980).
  </p>

  <div class="toolbar">
    <input id="exp-search" class="search-input" placeholder="Buscar por número, capítulo o palabra (ej: 19, probidad, plebiscito, T12)...">
    <select id="exp-chap" class="select-input"><option value="">Todos los capítulos</option></select>
  </div>

  <div class="explore-grid">
    <div class="art-list" id="art-list"></div>
    <div class="panel" id="art-detail">Selecciona un artículo a la izquierda.</div>
  </div>
</main>"""

    script = r"""<script type="module">
import { diff } from '../engine.js';
const articles = await fetch('../data/articles.json').then(r => r.json());

const searchEl = document.getElementById('exp-search');
const chapEl = document.getElementById('exp-chap');
const listEl = document.getElementById('art-list');
const detailEl = document.getElementById('art-detail');

const chaps = [...new Set(articles.map(a => a.chapter_key))];
chaps.forEach(c => {
  const o = document.createElement('option');
  o.value = c;
  o.textContent = c;
  chapEl.appendChild(o);
});

let selected = articles.find(a => a.id === '15') || articles[0];
function esc(s) { return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }

function replayTo(art, idxLimit) {
  let cur = art.adopted;
  const enc = new TextEncoder(), dec = new TextDecoder();
  let buf = cur != null ? enc.encode(cur) : null;
  for (let i = 0; i < idxLimit; i++) {
    const e = art.edits[i];
    if (e.op === 'create') buf = enc.encode(e.new);
    else if (e.op === 'omit') buf = null;
    else if (e.op === 'splice') {
      const ob = enc.encode(e.old), nb = enc.encode(e.new);
      const next = new Uint8Array(buf.length - ob.length + nb.length);
      next.set(buf.subarray(0, e.pos), 0);
      next.set(nb, e.pos);
      next.set(buf.subarray(e.pos + ob.length), e.pos + nb.length);
      buf = next;
    }
  }
  return buf != null ? dec.decode(buf) : null;
}

function renderDetail(art, stepIdx = null) {
  // Group edit indices by unique date
  const dates = [{ date: '1980-08-11', label: 'Original 1980 (DL 3.464)', upto: 0 }];
  art.edits.forEach((e, i) => {
    const last = dates[dates.length - 1];
    if (last.date === e.date && dates.length > 1) { last.upto = i + 1; }
    else dates.push({ date: e.date, label: `${e.date} · ${e.source}`, upto: i + 1 });
  });
  const activeStep = stepIdx == null ? dates.length - 1 : stepIdx;
  const textNow = replayTo(art, dates[activeStep].upto);
  const textPrev = activeStep > 0 ? replayTo(art, dates[activeStep - 1].upto) : null;

  let textHtml = '';
  if (textNow == null) textHtml = '<em style="color:var(--accent)">No vigente / derogado en esta fecha.</em>';
  else if (activeStep > 0 && textPrev != null) {
    textHtml = diff(textPrev, textNow).map(([t, k]) => k === 'same' ? esc(t) : `<span class="diff-${k}">${esc(t)}</span>`).join('');
  } else {
    textHtml = esc(textNow);
  }

  detailEl.innerHTML = `
    <div style="display:flex;justify-content:space-between;align-items:baseline;gap:10px;flex-wrap:wrap;margin-bottom:8px">
      <h2 style="font-size:24px;margin:0">${esc(art.title)}</h2>
      <span class="badge ${art.today != null ? 'b-proved' : 'b-logic'}">${art.today != null ? 'Vigente 2026' : 'Derogado'}</span>
    </div>
    <div style="font-size:12.5px;color:var(--muted);margin-bottom:12px">
      ${esc(art.chapter_title)}${art.pre2005_key && art.pre2005_key !== art.id ? ` · Pre-2005: Art. ${esc(art.pre2005_key)}` : ''} · ${art.edits.length} ediciones registradas
    </div>
    <div class="filter-row" id="ver-pills"></div>
    <div class="diff-box">${textHtml}</div>
    <div class="edit-log">
      ${art.edits.length ? art.edits.map((e, i) =>
        `<div class="edit-item"><div class="meta">#${i+1} · ${esc(e.date)} · ${esc(e.source)} · <code>${esc(e.op)}</code></div>` +
        (e.op === 'splice'
          ? `<div><span class="diff-old">${esc(e.old.slice(0,180))}</span> <span class="diff-new">${esc(e.new.slice(0,180))}</span></div>`
          : e.op === 'create' ? `<div><span class="diff-new">Creado (${e.new.length} caracteres)</span></div>`
          : `<div><span class="diff-old">Derogado</span></div>`) +
        `</div>`
      ).join('') : '<div style="font-size:13px;color:var(--muted)">Sin reformas desde 1980.</div>'}
    </div>`;

  const pills = document.getElementById('ver-pills');
  dates.forEach((d, idx) => {
    const b = document.createElement('button');
    b.className = 'pill' + (idx === activeStep ? ' active' : '');
    b.textContent = d.label;
    b.onclick = () => renderDetail(art, idx);
    pills.appendChild(b);
  });
}

function renderList() {
  const q = searchEl.value.trim().toLowerCase();
  const ch = chapEl.value;
  const filtered = articles.filter(a => {
    if (ch && a.chapter_key !== ch) return false;
    if (!q) return true;
    return a.id.toLowerCase().includes(q) || a.title.toLowerCase().includes(q) ||
      (a.today || '').toLowerCase().includes(q) || (a.adopted || '').toLowerCase().includes(q);
  });
  listEl.innerHTML = '';
  for (const a of filtered) {
    const div = document.createElement('div');
    div.className = 'art-row' + (selected && selected.id === a.id ? ' active' : '');
    div.innerHTML = `<span>${esc(a.title)}</span><small>${a.edits.length} ed.</small>`;
    div.onclick = () => { selected = a; renderList(); renderDetail(a); };
    listEl.appendChild(div);
  }
}

searchEl.addEventListener('input', renderList);
chapEl.addEventListener('change', renderList);
renderList();
renderDetail(selected);
</script>"""
    return page_shell("Explorar 1980–2026 — LeanCarta", "explore", "../", body, summary, script)


def build_library(summary: dict) -> str:
    body = f"""<main class="wrap" style="padding-top:26px">
  <div class="eyebrow">Biblioteca verificada por Lean 4.36 · 0 sorry · axiomas estándar</div>
  <h1 style="font-size:34px">Todas las proposiciones ({summary['total_checked_statements']})</h1>
  <p class="lead" style="font-size:15.5px;margin-bottom:18px">
    Índice completo de los {summary['theorem_decls']} teoremas, {summary['cite_decls']} citas literales (<code>cite</code>) y {summary['test_decls']} invariantes de <code>Charter.lean</code> (más {summary['bill_fits_decls']} pruebas <code>*_fits</code> generadas por los proyectos de reforma).
  </p>

  <div class="toolbar">
    <input id="lib-search" class="search-input" placeholder="Buscar por nombre, archivo, cita o descripción (ej: stands_iff, neuroderechos, obligatorio)...">
    <select id="lib-kind" class="select-input">
      <option value="">Todos los tipos</option>
      <option value="theorem">theorem ({summary['theorem_decls']})</option>
      <option value="cite">cite ({summary['cite_decls']})</option>
      <option value="test">test ({summary['test_decls']})</option>
    </select>
  </div>

  <table class="thm-table">
    <thead>
      <tr><th>Tipo</th><th>Declaración</th><th>Ubicación</th><th>Descripción / Cita</th></tr>
    </thead>
    <tbody id="lib-body"></tbody>
  </table>
</main>"""

    script = r"""<script type="module">
const data = await fetch('../data/theorems.json').then(r => r.json());
const searchEl = document.getElementById('lib-search');
const kindEl = document.getElementById('lib-kind');
const tbody = document.getElementById('lib-body');
function esc(s) { return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }

function render() {
  const q = searchEl.value.trim().toLowerCase();
  const k = kindEl.value;
  const rows = data.items.filter(it => {
    if (k && it.kind !== k) return false;
    if (!q) return true;
    return (it.name + ' ' + it.ns + ' ' + it.file + ' ' + (it.doc || '') + ' ' + (it.quote || '')).toLowerCase().includes(q);
  });
  tbody.innerHTML = rows.slice(0, 400).map(it => {
    const badgeCls = it.kind === 'theorem' ? 'b-proved' : it.kind === 'cite' ? 'b-mechanical' : 'b-status';
    const desc = it.quote ? `«${esc(it.quote)}» (Art. ${esc(it.art)} @ ${it.day})` : esc(it.doc || '—');
    return `<tr>
      <td><span class="badge ${badgeCls}">${esc(it.kind)}</span></td>
      <td><code>${esc(it.ns)}.${esc(it.name)}</code></td>
      <td style="font-family:var(--mono);font-size:11.5px;color:var(--muted)">${esc(it.file)}:${it.line}</td>
      <td>${desc}</td>
    </tr>`;
  }).join('');
}
searchEl.addEventListener('input', render);
kindEl.addEventListener('change', render);
render();
</script>"""
    return page_shell("Biblioteca de pruebas — LeanCarta", "library", "../", body, summary, script)


def main() -> int:
    if DIST.exists():
        shutil.rmtree(DIST)
    (DIST / "data").mkdir(parents=True)
    (DIST / "write").mkdir(parents=True)
    (DIST / "explore").mkdir(parents=True)
    (DIST / "library").mkdir(parents=True)

    summary = json.loads((DATA / "summary.json").read_text(encoding="utf-8"))
    faults = json.loads((DATA / "faults.json").read_text(encoding="utf-8"))
    idx = json.loads((DATA / "index.json").read_text(encoding="utf-8"))

    # Copy static assets & JSON payloads
    shutil.copy2(SITE / "style.css", DIST / "style.css")
    shutil.copy2(SITE / "engine.js", DIST / "engine.js")
    for fn in ("weave.json", "faults.json", "powers.json", "charter.json", "theorems.json", "summary.json"):
        shutil.copy2(DATA / fn, DIST / "data" / fn)

    # Compact law.json (id -> today text) and articles.json (for /explore/)
    law = {}
    articles_bundle = []
    for row in idx["articles"]:
        a = json.loads((DATA / "history" / f"{row['id']}.json").read_text(encoding="utf-8"))
        law[row["id"]] = a["today"]
        articles_bundle.append({
            "id": a["id"],
            "title": a["title"],
            "chapter_key": a["chapter_key"],
            "chapter_title": a["chapter_title"],
            "pre2005_key": a["pre2005_key"],
            "adopted": a["adopted"],
            "today": a["today"],
            "edits": [
                {
                    "date": e["date"],
                    "source": e["source"]["label"],
                    "op": e["op"],
                    **({"pos": e["pos"], "old": e["old"], "new": e["new"]} if e["op"] == "splice" else {}),
                    **({"new": e["new"]} if e["op"] == "create" else {}),
                }
                for e in a["edits"]
            ],
        })

    (DIST / "data" / "law.json").write_text(
        json.dumps(law, separators=(",", ":"), ensure_ascii=False), encoding="utf-8"
    )
    (DIST / "data" / "articles.json").write_text(
        json.dumps(articles_bundle, separators=(",", ":"), ensure_ascii=False), encoding="utf-8"
    )

    # Load all 4 real bills as presets for /write/
    presets = []
    for fname, label in [
        ("B_Vote16.lean", "Voto a los 16 (Art. 13)"),
        ("B_RestoreRigidity.lean", "Restaurar 2/3 (Art. 127)"),
        ("B_CleanDeadLaw.lean", "Depurar derecho caduco (5 cláusulas)"),
        ("B_Reelection.lean", "Reelección inmediata (Art. 25)"),
    ]:
        src = (ROOT / "LeanCarta" / "Bills" / fname).read_text(encoding="utf-8")
        # Extract the `bill ...` block cleanly
        m_start = src.find("bill ")
        m_end = src.find("\nend ")
        snippet = src[m_start:m_end].strip() if m_start >= 0 else src
        presets.append({"label": label, "code": snippet})

    (DIST / "index.html").write_text(build_home(summary, faults), encoding="utf-8")
    (DIST / "write" / "index.html").write_text(build_write(summary, presets), encoding="utf-8")
    (DIST / "explore" / "index.html").write_text(build_explore(summary), encoding="utf-8")
    (DIST / "library" / "index.html").write_text(build_library(summary), encoding="utf-8")

    print(f"built static site -> {DIST} ({sum(1 for _ in DIST.rglob('*') if _.is_file())} files)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
