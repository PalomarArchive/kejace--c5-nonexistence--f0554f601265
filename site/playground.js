const VERTS = [];
for (let m = 0; m < 16; m++) {
  const c = [0,1,2,3].map(k => ((m >> k) & 1) ? 1 : -1);
  const parity = ((m & 1) + ((m >> 1) & 1) + ((m >> 2) & 1) + ((m >> 3) & 1)) % 2;
  VERTS.push({ c, parity });
}
const EDGES = [];
for (let i = 0; i < 16; i++)
  for (let k = 0; k < 4; k++) {
    const j = i ^ (1 << k);
    if (i < j) EDGES.push([i, j]);
  }

let aXW = 0.5, aYZ = 0.35, aXY = 0.4, spinning = true, dragging = false, lx = 0, ly = 0;

function proj4(v, cx, cy, sc) {
  let [x, y, z, w] = v;
  // XW rotation
  let nx = x*Math.cos(aXW) - w*Math.sin(aXW), nw = x*Math.sin(aXW) + w*Math.cos(aXW);
  x = nx; w = nw;
  // YZ rotation
  let ny = y*Math.cos(aYZ) - z*Math.sin(aYZ), nz = y*Math.sin(aYZ) + z*Math.cos(aYZ);
  y = ny; z = nz;
  // XY rotation
  nx = x*Math.cos(aXY) - y*Math.sin(aXY); ny = x*Math.sin(aXY) + y*Math.cos(aXY);
  x = nx; y = ny;
  const p4 = 2.8 / (3.4 - w);
  const x3 = x * p4, y3 = y * p4, z3 = z * p4;
  const p3 = 3.6 / (4.2 - z3 * 0.5);
  return [cx + x3 * sc * p3, cy - y3 * sc * p3, w];
}

function draw() {
  const canvas = document.getElementById('tess-canvas');
  if (!canvas) return;
  const ctx = canvas.getContext('2d');
  const W = canvas.width, H = canvas.height;
  ctx.clearRect(0, 0, W, H);
  const pts = VERTS.map(v => proj4(v.c, W / 2, H / 2, 72));
  ctx.strokeStyle = 'rgba(74, 85, 104, 0.35)';
  ctx.lineWidth = 1.3;
  for (const [i, j] of EDGES) {
    ctx.beginPath(); ctx.moveTo(pts[i][0], pts[i][1]); ctx.lineTo(pts[j][0], pts[j][1]); ctx.stroke();
  }
  pts.forEach((p, idx) => {
    ctx.fillStyle = VERTS[idx].parity === 0 ? '#1e3a5f' : '#c05621';
    ctx.beginPath(); ctx.arc(p[0], p[1], 4.5 + p[2] * 0.9, 0, Math.PI * 2); ctx.fill();
  });
  if (spinning && !dragging) { aXW += 0.008; aYZ += 0.005; }
  requestAnimationFrame(draw);
}

const CONTROLS = [
  {
    id: 'mmd', label: 'Mult. Mixed Diff (mmd)',
    eq: '∏_{wt even} x_v − ∏_{wt odd} x_v = 0  (multiplicative alternating 4-cube)',
    clauses: [['AbsIrreducible', true], ['Admissible', true], ['Consistent5', true], ['E3-core (nonlinear)', true], ['E1-edge (no lift)', false]],
    witness: 'Fails ONLY E1-edge: along any direction i, the edge-potential ratio φ_w(x, y) = y / x collapses the 16-vertex 4-cube equation to a 3-cube relation on the 8 edge ratios. Kernel-checked: <code>not_isBHCCPoly_mmd</code>.'
  },
  {
    id: 'sbkp', label: 'Facet-Lifted sBKP',
    eq: 'P(x) = sBKP(x|_{v_4=0}) · sBKP(x|_{v_4=1})  (reducible product of 3D facets)',
    clauses: [['AbsIrreducible', false], ['Generic Admissible', false], ['Consistent5 (not proved)', false], ['E1-edge (not proved)', false]],
    witness: 'Fails both AbsIrreducible and generic admissibility (<code>sbkpLift_unrepaired_gap</code> proves no admissible domain is generic in its solution locus; <code>Consistent5</code> and <code>E1Edge</code> are not established for this lift). Kernel-checked: <code>not_isBHCCPoly_sbkpLift</code>.'
  },
  {
    id: 'lin', label: 'Linear Rank-1',
    eq: '∑_{v ∈ {0,1}⁴} (-1)^{wt(v)} x_v = 0  (linear difference equation)',
    clauses: [['AbsIrreducible', true], ['Admissible', true], ['Consistent5', true], ['E3-core (nonlinear)', false], ['E1-edge (no lift)', false]],
    witness: 'Fails E3-core & E1-edge: already linear (trivial gauge γ = 1) and lifts via additive edge potentials φ_w(x, y) = y − x. Kernel-checked: <code>not_isBHCCPoly_linearRankOne</code>.'
  }
];

function highlightLean() {
  document.querySelectorAll('pre.lean-stmt code').forEach(el => {
    let s = el.textContent.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');
    s = s.replace(/\b(theorem|def|abbrev|structure|inductive|namespace|end|where|by|fun|let|in|if|then|else|match|with|∀|∃)\b/g, '<span class="lk">$1</span>');
    s = s.replace(/\b(MvPolynomial|Vertex|Fin|Prop|Type|Set|Nat|ℕ|ℝ|ℤ|Field|IsAlgClosed|CharZero|Irreducible|CommRing|IsDomain|Algebra|Module|Function)\b/g, '<span class="lt">$1</span>');
    s = s.replace(/(¬|∧|∨|↔|→|↦|≤|≥|≠)/g, '<span class="ls">$1</span>');
    el.innerHTML = s;
  });
}

function renderControl(idx) {
  const c = CONTROLS[idx];
  document.getElementById('ctrl-detail').innerHTML = `<strong>${c.label}</strong><br>${c.eq}`;
  document.getElementById('ctrl-pills').innerHTML = c.clauses
    .map(([name, ok]) => `<span class="pill ${ok ? 'ok' : 'no'}">${ok ? '✓' : '✗'} ${name}</span>`).join('');
  document.getElementById('ctrl-witness').innerHTML = c.witness;
}

window.addEventListener('DOMContentLoaded', () => {
  highlightLean();
  const cbtns = document.getElementById('ctrl-buttons');
  CONTROLS.forEach((c, idx) => {
    const b = document.createElement('button');
    b.textContent = c.label;
    if (idx === 0) b.className = 'active';
    b.onclick = () => {
      cbtns.querySelectorAll('button').forEach((x, k) => x.classList.toggle('active', k === idx));
      renderControl(idx);
    };
    cbtns.appendChild(b);
  });
  renderControl(0);

  const canvas = document.getElementById('tess-canvas');
  canvas.addEventListener('pointerdown', e => { dragging = true; lx = e.clientX; ly = e.clientY; });
  window.addEventListener('pointerup', () => { dragging = false; });
  window.addEventListener('pointermove', e => {
    if (!dragging) return;
    aXY += (e.clientX - lx) * 0.01; aXW += (e.clientY - ly) * 0.01;
    lx = e.clientX; ly = e.clientY;
  });
  const btn = document.getElementById('tess-spin');
  btn.onclick = () => { spinning = !spinning; btn.classList.toggle('active', spinning); };
  document.getElementById('tess-reset').onclick = () => { aXW = 0.5; aYZ = 0.35; aXY = 0.4; };
  draw();
});
