// Externalized benchmark cards, category filters, lightbox, and theme toggle
// for docs/site/benchmarks.html so strict CSP (`script-src 'self'`) passes
// with zero inline scripts.
(() => {
  const RAW = 'https://raw.githubusercontent.com/ZedPL/zed-benchmarks/main/charts/';
  const REPO = 'https://github.com/ZedPL/zed-benchmarks/tree/main/benchmarks/';

  const BENCHMARKS = [
    { id: 'fannkuch_redux', title: 'Fannkuch-Redux', cat: 'numeric', desc: 'Integer permutation flipping & tight indexed loop swaps.' },
    { id: 'nbody', title: 'N-Body Simulation', cat: 'numeric', desc: 'Double-precision pairwise gravitational integration.' },
    { id: 'spectral_norm', title: 'Spectral Norm', cat: 'numeric', desc: 'Dense floating-point matrix-vector eigenvalue power iteration.' },
    { id: 'mandelbrot', title: 'Mandelbrot Set', cat: 'numeric', desc: 'Data-parallel complex-plane escape-time bitmap generation.' },
    { id: 'binary_trees', title: 'Binary Trees (N=18)', cat: 'memory', desc: 'High-churn recursive tree allocation, traversal, and deterministic Perceus in-place reuse (0.41x wall, 0.66x insns, 0.45x RSS).' },
    { id: 'graph_dijkstra', title: 'Graph Dijkstra', cat: 'memory', desc: 'Priority-queue shortest paths over weighted sparse graphs.' },
    { id: 'word_freq_hash', title: 'Word Frequency Hash', cat: 'strings', desc: 'Streaming tokenization and hash-map frequency aggregation.' },
    { id: 'json_escape_scan', title: 'JSON Escape Scan', cat: 'strings', desc: 'Byte-level string scanning and escaped-output construction (0.795x vs. GCC -O3).' },
    { id: 'levenshtein_dp', title: 'Levenshtein Wavefront DP', cat: 'strings', desc: '2D dynamic-programming table compiled to tiled parallel diagonals (0.896x on bddicken_levenshtein).', optional: true },
  ];

  const root = document.documentElement;
  const themeBtn = document.getElementById('theme-toggle');
  themeBtn?.addEventListener('click', () => {
    const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
    root.setAttribute('data-theme', next);
    themeBtn.textContent = next === 'dark' ? 'Light Mode' : 'Dark Mode';
  });

  function escapeHtml(value) {
    return String(value ?? '')
      .replaceAll('&', '&amp;')
      .replaceAll('<', '&lt;')
      .replaceAll('>', '&gt;')
      .replaceAll('"', '&quot;')
      .replaceAll("'", '&#39;');
  }

  const scalingSection = document.getElementById('scaling-section');
  const scalingImg = document.getElementById('scaling-chart-img');
  if (scalingImg && scalingSection) {
    if (scalingImg.complete && scalingImg.naturalWidth > 0) scalingSection.hidden = false;
    scalingImg.addEventListener('load', () => { scalingSection.hidden = false; });
    scalingImg.addEventListener('error', () => { scalingSection.hidden = true; });
  }

  const lightbox = document.getElementById('chart-lightbox');
  const lightboxImg = document.getElementById('lightbox-img');
  const lightboxTitle = document.getElementById('lightbox-title');
  document.getElementById('lightbox-close')?.addEventListener('click', () => lightbox?.close());
  lightbox?.addEventListener('click', (ev) => {
    if (ev.target === lightbox) lightbox.close();
  });

  function openLightbox(src, title) {
    if (!lightbox || !lightboxImg || !lightboxTitle) return;
    lightboxImg.src = src;
    lightboxImg.alt = title;
    lightboxTitle.textContent = title;
    lightbox.showModal();
  }

  document.querySelectorAll('.bench-overview-grid .bench-img-frame img, #scaling-chart-img').forEach((img) => {
    img.addEventListener('click', () => openLightbox(img.src, img.alt));
  });

  const grid = document.getElementById('bench-grid');
  const cards = [];
  if (grid) {
    for (const b of BENCHMARKS) {
      const fig = document.createElement('figure');
      fig.className = 'bench-card';
      fig.dataset.cat = b.cat;
      const src = `${RAW}${b.id}.svg`;
      const loading = b.optional ? 'eager' : 'lazy';
      fig.innerHTML = `
        <div class="bench-card-head">
          <h3>${escapeHtml(b.title)}</h3>
          <a class="bench-src-link" href="${escapeHtml(REPO + b.id)}" target="_blank" rel="noopener noreferrer">Source &rarr;</a>
        </div>
        <div class="bench-img-frame">
          <img src="${escapeHtml(src)}" alt="${escapeHtml(b.title)} pure-Zed SVG benchmark comparison across languages" loading="${loading}">
        </div>
        <figcaption>${escapeHtml(b.desc)}</figcaption>
      `;
      const img = fig.querySelector('img');
      img?.addEventListener('click', () => openLightbox(src, `${b.title} — Language Comparison`));
      if (b.optional) {
        fig.hidden = true;
        if (img && img.complete && img.naturalWidth > 0) { fig.hidden = false; fig.dataset.available = 'true'; }
        img?.addEventListener('load', () => { fig.hidden = false; fig.dataset.available = 'true'; });
        img?.addEventListener('error', () => { fig.hidden = true; fig.dataset.available = 'false'; });
      } else {
        fig.dataset.available = 'true';
      }
      grid.appendChild(fig);
      cards.push(fig);
    }
  }

  document.querySelectorAll('.bench-filter').forEach((btn) => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('.bench-filter').forEach((b) => b.classList.remove('is-active'));
      btn.classList.add('is-active');
      const cat = btn.dataset.cat;
      for (const card of cards) {
        if (card.dataset.available === 'false') {
          card.hidden = true;
          continue;
        }
        card.hidden = cat !== 'all' && card.dataset.cat !== cat;
      }
    });
  });
})();
