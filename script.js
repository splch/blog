const content = document.querySelector("main");
const nav = document.querySelector("#nav");
const esc = (s) => s.replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`);

// Share in-flight work, but allow a retry after a failure.
function once(load) {
  let pending;
  return () => pending ??= load().catch((error) => {
    pending = null;
    throw error;
  });
}

// Markdown and its optional extensions load independently of the post list.
function style([path, integrity, media = "all"]) {
  return new Promise((resolve) => {
    const link = document.createElement("link");
    link.rel = "stylesheet";
    link.href = "https://cdn.jsdelivr.net/npm/" + path;
    Object.assign(link, { integrity, media, crossOrigin: "anonymous" });
    link.onload = link.onerror = resolve;
    document.head.append(link);
  });
}

function library(name, ...styles) {
  return once(async () => {
    const [module] = await Promise.all([import(name), ...styles.map(style)]);
    return module.default;
  });
}

const highlight = library("highlight.js",
  ["highlight.js@11.11.1/styles/github.min.css",
    "sha384-eFTL69TLRZTkNfYZOLM+G04821K1qZao/4QLJbet1pP4tcF+fdXq/9CdqAbWRl/L",
    "(prefers-color-scheme: light)"],
  ["highlight.js@11.11.1/styles/github-dark-dimmed.min.css",
    "sha384-PiLidnnRuzFgp4qiN8oGNmktrV8ETL+6a8heAxljUX4A+3XWlocwaMn9duBUepfK",
    "(prefers-color-scheme: dark)"],
);
const math = library("marked-katex-extension",
  ["katex@0.16.45/dist/katex.min.css",
    "sha384-UA8juhPf75SzzAMA/4fo3yOU7sBJ0om7SCD2GHq0fZqZco6tr1UCV7nUbk9J90JM"],
);

const region = (type, label, html) =>
  `<div class="${type}" tabindex="0" role="region" aria-label="${label}">${html}</div>`;

async function markdown(body) {
  const [{ Marked }, hljs, katex] = await Promise.all([
    import("marked"),
    /(?:```|~~~)[ \t]*\w/.test(body) && highlight().catch(console.error),
    /\$.*\$(?=[\s?!.,:？！。，：]|$)/.test(body) && math().catch(console.error),
  ]);
  const parser = new Marked({ breaks: true });
  if (katex) parser.use(katex({ throwOnError: false }));
  if (hljs) parser.use({
    walkTokens(token) {
      if (token.type !== "code" || !token.lang) return;
      const [language] = token.lang.split(/\s+/);
      if (!hljs.getLanguage(language)) return;
      token.text = hljs.highlight(token.text, { language }).value;
      token.escaped = true;
    },
  });
  return parser.parse(body)
    .replace(/<table\b[^>]*>[\s\S]*?<\/table>/g, (t) => region("table-wrap", "Scrollable table", t))
    .replaceAll("<pre>", '<pre tabindex="0">');
}

const dates = new Intl.DateTimeFormat("en", { dateStyle: "medium" });
const cache = Object.create(null);

function load(id, priority = "low") {
  cache[id] ??= once(async () => {
    const response = await fetch(`content/${id}.md`, { priority });
    if (response.status === 404) return null;
    if (!response.ok) throw new Error(`Post ${id}: HTTP ${response.status}`);
    const [, front = "", body] = /^---\r?\n(.*?)\r?\n---(?:\r?\n|$)(.*)$/s.exec(await response.text()) || [];
    const meta = Object.fromEntries(
      Array.from(front.matchAll(/^(.+?):(.*)/gm), ([, key, value]) => [key.trim(), value.trim()]),
    );
    if (!meta.title) return;
    const date = new Date(meta.date + "T00:00");
    const time = isNaN(date) ? "" : `<time datetime="${esc(meta.date)}">${dates.format(date)}</time> · `;
    const minutes = Math.ceil(body.trim().split(/\s+/).length / 230);
    const info = `${time}${minutes} min read`;
    return { ...meta, id, body, label: esc(meta.title), info, html: once(() => markdown(body)) };
  });
  return cache[id]();
}

// Only a 404 (null) ends discovery. Skip malformed posts (undefined).
const discover = once(async () => {
  for (let i = 1; i <= 128; i *= 2) load(i).catch(() => {});
  let limit = 1;
  while ((await load(limit)) !== null) limit *= 2;
  const all = (await Promise.all(Array.from({ length: limit }, (_, id) => load(id)))).filter(Boolean);
  const pages = all.filter((p) => p.post === "false");
  nav.insertAdjacentHTML("beforeend", pages.map((p) =>
    `<a href="#/${p.id}">${p.label}</a>`).join(""));
  return all.filter((p) => p.post !== "false" && p.archive !== "true")
    .sort((a, b) => (b.date || "").localeCompare(a.date || ""));
});

function media({ canvas, audio, video, image, label }) {
  const items = (s = "") => s.split(/\s*,\s*/).filter(Boolean).map(esc);
  let html = canvas === "true" ? '<canvas id="gen-canvas" width="1200" height="300"></canvas>' : "";
  for (const src of items(audio)) {
    const name = src.split("/").pop().replace(/\.[^.]+$/, "");
    html += `<label>${name}<audio controls preload="metadata" src="data/${src}" aria-label="${name}"></audio></label>`;
  }
  if (video) html += region("gallery", "Video gallery", items(video).map((src) =>
    src.includes("://")
      ? `<iframe src="${src}" title="${label}" loading="lazy" allow="autoplay; encrypted-media; fullscreen"></iframe>`
      : `<video controls preload="metadata" src="data/${src}" aria-label="${label}"></video>`
  ).join(""));
  if (image) html += region("gallery", "Image gallery", items(image).map((src, i) =>
    `<img src="${src.includes("://") ? src : "images/" + src}" alt="${label}" ${i ? 'loading="lazy"' : 'fetchpriority="high"'}>`
  ).join(""));
  return html;
}

// De Jong attractor, varied per post by golden-ratio offsets of its id.
function drawArt(canvas, id) {
  const g = canvas.getContext("2d");
  const { width: W, height: H } = canvas;
  const seed = id * 0.618;
  const [A, B, C, D] = [1.4, -2.3, 2.4, -2.1].map((n, i) => n + ((seed * (i + 1)) % 1 - 0.5) * 0.6);
  const cx = W * (0.3 + (seed % 1) * 0.4);
  const cy = H * (0.3 + ((id * 1.414) % 1) * 0.4);
  g.fillStyle = `hsla(${((id * 137.5) % 360) | 0},70%,55%,.05)`;
  for (let i = 0, x = 0, y = 0; i < 60000; i++) {
    [x, y] = [Math.sin(A * y) - Math.cos(B * x), Math.sin(C * x) - Math.cos(D * y)];
    g.fillRect(cx + x * W / 7, cy + y * H / 7, 1, 1);
  }
}

function excerpt(body) {
  const text = (/^[\p{L}\p{N}].*/mu.exec(body)?.[0] ?? "")
    .replace(/<[^>]*>/g, "")
    .replace(/\[([^\]]+)\]\([^)]+\)/g, "$1")
    .replace(/[*_`]/g, "");
  return esc(text.length > 160 ? text.slice(0, 160) + "…" : text);
}

function display(html, title = "Posts") {
  content.innerHTML = html;
  scrollTo(0, 0);
  document.title = `${title} | ${location.hostname}`;
  document.querySelector("#announcer").textContent = document.title;
  const target = content.querySelector("h1") || content;
  target.tabIndex = -1;
  target.focus({ preventScroll: true });
}

let listHTML;
function showList(posts) {
  listHTML ??= '<input id="q" type="search" placeholder="Filter" aria-label="Filter posts">' +
    posts.map((p) => `<a href="#/${p.id}"><strong>${p.label}</strong> ` +
      `<small>${p.info}</small><span>${excerpt(p.body)}</span></a>`
    ).join("");
  display(listHTML);
  const links = content.querySelectorAll("a");
  content.querySelector("#q").oninput = (event) => {
    const query = event.target.value.toLowerCase();
    for (const link of links) link.hidden = !link.textContent.toLowerCase().includes(query);
  };
}

function showPost(post, body) {
  const header = post.date ? `<header><h1>${post.label}</h1><p>${post.info}</p></header>` : "";
  display(`<article>${header}${media(post)}${body}</article>`, post.title);
  const canvas = content.querySelector("#gen-canvas");
  if (canvas) drawArt(canvas, post.id);
}

function addLinks(posts, post) {
  const i = posts.indexOf(post);
  if (i < 0 || posts.length < 2) return;
  const older = posts[i + 1], newer = posts[i - 1];
  const prev = older ? `<a rel="prev" href="#/${older.id}">← ${older.label}</a>` : "";
  const next = newer ? `<a rel="next" href="#/${newer.id}">${newer.label} →</a>` : "";
  content.querySelector("article").insertAdjacentHTML("beforeend", `<nav aria-label="Posts">${prev}${next}</nav>`);
}

// Show a deep link before discovery starts. Only the latest navigation may update the page.
let view = 0;
async function render() {
  const seq = ++view;
  const id = location.hash.startsWith("#/") ? location.hash.slice(2) : "";
  let post;
  try {
    if (id) {
      const found = /^\d+$/.test(id) && await load(id, "high");
      const entry = found || await load("not-found");
      const body = await entry.html();
      if (seq !== view) return;
      showPost(entry, body);
      post = entry;
    } else if (!listHTML) content.textContent = "Loading…";

    const posts = await discover();
    if (seq !== view) return;
    for (const link of nav.querySelectorAll("a"))
      link.ariaCurrent = link.hash === "#/" + id ? "page" : null;
    if (post) addLinks(posts, post);
    else showList(posts);
  } catch (error) {
    console.error(error);
    if (seq === view && !post) content.textContent = "Failed to load. Please refresh.";
    if (id && !post) discover().catch(console.error);
  }
}

addEventListener("hashchange", () => {
  if (!location.hash || location.hash.startsWith("#/")) render();
});
render();
