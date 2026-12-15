# Blog

Serve this directory over HTTP. No build step. The browser loads [marked](https://github.com/markedjs/marked), highlight.js and KaTeX on demand.

Publish by adding the next `content/<id>.md` file. Keep IDs contiguous from 0. The browser probes 1, 2, 4, 8, … until a 404, skips malformed posts and routes by hash (`#/id`).

```md
---
title: Post title
date: 2026-04-12
image: a.webp, b.webp
---

Post body
```

Only `title` is required. Omit `date` to hide the header. Use `post: false` for navigation pages or `archive: true` for unlisted posts.

Separate media with commas. Use `image` for files in `images/` or full URLs, and `audio` or `video` for files in `data/`. Videos also accept embed URLs. Set `canvas: true` for a generated banner.
