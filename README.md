# Mixed-Sign Coxeter Systems


<img src="assets/hex-sticker.png" align="right" width="160" alt="Mixed-Sign Coxeter Systems hex sticker" />

Python package, Lean 4 formalization, interactive Shiny Explorer, Manim
presentation, and Quarto research portal supporting:

> Johnathon Kyle Armstrong, *Principal Elements of Mixed-Sign Coxeter
> Systems*, Ph.D. Dissertation, Florida State University, 2012 ([FSU
> Digital Library
> PDF](https://repository.lib.fsu.edu/islandora/object/fsu:182755/datastream/PDF/view)
> ·
> [Download](https://repository.lib.fsu.edu/islandora/object/fsu:182755/datastream/PDF/download)).

- **Research Portal (Quarto + GitHub Pages):**
  <https://jkylearmstrong.github.io/mixed.sign.coxeter.systems/>
- **Interactive Explorer (In-Browser Shinylive):**
  <https://jkylearmstrong.github.io/mixed.sign.coxeter.systems/explorer.html>
- **Full Writeup & Verification Notes:**
  ([HTML](docs/mixed_sign_coxeter.html) ·
  [PDF](docs/mixed_sign_coxeter.pdf) ·
  [source](docs/mixed_sign_coxeter.qmd)) and [computational
  verifications note](docs/verifications.md).

## Repository Layout

| Directory / File | Contents |
|:---|:---|
| `src/mixed_sign_coxeter/` | Python package: `ReflectionSystem`, `MixedSignCoxeterGraph`, group/root utilities, Appendix A–D catalogs, and exhaustive searches (`isomorphisms.py`, `finite_search.py`, `principal_search.py`) |
| `lean/MixedSignCoxeter/` | `sorry`-free Lean 4 (`v4.35.0` + Mathlib) formalization across 26 modules covering Chapters 1–3 (Howlett’s formula, bipartite & tree conjugacy, Deletion/Exchange & Coxeter presentation, positive roots and length (Prop. 3.10) with faithfulness of the geometric representation, parabolic transfer, spectral classification & interlacing, and counterexamples) |
| `explorer/` & `website/explorer.qmd` | Interactive **Shiny for Python** explorer (`explorer/app.py`) + in-browser **Shinylive** page (`website/explorer.qmd`) for building signed graphs, comparing linear vs. bipartite principal orderings, and checking theorems |
| `data/theorems.yml` | Shared traceability registry connecting Dissertation → Lean 4 → Python → Interactive Explorer |
| `slides/` | 11-scene Manim presentation (`dissertation_deck.py`) backed by exact package computations (`deck_content.py`) and speaker script (`SCRIPT.md`) |
| `website/` | Quarto research portal source (`_quarto.yml`, `index.qmd`, `dissertation.qmd`, `lean-verification.qmd`, `spectral-results.qmd`, `examples.qmd`, `explorer.qmd`) rendering to `docs/` |
| `docs/` | Rendered Quarto research portal HTML output, plus the full writeup (`mixed_sign_coxeter.qmd` source with `bib.bib`, and its HTML/PDF/DOCX) and `verifications.md` |
| `scripts/` | Maintenance & analysis scripts: `sync_theorem_registry.py` (refreshes `data/theorems.yml` source links), `lean_module_graph.py` (regenerates the Lean dependency diagrams), `statement_clusters.py` (TF-IDF clustering of the 107 dissertation statements vs. sections and Lean views), `generate_hex_sticker.py` |

## Python Package & Tests

``` bash
pip install -e ".[dev]"
pytest -v
```

``` python
import sys
sys.path.insert(0, "src")

from mixed_sign_coxeter import MixedSignCoxeterGraph

g = MixedSignCoxeterGraph.example_3_33()
print("Bipartite:", g.is_bipartite())
print("Linear principal spectral radius:   ", round(g.spectral_radius([0, 1, 2, 3, 4, 5]), 5))
print("Bipartite principal spectral radius:", round(g.spectral_radius([0, 3, 5, 1, 2, 4]), 5))
```

    Bipartite: True
    Linear principal spectral radius:    3.05129
    Bipartite principal spectral radius: 5.55193

## Lean 4 Formalization & Mathlib4 Upstreaming

``` bash
cd lean
lake exe cache get
lake build
```

General results from `lean/MixedSignCoxeter/` are staged in Mathlib style in `lean/MathlibDraft/`
(built with `lake build MathlibDraft`). They were proposed to
[`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) in 11 PRs
([mathlib4#46496](https://github.com/leanprover-community/mathlib4/pull/46496),
[mathlib4#46497](https://github.com/leanprover-community/mathlib4/pull/46497),
[mathlib4#46507](https://github.com/leanprover-community/mathlib4/pull/46507),
[mathlib4#46508](https://github.com/leanprover-community/mathlib4/pull/46508),
[mathlib4#46513](https://github.com/leanprover-community/mathlib4/pull/46513), and the stacked
drafts [mathlib4#46498](https://github.com/leanprover-community/mathlib4/pull/46498),
[mathlib4#46505](https://github.com/leanprover-community/mathlib4/pull/46505),
[mathlib4#46506](https://github.com/leanprover-community/mathlib4/pull/46506),
[mathlib4#46509](https://github.com/leanprover-community/mathlib4/pull/46509),
[mathlib4#46510](https://github.com/leanprover-community/mathlib4/pull/46510),
[mathlib4#46512](https://github.com/leanprover-community/mathlib4/pull/46512)); all 11 were closed
unmerged on 2026-11-27 pending a design discussion on the Lean Zulip. See
[`docs/review-v0.0.1.md`](docs/review-v0.0.1.md) for the upstreaming plan.

## Interactive Shiny Explorer

Use the **in-browser Shinylive Explorer** at
[jkylearmstrong.github.io/mixed.sign.coxeter.systems/explorer.html](https://jkylearmstrong.github.io/mixed.sign.coxeter.systems/explorer.html)
(no installation required), or run the full local Shiny for Python app
backed by `mixed_sign_coxeter` and `data/theorems.yml`:

``` bash
pip install -r explorer/requirements.txt
shiny run explorer/app.py
```

## Slides & Website

``` bash
# Manim slides (requires LaTeX for MathTex)
pip install -e ".[manim]"
manim -pql slides/dissertation_deck.py TitleOverviewScene

# Render the full Quarto portal or README.md
quarto render website
quarto render README.qmd
```
