# Notebooks: from mixed-sign Coxeter graphs to pseudo-Anosov maps

These notebooks ask how the reflection groups of this repository relate to mapping classes of
surfaces. They are working notes for review, by the author and by an outside expert in
mapping class groups. They are not part of the dissertation.

Every claim carries one of these labels:

| Label | Meaning |
| :--- | :--- |
| **Lean** | Proved in `lean/` |
| **Proof here** | Proved in the notebook, on paper; not in Lean |
| **Cited** | A known theorem from the literature |
| **Computed** | Checked by the code, on the cases listed and no others |
| **Conjecture** | Neither proved nor cited |

## The notebooks

| | Notebook | Question | Reviewer needs |
| :--- | :--- | :--- | :--- |
| 1 | [`01-reflections-to-twists.qmd`](01-reflections-to-twists.qmd) | What is the map from signed graphs to mapping classes, and in what sense is it a functor? | Linear algebra; Dehn twists for sections 3 and 4 |
| 2 | [`02-pseudo-anosov-census.qmd`](02-pseudo-anosov-census.qmd) | Which signed graphs give pseudo-Anosov classes? | Nielsen–Thurston theory, fibered links |
| 3 | [`03-signed-trees.qmd`](03-signed-trees.qmd) | Is the conjecture of notebook 2 a theorem for trees? | Arborescent links, continued fractions |
| 4 | [`04-signed-cycles.qmd`](04-signed-cycles.qmd) | Is it a theorem for single cycles? How do braid generators, reflections and Dehn twists fit together? | Braid groups, 3-manifolds that fiber over the circle |
| 5 | [`05-one-manifold.qmd`](05-one-manifold.qmd) | Which 3-manifolds do signed cycles give, and which node order stretches least? | Hyperbolic Dehn filling, fibered faces |
| 6 | [`06-mirrors-and-spirals.qmd`](06-mirrors-and-spirals.qmd) | What does a ray do between two, three and four mirrors, and what is the category behind it? | Linear algebra; Fukaya–Seidel categories for the last question only |

Planned, in the order they look most useful:

| | Notebook | Question |
| :--- | :--- | :--- |
| 7 | Stretch factors | How far is the stretch factor from the spectral radius, as a function of the signs? |
| 8 | Adding a node | How do both change when a node is added? This starts from the graph-growth theorems in `lean/MixedSignCoxeter/GraphGrowth.lean`. |

## Running them

```bash
pip install -e ".[dev]" jupyter
quarto render notebooks/01-reflections-to-twists.qmd
quarto render notebooks/02-pseudo-anosov-census.qmd
quarto render notebooks/03-signed-trees.qmd
quarto render notebooks/04-signed-cycles.qmd
quarto render notebooks/05-one-manifold.qmd
quarto render notebooks/06-mirrors-and-spirals.qmd
```

Notebook 2 reads `data/pseudo_anosov_census.json`. To recompute it, install SnapPy with
`pip install -e ".[surfaces]"` and run `python scripts/analysis/pseudo_anosov_census.py`.
Notebook 3 reads
`data/signed_tree_census.json`, from `python scripts/analysis/signed_tree_census.py`, and notebook 4 reads
`data/signed_cycle_census.json`, from `python scripts/analysis/signed_cycle_census.py`,
and notebook 5 reads `data/one_manifold_census.json`, from `python scripts/analysis/one_manifold_census.py`. The code behind them is
`mapping_class.py`, `signed_trees.py` and `signed_cycles.py` in `src/mixed_sign_coxeter/`.
