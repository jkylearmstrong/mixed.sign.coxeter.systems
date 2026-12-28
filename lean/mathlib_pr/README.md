# Patches staged for Mathlib

Two independent patches, each against Mathlib master at
[`b7808c32`](https://github.com/leanprover-community/mathlib4/commit/b7808c32e98265187e4a9da8ff7380cebbf94efc)
(2026-12-28, Lean 4.38.0-rc2). Each builds there without warnings, passes `lint-style`, and uses only
`propext`, `Classical.choice` and `Quot.sound`. `#lint` finds nothing in the new code.
**Nothing here has been posted to Mathlib.**

To try one, in a Mathlib clone:

```
git switch -c my-branch master
git apply path/to/1-bipartite-odd-cycles.patch
lake exe cache get && lake build Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
```

## 1. `1-bipartite-odd-cycles.patch` (+50, -5)

| Declaration | Says |
|---|---|
| `Walk.even_length_bypass_iff` | if all cycles are even, `Walk.bypass` keeps the parity of the length |
| `isBipartite_iff_forall_isCycle_even_length` | bipartite iff every cycle has even length |
| `isBipartite_iff_forall_free_cycleGraph` | bipartite iff `(cycleGraph (2 * n + 3)).Free G` for all `n` |

- **How the proof works.** Mathlib already has `isBipartite_iff_forall_walk_even_length` (every
  closed walk is even). `bypass` turns a walk into a path by cutting out closed pieces. Each piece is
  an edge walked back and forth (length 2) or a cycle (even by assumption), so parity is kept. The
  bypass of a closed walk is the empty walk, so every closed walk is even.
- **It closes a TODO, with a correction.** The TODO in `Bipartite.lean` asks for
  `∀ n, (cycleGraph (2*n+1)).Free G`. That is false for every nonempty graph: at `n = 0`, `cycleGraph 1`
  is a single vertex. Hence `2 * n + 3`.
- **Placement.** `Coloring/Constructions.lean` imports `Bipartite.lean`, and the closed-walk theorem
  is in the former, so the new results go there.
- **Overlap.** [#33431](https://github.com/leanprover-community/mathlib4/pull/33431) (open since
  2025-12-31) proves the even-cycle statement. It is labelled `awaiting-author` and `merge-conflict`,
  and was last updated on 2026-04-29. #33257 (closed) and #46507 (ours, closed) had the same goal.
- It replaces `MathlibDraft/BipartiteOddCycles.lean`, whose proof no longer builds on master.

## 2. `2-coxeter-strong-exchange.patch` (+210, new file `GroupTheory/Coxeter/Exchange.lean`)

| Declaration | Says |
|---|---|
| `IsRightInversion.mem_rightInvSeq`, `IsLeftInversion.mem_leftInvSeq` | strong exchange: an inversion of `wordProd ω` occurs in the inversion sequence of `ω` |
| `IsRightInversion.exists_eraseIdx`, `IsLeftInversion.exists_eraseIdx` | strong exchange: multiplying by an inversion deletes one letter |
| `exists_eraseIdx_eraseIdx_of_not_isReduced` | deletion property |

- **Stronger than the old draft**, which needed `ω` reduced and a simple reflection. This holds for
  any word and any reflection (Björner–Brenti, Theorem 1.4.3), and the file is 209 lines instead of 371.
- **How the proof works.** `W` acts on `W × Bool`: `s i` conjugates the first entry and flips the
  Boolean when the first entry is `s i`. The Boolean then records the parity of the number of times
  `t` occurs in the inversion sequence of a word, so this parity depends only on the group element. A
  reflection `t` flips its own Boolean. If `t` were missing from the sequence of `ω`, it would occur in
  that of a reduced word for `wordProd ω * t`, which contradicts the lengths.
- **Overlap.** No open Mathlib pull request with "Coxeter" in its title does this. The strong exchange condition is in
  [Tau Ceti #5472](https://github.com/TauCetiProject/TauCeti/pull/5472), a separate library.
- It replaces `mathlib_pr/CoxeterExchangeDeletion.lean`, which no longer built on master.

## Before opening a pull request

From [Mathlib's contribution guide](https://mathlib.org/contribute/index.html), read 2026-12-28:

- The pull request description must be written by a person, and so must every Zulip message. The notes
  above are AI-written facts to check, not text to paste.
- Name the AI tools used and what they did. Comment `LLM-generated` to add that label when a
  substantial part of the code is AI-written. Both patches are.
- The author must understand all of it and be able to defend it without AI help.
- Discuss first, and keep pull requests small, especially as a new contributor.

Our 11 earlier pull requests (#46496 to #46513) were closed on 2026-11-27 for code quality and poor
integration with the rest of Mathlib. So open one at a time, starting with patch 1.
