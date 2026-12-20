# FourCountsLean

Lean 4 / Mathlib formalization of parts of

> S.-C. Saridakis, *Four pooling counts suffice to reconstruct a tree after random subtree contraction* (2026).

## What is formalized

| Paper | Lean | File |
|---|---|---|
| Lemma 3.2 (Laguerre's bound on real zeros of exponential sums) | `FourCounts.laguerre` | `FourCountsLean/Laguerre.lean` |
| Rolle-counting step used in its proof | `FourCounts.rolle_count` | `FourCountsLean/Rolle.lean` |
| Corollary 3.3, per edge | `FourCounts.four_counts_two_point` | `FourCountsLean/FourCounts.lean` |
| Lemma 4.1 (edge response), with `P(U_k ⊆ A) = a^k` | `FourCounts.edge_response`, `FourCounts.sideProb_unionLaw`, `FourCounts.keep_prob` | `FourCountsLean/EdgeResponse.lean` |
| Theorem 2.1(b) on a whole tree, **assuming the weight part of Lemma 3.1** | `FourCounts.four_counts_tree` | `FourCountsLean/Tree.lean` |

**Model.** A draw law is `μ : Finset X → ℝ` with `μ ∅ = 0`; `unionLaw μ k` is the law of
`S_1 ∪ ⋯ ∪ S_k` for independent draws. A tree is given by its edge splits `A : ι → Finset X`;
the edges on the path between leaves `i` and `j` are the splits separating them (a standard
tree fact, built into the model). `expectedDist` is the paper's `D_k`.

**`four_counts_tree`.** If two parameterizations of the same tree, with positive lengths and
Assumption P, give equal `D_k` at four distinct counts `k ≥ 1`, then every edge has the same
length and the same unordered pair of side probabilities. The single hypothesis not proved
here is `hsplit`: on this split system, path sums of edge weights determine the weights
(the weight part of the classical Lemma 3.1).

## Not yet formalized

- Lemma 3.1 itself (tree-metric uniqueness): the topology part, and the weight part used as
  `hsplit` above.
- Proposition 5.1 and Section 6 (sharpness, Theorem 2.1(c)).

## Checking

CI builds the project with the Mathlib cache, rejects any `sorry`/`admit`, and prints the
axioms each main theorem depends on (`scripts/AxiomCheck.lean`). A green run with only
`propext`, `Classical.choice` and `Quot.sound` means the stated results are machine-checked.

Toolchain and Mathlib are pinned in `lean-toolchain` and `lakefile.toml`.
