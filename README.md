# FourCountsLean

Lean 4 / Mathlib formalization of parts of

> S.-C. Saridakis, *Four pooling counts suffice to reconstruct a tree after random subtree contraction* (2026).

## What is formalized

**Theorem 2.1(a) and (b) are fully machine-checked** (`FourCounts.four_counts_full`).

| Paper | Lean | File |
|---|---|---|
| Lemma 3.1 (tree-metric uniqueness): topology | `FourCounts.split_iff`, `FourCounts.same_splits` | `FourCountsLean/TreeMetric.lean` |
| Lemma 3.1: edge weights, across two trees | `FourCounts.weight_eq` | `FourCountsLean/TreeMetric.lean` |
| Quartet witness used in the proof of Lemma 3.1 | `FourCounts.exists_witness` | `FourCountsLean/TreeMetric.lean` |
| Lemma 3.2 (Laguerre's bound on real zeros of exponential sums) | `FourCounts.laguerre` | `FourCountsLean/Laguerre.lean` |
| Corollary 3.3, per edge | `FourCounts.four_counts_two_point` | `FourCountsLean/FourCounts.lean` |
| Lemma 4.1 (edge response), with `P(U_k ⊆ A) = a^k` | `FourCounts.edge_response` | `FourCountsLean/EdgeResponse.lean` |
| **Theorem 2.1(a), (b)** for two trees of unknown topology | `FourCounts.four_counts_full` | `FourCountsLean/TreeMetric.lean` |

**Model.** A tree on leaf set `X` is a family of splits `A : ι → Finset X` (one side of each
edge) that are nontrivial, pairwise distinct as splits, and pairwise compatible; the edges on
the path between two leaves are the splits separating them. This is the standard split
encoding of trees without degree-two vertices (Buneman's splits-equivalence theorem); the
correspondence between graph trees and split systems is not itself formalized. A draw law is
`μ : Finset X → ℝ` with `μ ∅ = 0`; `unionLaw μ k` is the law of `S_1 ∪ ⋯ ∪ S_k` for
independent draws, and `expectedDist` is the paper's `D_k`.

**`four_counts_full`.** Two trees with positive lengths and draw laws satisfying
Assumption P, whose `D_k` agree at four distinct counts `k ≥ 1`, have the same splits, and
matching edges have equal lengths and equal unordered pairs of side probabilities.

## Not yet formalized

- Proposition 5.1 and Section 6 (sharpness, Theorem 2.1(c)).

## Checking

CI builds the project with the Mathlib cache, rejects any `sorry`/`admit`, and prints the
axioms each main theorem depends on (`scripts/AxiomCheck.lean`). A green run with only
`propext`, `Classical.choice` and `Quot.sound` means the stated results are machine-checked.

Toolchain and Mathlib are pinned in `lean-toolchain` and `lakefile.toml`.
