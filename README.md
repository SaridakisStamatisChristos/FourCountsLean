# FourCountsLean

Lean 4 / Mathlib formalization of parts of

> S.-C. Saridakis, *Four pooling counts suffice to reconstruct a tree after random subtree contraction* (2026).

## What is formalized

**All of Theorem 2.1 — parts (a), (b) and (c) — is machine-checked.**

| Paper | Lean | File |
|---|---|---|
| Lemma 3.1 (tree-metric uniqueness): topology | `FourCounts.split_iff`, `FourCounts.same_splits` | `TreeMetric.lean` |
| Lemma 3.1: edge weights, across two trees | `FourCounts.weight_eq` | `TreeMetric.lean` |
| Quartet witness used for Lemma 3.1 and Section 6 | `FourCounts.exists_witness`, `FourCounts.pair_choice` | `TreeMetric.lean` |
| Lemma 3.2 (Laguerre's bound) | `FourCounts.laguerre` | `Laguerre.lean` |
| Corollary 3.3, per edge | `FourCounts.four_counts_two_point` | `FourCounts.lean` |
| Lemma 4.1 (edge response) | `FourCounts.edge_response` | `EdgeResponse.lean` |
| **Theorem 2.1(a), (b)** for two trees of unknown topology | `FourCounts.four_counts_full` | `TreeMetric.lean` |
| Proposition 5.1 (three counts never suffice for one edge) | `FourCounts.prop51` | `Prop51.lean` |
| Lemmas 6.1, 6.2 (one-side perturbations) | `FourCounts.sideProb_raise` | `Realize.lean` |
| Proposition 6.3 (full-support realizing law) | `FourCounts.realLaw_pos`, `FourCounts.realLaw_sum`, `FourCounts.sideProb_realLaw` | `Realize.lean` |
| **Theorem 2.1(c)**, including equal leaf inclusion probabilities for internal edges | `FourCounts.three_counts_insufficient` | `Realize.lean` |
| **Corollary 2.2** (no set of at most three counts suffices) | `FourCounts.at_most_three_counts_insufficient` | `Corollary.lean` |


**Model.** A tree on leaf set `X` is a family of splits `A : ι → Finset X` (one side of each
edge) that are nontrivial, pairwise distinct as splits, and pairwise compatible; the edges on
the path between two leaves are the splits separating them. This is the standard split
encoding of trees without degree-two vertices (Buneman's splits-equivalence theorem); the
correspondence between graph trees and split systems is not itself formalized. For the
inclusion-probability clause of Theorem 2.1(c), every leaf is assumed to carry a pendant edge.
A draw law is `μ : Finset X → ℝ` with `μ ∅ = 0`; `unionLaw μ k` is the law of
`S_1 ∪ ⋯ ∪ S_k` for independent draws, and `expectedDist` is the paper's `D_k`.

## Checking

CI builds the project with the Mathlib cache, rejects any `sorry`/`admit`, and prints the
axioms each main theorem depends on (`scripts/AxiomCheck.lean`). A green run with only
`propext`, `Classical.choice` and `Quot.sound` means the stated results are machine-checked.

Toolchain and Mathlib are pinned in `lean-toolchain` and `lakefile.toml`.

## License

Copyright 2026 Stamatis-Christos Saridakis.
Licensed under the Apache License, Version 2.0 (the same license as Mathlib); see [`LICENSE`](LICENSE).
