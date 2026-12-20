# FourCountsLean

Lean 4 / Mathlib formalization of parts of

> S.-C. Saridakis, *Four pooling counts suffice to reconstruct a tree after random subtree contraction* (2026).

## What is formalized

| Paper | Lean | File |
|---|---|---|
| Lemma 3.2 (Laguerre's bound on real zeros of exponential sums) | `FourCounts.laguerre` | `FourCountsLean/Laguerre.lean` |
| Rolle-counting step used in its proof | `FourCounts.rolle_count` | `FourCountsLean/Rolle.lean` |
| Corollary 3.3 and the per-edge step of Theorem 2.1(b) | `FourCounts.four_counts_two_point` | `FourCountsLean/FourCounts.lean` |

`four_counts_two_point`: if `ℓ (a^x + b^x) = ℓ' (a'^x + b'^x)` at four distinct real `x`,
with all lengths and bases positive, then `ℓ = ℓ'` and `{a, b} = {a', b'}` as multisets.

## Not yet formalized

- Lemma 3.1 (tree-metric uniqueness) and Lemma 4.1 (edge response), which turn the per-edge
  statement into Theorem 2.1(b) for whole trees.
- Proposition 5.1 and Section 6 (sharpness, Theorem 2.1(c)).

## Checking

CI builds the project with the Mathlib cache, rejects any `sorry`/`admit`, and prints the
axioms each main theorem depends on (`scripts/AxiomCheck.lean`). A green run with only
`propext`, `Classical.choice` and `Quot.sound` means the stated results are machine-checked.

Toolchain and Mathlib are pinned in `lean-toolchain` and `lakefile.toml`.
