import Mathlib

/-!
# Edge responses (paper, Lemma 4.1)

`μ : Finset X → ℝ` is the law of one draw on subsets of the leaf set `X`
(with `μ ∅ = 0`, so draws are nonempty). `unionLaw μ k` is the law of
`U_k = S_1 ∪ ⋯ ∪ S_k` for independent draws with law `μ`.

A tree is modelled by its edges `ι` and their splits: `A e` is one side of
edge `e` and `(A e)ᶜ` the other. The edges on the path between leaves `i`
and `j` are exactly the edges whose split separates `i` and `j` (a standard
fact about trees, built into the model). After pooling `U`, an edge keeps
its length exactly when `U` lies on one side of it.
-/

open Finset

namespace FourCounts

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Law of `U_k = S_1 ∪ ⋯ ∪ S_k` for i.i.d. draws with law `μ`. -/
noncomputable def unionLaw (μ : Finset X → ℝ) : ℕ → Finset X → ℝ
  | 0 => fun U => if U = ∅ then 1 else 0
  | k + 1 => fun U =>
      ∑ V : Finset X, ∑ S : Finset X, if V ∪ S = U then unionLaw μ k V * μ S else 0

/-- `sideProb μ A = μ(S ⊆ A)`, the mass of draws lying wholly inside `A`. -/
noncomputable def sideProb (μ : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ S : Finset X, if S ⊆ A then μ S else 0

/-- `P(U_k ⊆ A) = μ(S ⊆ A)^k`, by independence of the draws. -/
theorem sideProb_unionLaw (μ : Finset X → ℝ) (A : Finset X) (k : ℕ) :
    sideProb (unionLaw μ k) A = sideProb μ A ^ k := by
  induction k with
  | zero =>
    unfold sideProb
    rw [pow_zero]
    have h : ∀ S : Finset X, (if S ⊆ A then unionLaw μ 0 S else 0) =
        if S = ∅ then 1 else 0 := by
      intro S
      by_cases hS : S = ∅
      · subst hS
        simp [unionLaw]
      · simp [unionLaw, hS]
    rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_ite_eq']
    simp
  | succ k ih =>
    rw [pow_succ, ← ih]
    unfold sideProb
    rw [Finset.sum_mul_sum]
    have h1 : ∀ U : Finset X, (if U ⊆ A then unionLaw μ (k + 1) U else 0) =
        ∑ V : Finset X, ∑ S : Finset X,
          if V ∪ S = U then (if V ∪ S ⊆ A then unionLaw μ k V * μ S else 0) else 0 := by
      intro U
      simp only [unionLaw]
      split_ifs with hU
      · refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun S _ => ?_
        by_cases h2 : V ∪ S = U
        · subst h2
          simp [hU]
        · simp [h2]
      · symm
        refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun S _ => ?_
        by_cases h2 : V ∪ S = U
        · subst h2
          simp [hU]
        · simp [h2]
    rw [Finset.sum_congr rfl fun U _ => h1 U, Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hV : V ⊆ A <;> by_cases hS : S ⊆ A <;> simp [Finset.union_subset_iff, hV, hS]

/-- After at least one draw the pooled set is nonempty. -/
theorem unionLaw_empty (μ : Finset X → ℝ) (hμ0 : μ ∅ = 0) (k : ℕ) :
    unionLaw μ (k + 1) ∅ = 0 := by
  simp only [unionLaw]
  refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun S _ => ?_
  split_ifs with h
  · rw [(Finset.union_eq_empty.mp h).2, hμ0, mul_zero]
  · rfl

/-- **Keep probability.** An edge with sides `A`, `Aᶜ` keeps its length after `k ≥ 1`
draws with probability `μ(S ⊆ A)^k + μ(S ⊆ Aᶜ)^k`. -/
theorem keep_prob (μ : Finset X → ℝ) (hμ0 : μ ∅ = 0) (A : Finset X) (k : ℕ)
    (hk : 1 ≤ k) :
    (∑ U : Finset X, if U ⊆ A ∨ U ⊆ Aᶜ then unionLaw μ k U else 0) =
      sideProb μ A ^ k + sideProb μ Aᶜ ^ k := by
  have hterm : ∀ U : Finset X, (if U ⊆ A ∨ U ⊆ Aᶜ then unionLaw μ k U else 0) =
      (if U ⊆ A then unionLaw μ k U else 0) + (if U ⊆ Aᶜ then unionLaw μ k U else 0) -
        (if U = ∅ then unionLaw μ k U else 0) := by
    intro U
    by_cases h1 : U ⊆ A <;> by_cases h2 : U ⊆ Aᶜ
    · have hU : U = ∅ := by
        simpa [Finset.inter_compl] using Finset.subset_inter h1 h2
      subst hU
      simp
    · have hU : U ≠ ∅ := by
        intro h
        apply h2
        rw [h]
        exact Finset.empty_subset _
      simp [h1, h2, hU]
    · have hU : U ≠ ∅ := by
        intro h
        apply h1
        rw [h]
        exact Finset.empty_subset _
      simp [h1, h2, hU]
    · have hU : U ≠ ∅ := by
        intro h
        apply h1
        rw [h]
        exact Finset.empty_subset _
      simp [h1, h2, hU]
  rw [Finset.sum_congr rfl fun U _ => hterm U, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [unionLaw_empty μ hμ0 j, sub_zero]
  exact congrArg₂ (· + ·) (sideProb_unionLaw μ A (j + 1)) (sideProb_unionLaw μ Aᶜ (j + 1))

variable {ι : Type*} [Fintype ι]

/-- Edge `e` separates leaves `i` and `j`, i.e. lies on the path between them. -/
abbrev Separates (A : ι → Finset X) (e : ι) (i j : X) : Prop :=
  (i ∈ A e ∧ j ∉ A e) ∨ (j ∈ A e ∧ i ∉ A e)

/-- Distance between `i` and `j` after contracting the subtree spanning `U`. -/
noncomputable def contractedDist (A : ι → Finset X) (ℓ : ι → ℝ) (U : Finset X) (i j : X) : ℝ :=
  ∑ e ∈ univ.filter (fun e => Separates A e i j),
    if U ⊆ A e ∨ U ⊆ (A e)ᶜ then ℓ e else 0

/-- `D_k(i, j)`: expected contracted distance after pooling `k` draws. -/
noncomputable def expectedDist (μ : Finset X → ℝ) (A : ι → Finset X) (ℓ : ι → ℝ) (k : ℕ)
    (i j : X) : ℝ :=
  ∑ U : Finset X, unionLaw μ k U * contractedDist A ℓ U i j

/-- **Lemma 4.1 (edge response).** For `k ≥ 1`,
`D_k(i, j) = ∑_{e on the path} ℓ_e (a_e^k + b_e^k)`. -/
theorem edge_response (μ : Finset X → ℝ) (hμ0 : μ ∅ = 0) (A : ι → Finset X) (ℓ : ι → ℝ)
    (k : ℕ) (hk : 1 ≤ k) (i j : X) :
    expectedDist μ A ℓ k i j =
      ∑ e ∈ univ.filter (fun e => Separates A e i j),
        ℓ e * (sideProb μ (A e) ^ k + sideProb μ (A e)ᶜ ^ k) := by
  unfold expectedDist contractedDist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← keep_prob μ hμ0 (A e) k hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs <;> ring

end FourCounts
