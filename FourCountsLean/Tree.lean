import FourCountsLean.FourCounts
import FourCountsLean.EdgeResponse

/-!
# Theorem 2.1(b) on a whole tree, from tree-metric uniqueness

Combines Lemma 4.1 (`edge_response`) with the per-edge four-count theorem
(`four_counts_two_point`). The one ingredient taken as a hypothesis is the
weight part of the classical Lemma 3.1 for this split system (`hsplit`): path
sums of edge weights determine the weights. Everything else is proved.
-/

open Finset

namespace FourCounts

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]

/-- **Theorem 2.1(b), assuming Lemma 3.1 for the split system.** Two parameterizations of
the same tree (lengths `ℓ`, `ℓ'` and draw laws `μ`, `μ'` satisfying Assumption P) whose
expected-distance matrices agree at four distinct counts have the same edge lengths and the
same unordered pair of side probabilities on every edge. -/
theorem four_counts_tree (μ μ' : Finset X → ℝ) (hμ0 : μ ∅ = 0) (hμ0' : μ' ∅ = 0)
    (A : ι → Finset X) (ℓ ℓ' : ι → ℝ) (hℓ : ∀ e, 0 < ℓ e) (hℓ' : ∀ e, 0 < ℓ' e)
    (hP : ∀ e, 0 < sideProb μ (A e) ∧ 0 < sideProb μ (A e)ᶜ)
    (hP' : ∀ e, 0 < sideProb μ' (A e) ∧ 0 < sideProb μ' (A e)ᶜ)
    (hsplit : ∀ w w' : ι → ℝ,
      (∀ i j : X, ∑ e ∈ univ.filter (fun e => Separates A e i j), w e =
        ∑ e ∈ univ.filter (fun e => Separates A e i j), w' e) → w = w')
    (k : Fin 4 → ℕ) (hk : Function.Injective k) (hk1 : ∀ m, 1 ≤ k m)
    (hD : ∀ m i j, expectedDist μ A ℓ (k m) i j = expectedDist μ' A ℓ' (k m) i j) :
    ∀ e, ℓ e = ℓ' e ∧
      ({sideProb μ (A e), sideProb μ (A e)ᶜ} : Multiset ℝ) =
        {sideProb μ' (A e), sideProb μ' (A e)ᶜ} := by
  have hw : ∀ m e, ℓ e * (sideProb μ (A e) ^ k m + sideProb μ (A e)ᶜ ^ k m) =
      ℓ' e * (sideProb μ' (A e) ^ k m + sideProb μ' (A e)ᶜ ^ k m) := by
    intro m
    have hfun := hsplit
      (fun e => ℓ e * (sideProb μ (A e) ^ k m + sideProb μ (A e)ᶜ ^ k m))
      (fun e => ℓ' e * (sideProb μ' (A e) ^ k m + sideProb μ' (A e)ᶜ ^ k m))
      (fun i j => by
        have h1 := edge_response μ hμ0 A ℓ (k m) (hk1 m) i j
        have h2 := edge_response μ' hμ0' A ℓ' (k m) (hk1 m) i j
        exact h1.symm.trans ((hD m i j).trans h2))
    exact fun e => congrFun hfun e
  intro e
  refine four_counts_two_point (ℓ e) (ℓ' e) (sideProb μ (A e)) (sideProb μ (A e)ᶜ)
    (sideProb μ' (A e)) (sideProb μ' (A e)ᶜ) (hℓ e) (hℓ' e) (hP e).1 (hP e).2
    (hP' e).1 (hP' e).2 (fun m => (k m : ℝ)) (fun m m' h => hk (Nat.cast_injective h)) ?_
  intro m
  simp only [Real.rpow_natCast]
  exact hw m e

end FourCounts
