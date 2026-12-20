import FourCountsLean.Rolle

/-!
# Laguerre's bound for real exponential sums (paper, Lemma 3.2)

A sum `∑ c_t e^{t x}` over a finite set of distinct exponents `t`, with every
coefficient nonzero, has fewer real zeros than it has terms.
-/

open Finset

namespace FourCounts

/-- The exponential sum `x ↦ ∑_{t ∈ S} c t * exp ((t - s) * x)`. The shift `s` only
multiplies the sum by a positive factor; it is kept to make the induction direct. -/
noncomputable def expSum (S : Finset ℝ) (c : ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∑ t ∈ S, c t * Real.exp ((t - s) * x)

theorem expSum_shift (S : Finset ℝ) (c : ℝ → ℝ) (s μ x : ℝ) :
    expSum S c s x = Real.exp ((μ - s) * x) * expSum S c μ x := by
  unfold expSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (t - s) * x = (μ - s) * x + (t - μ) * x by ring, Real.exp_add]
  ring

theorem hasDerivAt_expSum (S : Finset ℝ) (c : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (expSum S c s) (∑ t ∈ S, c t * (t - s) * Real.exp ((t - s) * x)) x := by
  have h : HasDerivAt (∑ t ∈ S, fun y => c t * Real.exp ((t - s) * y))
      (∑ t ∈ S, c t * (Real.exp ((t - s) * x) * ((t - s) * 1))) x :=
    HasDerivAt.sum fun t _ =>
      (((hasDerivAt_id' x).const_mul (t - s)).exp).const_mul (c t)
  have hfun : (∑ t ∈ S, fun y => c t * Real.exp ((t - s) * y)) = expSum S c s := by
    funext y
    rw [Finset.sum_apply]
    rfl
  rw [hfun] at h
  convert h using 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Laguerre's bound (Lemma 3.2).** If every coefficient on the nonempty exponent set `S`
is nonzero, the exponential sum vanishes at fewer than `S.card` points. -/
theorem laguerre : ∀ (n : ℕ) (S : Finset ℝ), S.card = n → S.Nonempty →
    ∀ (c : ℝ → ℝ), (∀ t ∈ S, c t ≠ 0) → ∀ (s : ℝ) (Z : Finset ℝ),
    (∀ x ∈ Z, expSum S c s x = 0) → Z.card < S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hne c hc s Z hZ
  obtain ⟨μ, hμ⟩ := hne
  have hZμ : ∀ x ∈ Z, expSum S c μ x = 0 := by
    intro x hx
    have h1 := hZ x hx
    rw [expSum_shift S c s μ x] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
  by_cases hTe : S.erase μ = ∅
  · have hS1 : S = {μ} := by
      ext t
      constructor
      · intro ht
        by_contra hne'
        have hmem : t ∈ S.erase μ := mem_erase.mpr ⟨by simpa using hne', ht⟩
        rw [hTe] at hmem
        simp at hmem
      · intro ht
        rw [mem_singleton.mp ht]
        exact hμ
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [hS1]
    · exfalso
      have h1 := hZμ x hx
      rw [hS1] at h1
      simp [expSum] at h1
      exact hc μ hμ h1
  · have hTne : (S.erase μ).Nonempty := Finset.ne_empty_iff_nonempty.mp hTe
    set c' : ℝ → ℝ := fun t => c t * (t - μ) with hc'
    have hc'ne : ∀ t ∈ S.erase μ, c' t ≠ 0 := by
      intro t ht
      obtain ⟨htμ, htS⟩ := mem_erase.mp ht
      exact mul_ne_zero (hc t htS) (sub_ne_zero.mpr htμ)
    have hderiv : ∀ y, deriv (expSum S c μ) y = expSum (S.erase μ) c' μ y := by
      intro y
      rw [(hasDerivAt_expSum S c μ y).deriv]
      unfold expSum
      rw [Finset.sum_erase S (by simp [hc'])]
    have hdiff : Differentiable ℝ (expSum S c μ) :=
      fun y => (hasDerivAt_expSum S c μ y).differentiableAt
    obtain ⟨Z', hcard, hZ'⟩ := rolle_count (expSum S c μ) hdiff Z hZμ
    have hZ'' : ∀ y ∈ Z', expSum (S.erase μ) c' μ y = 0 := by
      intro y hy
      rw [← hderiv]
      exact hZ' y hy
    have hTcard : (S.erase μ).card = S.card - 1 := Finset.card_erase_of_mem hμ
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨μ, hμ⟩
    have hlt : (S.erase μ).card < n := by omega
    have := ih _ hlt (S.erase μ) rfl hTne c' hc'ne μ Z' hZ''
    omega

end FourCounts
