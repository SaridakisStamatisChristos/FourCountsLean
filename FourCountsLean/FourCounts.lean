import FourCountsLean.Laguerre

/-!
# Four counts determine a two-point edge response (paper, Theorem 2.1(b))

An edge response at count `x` is `ℓ * (a ^ x + b ^ x)` with `ℓ > 0` and positive bases.
If two responses agree at four distinct real counts, then they have the same length and
the same unordered pair of bases. Together with tree-metric uniqueness (Lemma 3.1, not
formalized here) this is exactly the per-edge step of Theorem 2.1(b).
-/

open Finset

namespace FourCounts

theorem sum_count_mul (M : Multiset ℝ) (S : Finset ℝ) (hS : M.toFinset ⊆ S) (g : ℝ → ℝ) :
    ∑ t ∈ S, (M.count t : ℝ) * g t = (M.map g).sum := by
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine (Finset.sum_subset hS fun t _ ht => ?_).symm
  rw [Multiset.count_eq_zero.mpr fun hm => ht (Multiset.mem_toFinset.mpr hm)]
  simp

/-- **Theorem 2.1(b), per edge.** Two edge responses with positive lengths and positive
bases that agree at four distinct counts have equal lengths and equal unordered base pairs. -/
theorem four_counts_two_point (ℓ ℓ' a b a' b' : ℝ) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (k : Fin 4 → ℝ) (hk : Function.Injective k)
    (h : ∀ i, ℓ * (a ^ k i + b ^ k i) = ℓ' * (a' ^ k i + b' ^ k i)) :
    ℓ = ℓ' ∧ ({a, b} : Multiset ℝ) = {a', b'} := by
  set M : Multiset ℝ := {Real.log a, Real.log b} with hM
  set M' : Multiset ℝ := {Real.log a', Real.log b'} with hM'
  set S : Finset ℝ := (M + M').toFinset with hS
  set c : ℝ → ℝ := fun t => ℓ * (M.count t : ℝ) - ℓ' * (M'.count t : ℝ) with hc
  have hMS : M.toFinset ⊆ S := by
    intro t ht
    rw [hS, Multiset.mem_toFinset, Multiset.mem_add]
    exact Or.inl (Multiset.mem_toFinset.mp ht)
  have hM'S : M'.toFinset ⊆ S := by
    intro t ht
    rw [hS, Multiset.mem_toFinset, Multiset.mem_add]
    exact Or.inr (Multiset.mem_toFinset.mp ht)
  -- the response difference is an exponential sum with integer-weighted coefficients
  have hid : ∀ x : ℝ, expSum S c 0 x =
      ℓ * (Real.exp (Real.log a * x) + Real.exp (Real.log b * x)) -
      ℓ' * (Real.exp (Real.log a' * x) + Real.exp (Real.log b' * x)) := by
    intro x
    have e1 := sum_count_mul M S hMS (fun t => Real.exp (t * x))
    have e2 := sum_count_mul M' S hM'S (fun t => Real.exp (t * x))
    have m1 : (M.map fun t => Real.exp (t * x)).sum =
        Real.exp (Real.log a * x) + Real.exp (Real.log b * x) := by simp [hM]
    have m2 : (M'.map fun t => Real.exp (t * x)).sum =
        Real.exp (Real.log a' * x) + Real.exp (Real.log b' * x) := by simp [hM']
    unfold expSum
    have hterm : ∀ t ∈ S, c t * Real.exp ((t - 0) * x) =
        ℓ * ((M.count t : ℝ) * Real.exp (t * x)) -
        ℓ' * ((M'.count t : ℝ) * Real.exp (t * x)) := by
      intro t _
      simp only [hc, sub_zero]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, e1, e2, m1, m2]
  have hzero : ∀ x ∈ Finset.univ.image k, expSum S c 0 x = 0 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [hid, ← Real.rpow_def_of_pos ha, ← Real.rpow_def_of_pos hb,
      ← Real.rpow_def_of_pos ha', ← Real.rpow_def_of_pos hb', h i, sub_self]
  have hZcard : (Finset.univ.image k).card = 4 := by
    rw [Finset.card_image_of_injective _ hk]
    simp
  have hScard : S.card ≤ 4 := by
    calc S.card ≤ (M + M').card := Multiset.toFinset_card_le _
      _ = 4 := by simp [hM, hM']
  -- every coefficient vanishes, otherwise Laguerre allows at most three zeros
  have hc0 : ∀ t ∈ S, c t = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨t0, ht0, hct0⟩ := hne
    set S0 := S.filter (fun t => c t ≠ 0) with hS0
    have hS0ne : S0.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0, hct0⟩⟩
    have hS0c : ∀ t ∈ S0, c t ≠ 0 := fun t ht => (Finset.mem_filter.mp ht).2
    have heq : ∀ x, expSum S0 c 0 x = expSum S c 0 x := by
      intro x
      unfold expSum
      rw [hS0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h0
      · rfl
      · push_neg at h0
        rw [h0, zero_mul]
    have hlt := laguerre S0.card S0 rfl hS0ne c hS0c 0 (Finset.univ.image k)
      (fun x hx => by rw [heq]; exact hzero x hx)
    have hsub : S0.card ≤ S.card := Finset.card_filter_le _ _
    omega
  -- equal lengths: evaluate the identity at `x = 0`
  have h0 := hid 0
  have hsum0 : expSum S c 0 0 = 0 := by
    unfold expSum
    exact Finset.sum_eq_zero fun t ht => by rw [hc0 t ht, zero_mul]
  rw [hsum0] at h0
  simp only [mul_zero, Real.exp_zero] at h0
  have hll : ℓ = ℓ' := by linarith
  -- equal counts, hence equal multisets of logarithms
  have hcount : ∀ t, M.count t = M'.count t := by
    intro t
    by_cases ht : t ∈ S
    · have hct := hc0 t ht
      simp only [hc] at hct
      rw [← hll] at hct
      have h2 : (M.count t : ℝ) = M'.count t :=
        mul_left_cancel₀ hℓ.ne' (sub_eq_zero.mp hct)
      exact_mod_cast h2
    · have h1 : t ∉ M := fun hm => ht (hMS (Multiset.mem_toFinset.mpr hm))
      have h2 : t ∉ M' := fun hm => ht (hM'S (Multiset.mem_toFinset.mpr hm))
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  have hMM : M = M' := by
    ext t
    exact hcount t
  refine ⟨hll, ?_⟩
  have hmap := congrArg (Multiset.map Real.exp) hMM
  simpa [hM, hM', Real.exp_log ha, Real.exp_log hb, Real.exp_log ha', Real.exp_log hb']
    using hmap

end FourCounts
