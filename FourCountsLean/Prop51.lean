import FourCountsLean.TreeMetric

/-!
# Three counts never suffice for one edge (paper, Proposition 5.1)
-/

open Real Set

namespace FourCounts

/-- `k ↦ log (1 + exp (c k))` is strictly convex for `c ≠ 0`. -/
theorem strictConvexOn_softplus (c : ℝ) (hc : c ≠ 0) :
    StrictConvexOn ℝ univ (fun k : ℝ => Real.log (1 + Real.exp (c * k))) := by
  have hpos : ∀ k : ℝ, 0 < 1 + Real.exp (c * k) := fun k => by positivity
  have hd1 : ∀ k : ℝ, HasDerivAt (fun k : ℝ => Real.log (1 + Real.exp (c * k)))
      (c * Real.exp (c * k) / (1 + Real.exp (c * k))) k := by
    intro k
    have h1 : HasDerivAt (fun k : ℝ => 1 + Real.exp (c * k)) (Real.exp (c * k) * (c * 1)) k :=
      (((hasDerivAt_id' k).const_mul c).exp).const_add 1
    convert h1.log (hpos k).ne' using 1
    ring
  have hderiv : deriv (fun k : ℝ => Real.log (1 + Real.exp (c * k))) =
      fun k => c * Real.exp (c * k) / (1 + Real.exp (c * k)) :=
    funext fun k => (hd1 k).deriv
  have hd2 : ∀ k : ℝ, HasDerivAt (fun k : ℝ => c * Real.exp (c * k) / (1 + Real.exp (c * k)))
      (c ^ 2 * Real.exp (c * k) / (1 + Real.exp (c * k)) ^ 2) k := by
    intro k
    have hu : HasDerivAt (fun k : ℝ => c * Real.exp (c * k))
        (c * (Real.exp (c * k) * (c * 1))) k :=
      (((hasDerivAt_id' k).const_mul c).exp).const_mul c
    have hv : HasDerivAt (fun k : ℝ => 1 + Real.exp (c * k)) (Real.exp (c * k) * (c * 1)) k :=
      (((hasDerivAt_id' k).const_mul c).exp).const_add 1
    convert hu.div hv (hpos k).ne' using 1
    first
    | (congr 1; ring)
    | (field_simp; ring)
    | field_simp
  apply strictConvexOn_of_deriv2_pos convex_univ
  · exact fun k _ => (hd1 k).continuousAt.continuousWithinAt
  · intro k _
    show 0 < deriv (deriv (fun k : ℝ => Real.log (1 + Real.exp (c * k)))) k
    rw [hderiv, (hd2 k).deriv]
    have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
    exact div_pos (mul_pos hc2 (Real.exp_pos _)) (pow_pos (hpos k) 2)

/-- `φ_t(k) = log (1 + t ^ k)`. -/
noncomputable def phiT (t k : ℝ) : ℝ := Real.log (1 + t ^ k)

/-- Second divided difference of `φ_t` at `p, q, r`, up to the factor `r - p`. -/
noncomputable def Hdd (p q r t : ℝ) : ℝ :=
  (phiT t r - phiT t q) / (r - q) - (phiT t q - phiT t p) / (q - p)

theorem Hdd_pos (p q r : ℝ) (hpq : p < q) (hqr : q < r) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < Hdd p q r t := by
  have hc : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht0 ht1.ne
  have h := (strictConvexOn_softplus (Real.log t) hc).slope_strict_mono_adjacent
    (mem_univ p) (mem_univ r) hpq hqr
  try dsimp only at h
  simp only [Hdd, phiT, Real.rpow_def_of_pos ht0]
  linarith

theorem phiT_continuousOn (k : ℝ) (hk : 0 < k) : ContinuousOn (fun t => phiT t k) (Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => 1 + t ^ k) (Icc 0 1) := fun t _ =>
    (continuousAt_const.add (Real.continuousAt_rpow_const t k (Or.inr hk.le))).continuousWithinAt
  show ContinuousOn (fun t => Real.log (1 + t ^ k)) (Icc 0 1)
  refine ContinuousOn.log h1 fun t ht => ?_
  have : 0 ≤ t ^ k := Real.rpow_nonneg ht.1 k
  exact (by linarith : (0 : ℝ) < 1 + t ^ k).ne'

theorem Hdd_continuousOn (p q r : ℝ) (hp : 0 < p) (hpq : p < q) (hqr : q < r) :
    ContinuousOn (Hdd p q r) (Icc 0 1) := by
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  show ContinuousOn (fun t => (phiT t r - phiT t q) / (r - q) - (phiT t q - phiT t p) / (q - p))
    (Icc 0 1)
  exact (((phiT_continuousOn r hr).sub (phiT_continuousOn q hq)).div_const _).sub
    (((phiT_continuousOn q hq).sub (phiT_continuousOn p hp)).div_const _)

theorem exists_two_levels (p q r : ℝ) (hp : 0 < p) (hpq : p < q) (hqr : q < r) :
    ∃ t u : ℝ, 0 < t ∧ t < 1 ∧ 0 < u ∧ u < 1 ∧ t ≠ u ∧ Hdd p q r t = Hdd p q r u := by
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have hc := Hdd_continuousOn p q r hp hpq hqr
  have h0 : Hdd p q r 0 = 0 := by
    simp [Hdd, phiT, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne', Real.zero_rpow hr.ne']
  have h1 : Hdd p q r 1 = 0 := by simp [Hdd, phiT, Real.one_rpow]
  have hhalf : 0 < Hdd p q r (1 / 2) := Hdd_pos p q r hpq hqr (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨t, ⟨ht0, ht1⟩, htv⟩ : Hdd p q r (1 / 2) / 2 ∈ Hdd p q r '' Icc 0 (1 / 2) :=
    intermediate_value_Icc (by norm_num) (hc.mono (Icc_subset_Icc le_rfl (by norm_num)))
      ⟨by linarith, by linarith⟩
  obtain ⟨u, ⟨hu0, hu1⟩, huv⟩ : Hdd p q r (1 / 2) / 2 ∈ Hdd p q r '' Icc (1 / 2) 1 :=
    intermediate_value_Icc' (by norm_num) (hc.mono (Icc_subset_Icc (by norm_num) le_rfl))
      ⟨by linarith, by linarith⟩
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h, h0] at htv; linarith
    · exact h
  have hult : u < 1 := by
    rcases eq_or_lt_of_le hu1 with h | h
    · rw [h, h1] at huv; linarith
    · exact h
  refine ⟨t, u, htpos, by linarith, by linarith, hult, ?_, htv.trans huv.symm⟩
  intro htu
  have ht : t = 1 / 2 := le_antisymm ht1 (htu ▸ hu0)
  rw [ht] at htv
  linarith

/-- **Proposition 5.1.** For `0 < p < q < r` and `η > 0` there are two edge responses, with
different lengths and all bases in `(0, η)`, that agree at the counts `p, q, r`. -/
theorem prop51 (p q r : ℝ) (hp : 0 < p) (hpq : p < q) (hqr : q < r) (η : ℝ) (hη : 0 < η) :
    ∃ ℓ a b ℓ' a' b' : ℝ, 0 < ℓ ∧ 0 < ℓ' ∧ ℓ ≠ ℓ' ∧
      0 < a ∧ a < η ∧ 0 < b ∧ b < η ∧ 0 < a' ∧ a' < η ∧ 0 < b' ∧ b' < η ∧
      ∀ k : ℝ, (k = p ∨ k = q ∨ k = r) → ℓ * (a ^ k + b ^ k) = ℓ' * (a' ^ k + b' ^ k) := by
  obtain ⟨t, u, ht0, ht1, hu0, hu1, htu, hH⟩ := exists_two_levels p q r hp hpq hqr
  set ψ : ℝ → ℝ := fun k => phiT t k - phiT u k with hψ
  set β : ℝ := (ψ q - ψ p) / (q - p) with hβ
  set α : ℝ := ψ p - β * p with hα
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hrq : r - q ≠ 0 := (sub_pos.mpr hqr).ne'
  have hq' : ψ q = α + β * q := by
    rw [hα, hβ]
    field_simp
    ring
  have hr' : ψ r = α + β * r := by
    have hslope : (ψ r - ψ q) / (r - q) = β := by
      rw [hβ]
      have hH' := hH
      simp only [Hdd] at hH'
      simp only [hψ]
      have e1 : (phiT t r - phiT u r - (phiT t q - phiT u q)) / (r - q) =
          (phiT t r - phiT t q) / (r - q) - (phiT u r - phiT u q) / (r - q) := by ring
      have e2 : (phiT t q - phiT u q - (phiT t p - phiT u p)) / (q - p) =
          (phiT t q - phiT t p) / (q - p) - (phiT u q - phiT u p) / (q - p) := by ring
      rw [e1, e2]
      linarith
    have hmul := (div_eq_iff hrq).mp hslope
    linear_combination hmul + hq'
  have hlin : ∀ k : ℝ, (k = p ∨ k = q ∨ k = r) → ψ k = α + β * k := by
    intro k hk
    rcases hk with h | h | h <;> rw [h]
    · rw [hα]; ring
    · exact hq'
    · exact hr'
  -- scale of the bases
  have hden : 0 < 2 * (1 + Real.exp β) := by positivity
  set c : ℝ := η / (2 * (1 + Real.exp β)) with hcdef
  have hc0 : 0 < c := div_pos hη hden
  have hc2 : c * (2 * (1 + Real.exp β)) = η := div_mul_cancel₀ η hden.ne'
  have heb := Real.exp_pos β
  have hceb : 0 < c * Real.exp β := mul_pos hc0 heb
  have hη' : η = 2 * c + 2 * (c * Real.exp β) := by rw [← hc2]; ring
  have hct : c * t < c := mul_lt_of_lt_one_right hc0 ht1
  have hcebu : c * Real.exp β * u < c * Real.exp β := mul_lt_of_lt_one_right hceb hu1
  have hφpos : ∀ s : ℝ, 0 < s → ∀ k : ℝ, 1 + s ^ k = Real.exp (phiT s k) := by
    intro s hs k
    have : 0 < 1 + s ^ k := by positivity
    exact (Real.exp_log this).symm
  have heq : ∀ k : ℝ, (k = p ∨ k = q ∨ k = r) →
      1 * (c ^ k + (c * t) ^ k) =
        Real.exp α * ((c * Real.exp β) ^ k + (c * Real.exp β * u) ^ k) := by
    intro k hk
    have hψk := hlin k hk
    simp only [hψ] at hψk
    have e1 : (c * t) ^ k = c ^ k * t ^ k := Real.mul_rpow hc0.le ht0.le
    have e2 : (c * Real.exp β) ^ k = c ^ k * Real.exp (β * k) := by
      rw [Real.mul_rpow hc0.le heb.le, ← Real.exp_mul]
    have e3 : (c * Real.exp β * u) ^ k = c ^ k * Real.exp (β * k) * u ^ k := by
      rw [Real.mul_rpow hceb.le hu0.le, e2]
    rw [e1, e2, e3]
    have ft := hφpos t ht0 k
    have fu := hφpos u hu0 k
    have s1 : c ^ k + c ^ k * t ^ k = c ^ k * Real.exp (phiT t k) := by rw [← ft]; ring
    have s2 : c ^ k * Real.exp (β * k) + c ^ k * Real.exp (β * k) * u ^ k =
        c ^ k * Real.exp (β * k) * Real.exp (phiT u k) := by rw [← fu]; ring
    rw [s1, s2, show phiT t k = α + β * k + phiT u k by linarith, Real.exp_add, Real.exp_add]
    ring
  refine ⟨1, c, c * t, Real.exp α, c * Real.exp β, c * Real.exp β * u, one_pos,
    Real.exp_pos α, ?_, hc0, by linarith, mul_pos hc0 ht0, by linarith, hceb, by linarith,
    mul_pos hceb hu0, by linarith, heq⟩
  -- the lengths differ: otherwise the responses agree at four counts `0, p, q, r`
  intro h1
  have hall : ∀ x : ℝ, (x = 0 ∨ x = p ∨ x = q ∨ x = r) →
      1 * (c ^ x + (c * t) ^ x) =
        Real.exp α * ((c * Real.exp β) ^ x + (c * Real.exp β * u) ^ x) := by
    intro x hx
    rcases hx with hx | hx
    · rw [hx, ← h1]; simp
    · exact heq x hx
  have hk : Function.Injective (![0, p, q, r] : Fin 4 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  obtain ⟨-, hms⟩ := four_counts_two_point 1 (Real.exp α) c (c * t) (c * Real.exp β)
    (c * Real.exp β * u) one_pos (Real.exp_pos α) hc0 (mul_pos hc0 ht0) hceb
    (mul_pos hceb hu0) ![0, p, q, r] hk (fun i => hall _ (by fin_cases i <;> simp))
  have hs := congrArg Multiset.sum hms
  have hpr := congrArg Multiset.prod hms
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hs hpr
  set x := Real.exp β with hx
  have hA : 1 + t = x * (1 + u) :=
    mul_left_cancel₀ hc0.ne' (by linear_combination hs)
  have hB : t = x ^ 2 * u :=
    mul_left_cancel₀ (pow_ne_zero 2 hc0.ne') (by linear_combination hpr)
  have hC : t * (1 + u) ^ 2 = u * (1 + t) ^ 2 := by
    rw [hA, hB]; ring
  have hD : (t - u) * (1 - t * u) = 0 := by linear_combination hC
  rcases mul_eq_zero.mp hD with h | h
  · exact htu (by linarith)
  · nlinarith [mul_pos ht0 hu0]

end FourCounts
