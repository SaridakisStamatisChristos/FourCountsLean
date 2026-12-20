import FourCountsLean.Prop51

/-!
# Realizing the ambiguity on every tree (paper, Section 6) and Theorem 2.1(c)

`raise Y z₁ z₂ = δ_Y - δ_{Y ∪ {z₁}} - δ_{Y ∪ {z₂}} + δ_{Y ∪ {z₁, z₂}}` (Lemmas 6.1 and 6.2,
in one formula: `z₁ = z₂` is allowed and gives `δ_Y - δ_{Y ∪ {z₁}}`). It moves the side
probability of `Y` by one and leaves every other side of the tree unchanged.
-/

open Finset

namespace FourCounts

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Point mass at the subset `W`. -/
noncomputable def pt (W : Finset X) : Finset X → ℝ := fun S => if S = W then 1 else 0

theorem sum_pt (s : Finset (Finset X)) (W : Finset X) :
    ∑ S ∈ s, pt W S = if W ∈ s then 1 else 0 := by
  simp only [pt]
  exact Finset.sum_ite_eq' s W (fun _ => (1 : ℝ))

theorem sideProb_eq (μ : Finset X → ℝ) (W : Finset X) :
    sideProb μ W = ∑ S ∈ univ.filter (fun S => S ⊆ W), μ S := by
  rw [Finset.sum_filter]
  rfl

/-- The signed perturbation of Lemmas 6.1 and 6.2. -/
noncomputable def raise (Y : Finset X) (z₁ z₂ : X) : Finset X → ℝ := fun S =>
  pt Y S - pt (insert z₁ Y) S - pt (insert z₂ Y) S + pt (insert z₁ (insert z₂ Y)) S

theorem sum_raise (s : Finset (Finset X)) (Y : Finset X) (z₁ z₂ : X) :
    ∑ S ∈ s, raise Y z₁ z₂ S =
      (if Y ∈ s then 1 else 0) - (if insert z₁ Y ∈ s then 1 else 0) -
        (if insert z₂ Y ∈ s then 1 else 0) + (if insert z₁ (insert z₂ Y) ∈ s then 1 else 0) := by
  simp only [raise]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_pt, sum_pt, sum_pt, sum_pt]

theorem raise_total (Y : Finset X) (z₁ z₂ : X) : ∑ S, raise Y z₁ z₂ S = 0 := by
  rw [sum_raise]
  simp

theorem raise_empty (Y : Finset X) (hY : Y.Nonempty) (z₁ z₂ : X) : raise Y z₁ z₂ ∅ = 0 := by
  simp only [raise, pt]
  rw [if_neg (Ne.symm hY.ne_empty), if_neg (Finset.insert_ne_empty _ _).symm,
    if_neg (Finset.insert_ne_empty _ _).symm, if_neg (Finset.insert_ne_empty _ _).symm]
  ring

theorem raise_ge (Y : Finset X) (z₁ z₂ : X) (S : Finset X) : -2 ≤ raise Y z₁ z₂ S := by
  simp only [raise, pt]
  split_ifs <;> norm_num

theorem raise_nonneg (Y : Finset X) (z₁ z₂ : X) (S : Finset X) (h₁ : S ≠ insert z₁ Y)
    (h₂ : S ≠ insert z₂ Y) : 0 ≤ raise Y z₁ z₂ S := by
  simp only [raise, pt]
  rw [if_neg h₁, if_neg h₂]
  split_ifs <;> norm_num

variable {ι : Type*} [Fintype ι]

theorem IsSide.compl {A : ι → Finset X} {K : Finset X} (h : IsSide A K) : IsSide A Kᶜ := by
  obtain ⟨f, hf⟩ := h
  rcases hf with rfl | rfl
  · exact ⟨f, Or.inr rfl⟩
  · exact ⟨f, Or.inl (compl_compl _)⟩

/-- **Lemmas 6.1, 6.2.** `raise Y z₁ z₂` changes the side probability of `Y` by one and of no
other side of the tree. -/
theorem sideProb_raise (A : ι → Finset X) (Y : Finset X) (z₁ z₂ : X)
    (hz₁ : z₁ ∉ Y) (hz₂ : z₂ ∉ Y)
    (hsep : ∀ K, IsSide A K → K ⊆ Yᶜ → K ≠ Yᶜ → ¬ (z₁ ∈ K ∧ z₂ ∈ K))
    (W : Finset X) (hW : IsSide A W) :
    sideProb (raise Y z₁ z₂) W = if W = Y then 1 else 0 := by
  rw [sideProb_eq, sum_raise]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff]
  by_cases hYW : Y ⊆ W
  · by_cases hWY : W = Y
    · subst hWY
      norm_num [hz₁, hz₂]
    · have hor : z₁ ∈ W ∨ z₂ ∈ W := by
        by_contra hcon
        rw [not_or] at hcon
        exact hsep Wᶜ hW.compl (Finset.compl_subset_compl.mpr hYW)
          (fun h => hWY (compl_injective h))
          ⟨Finset.mem_compl.mpr hcon.1, Finset.mem_compl.mpr hcon.2⟩
      by_cases h1 : z₁ ∈ W <;> by_cases h2 : z₂ ∈ W
      · norm_num [hYW, hWY, h1, h2]
      · norm_num [hYW, hWY, h1, h2]
      · norm_num [hYW, hWY, h1, h2]
      · exact absurd hor (by simp [h1, h2])
  · have hWY : W ≠ Y := by
      intro h
      subst h
      exact hYW (Finset.Subset.refl _)
    norm_num [hYW, hWY]

/-- Points for the perturbation raising side `Y`: no proper sub-side of `Yᶜ` holds both. -/
theorem exists_raise_points (A : ι → Finset X) (hcomp : ∀ e f, Compat (A e) (A f))
    (Y : Finset X) (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty) :
    ∃ z₁ z₂ : X, z₁ ∉ Y ∧ z₂ ∉ Y ∧
      ∀ K, IsSide A K → K ⊆ Yᶜ → K ≠ Yᶜ → ¬ (z₁ ∈ K ∧ z₂ ∈ K) := by
  obtain ⟨y0, hy0⟩ := hY
  obtain ⟨z₁, hz₁, z₂, hz₂, h⟩ := pair_choice Yᶜ hYc y0
    (by rw [Finset.mem_compl, not_not]; exact hy0)
    (fun K => IsSide A K ∧ K ⊆ Yᶜ ∧ K ≠ Yᶜ) (fun K hK => hK.2)
    (fun K L hK hL => side_compat A hcomp hK.1 hL.1)
  exact ⟨z₁, z₂, Finset.mem_compl.mp hz₁, Finset.mem_compl.mp hz₂,
    fun K hK h1 h2 => h K ⟨hK, h1, h2⟩⟩

/-! ### The base law -/

/-- `S` meets both sides of the split with side `A0`. -/
abbrev Cross (A0 S : Finset X) : Prop := (S ∩ A0).Nonempty ∧ (S \ A0).Nonempty

noncomputable def crossSets (A0 : Finset X) : Finset (Finset X) := univ.filter (fun S => Cross A0 S)

noncomputable def innerSets (A0 : Finset X) : Finset (Finset X) :=
  univ.filter (fun S => S ≠ ∅ ∧ ¬ Cross A0 S)

noncomputable def kappa (A0 : Finset X) (ε : ℝ) : ℝ :=
  (1 - ε * (innerSets A0).card) / (crossSets A0).card

/-- Mass `kappa` on each set meeting both sides of `A0`, mass `ε` on every other nonempty set. -/
noncomputable def baseLaw (A0 : Finset X) (ε : ℝ) : Finset X → ℝ := fun S =>
  (if S ∈ crossSets A0 then kappa A0 ε else 0) + (if S ∈ innerSets A0 then ε else 0)

/-- Number of subsets of `X`. -/
noncomputable def NX (X : Type*) [Fintype X] : ℝ := (Fintype.card (Finset X) : ℝ)

theorem NX_pos : 0 < NX X := by
  unfold NX
  exact_mod_cast Fintype.card_pos

theorem crossSets_nonempty (A0 : Finset X) (hne : A0.Nonempty) (hcne : A0ᶜ.Nonempty) :
    (crossSets A0).Nonempty := by
  refine ⟨univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · rw [Finset.univ_inter]; exact hne
  · rw [← Finset.compl_eq_univ_sdiff]; exact hcne

theorem baseLaw_sum (A0 : Finset X) (ε : ℝ) (hcr : (crossSets A0).Nonempty) :
    ∑ S, baseLaw A0 ε S = 1 := by
  simp only [baseLaw]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold kappa
  have hc : ((crossSets A0).card : ℝ) ≠ 0 := by exact_mod_cast hcr.card_pos.ne'
  rw [mul_div_cancel₀ _ hc]
  ring

theorem baseLaw_empty (A0 : Finset X) (ε : ℝ) : baseLaw A0 ε ∅ = 0 := by
  have h1 : (∅ : Finset X) ∉ crossSets A0 := by
    simp [crossSets, Cross]
  have h2 : (∅ : Finset X) ∉ innerSets A0 := by
    simp [innerSets]
  simp only [baseLaw, if_neg h1, if_neg h2, add_zero]

theorem kappa_ge (A0 : Finset X) (ε : ℝ) (hε : 0 ≤ ε) (hεN : ε * NX X ≤ 1 / 2)
    (hcr : (crossSets A0).Nonempty) : 1 / (2 * NX X) ≤ kappa A0 ε := by
  have hN := (NX_pos : 0 < NX X)
  have hcrpos : (0 : ℝ) < (crossSets A0).card := by exact_mod_cast hcr.card_pos
  have hcrN : ((crossSets A0).card : ℝ) ≤ NX X := by
    unfold NX; exact_mod_cast Finset.card_le_univ _
  have hinN : ((innerSets A0).card : ℝ) ≤ NX X := by
    unfold NX; exact_mod_cast Finset.card_le_univ _
  have hnum : 1 / 2 ≤ 1 - ε * (innerSets A0).card := by
    nlinarith [mul_le_mul_of_nonneg_left hinN hε]
  unfold kappa
  rw [le_div_iff₀ hcrpos]
  have h1 : 1 / (2 * NX X) * (crossSets A0).card ≤ 1 / (2 * NX X) * NX X :=
    mul_le_mul_of_nonneg_left hcrN (by positivity)
  have h2 : 1 / (2 * NX X) * NX X = 1 / 2 := by field_simp
  linarith

theorem kappa_nonneg (A0 : Finset X) (ε : ℝ) (hε : 0 ≤ ε) (hεN : ε * NX X ≤ 1 / 2)
    (hcr : (crossSets A0).Nonempty) : 0 ≤ kappa A0 ε := by
  have := kappa_ge A0 ε hε hεN hcr
  have : 0 < 1 / (2 * NX X) := by have := (NX_pos : 0 < NX X); positivity
  linarith

theorem baseLaw_nonneg (A0 : Finset X) (ε : ℝ) (hε : 0 ≤ ε) (hκ : 0 ≤ kappa A0 ε)
    (S : Finset X) : 0 ≤ baseLaw A0 ε S := by
  simp only [baseLaw]
  split_ifs <;> linarith

/-- Side probabilities of the base law on a side of `A0` are at most `ε · N`. -/
theorem sideProb_base_le (A0 : Finset X) (ε : ℝ) (hε : 0 ≤ ε) (Y : Finset X)
    (hY : ∀ S, S ⊆ Y → ¬ Cross A0 S) : sideProb (baseLaw A0 ε) Y ≤ ε * NX X := by
  unfold sideProb
  calc (∑ S, if S ⊆ Y then baseLaw A0 ε S else 0) ≤ ∑ _S : Finset X, ε := by
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs with hS
        · have hnc : S ∉ crossSets A0 := fun h => hY S hS (Finset.mem_filter.mp h).2
          simp only [baseLaw, if_neg hnc, zero_add]
          split_ifs <;> linarith
        · exact hε
    _ = ε * NX X := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NX]
        ring

theorem sideProb_base_nonneg (A0 : Finset X) (ε : ℝ) (hε : 0 ≤ ε) (hκ : 0 ≤ kappa A0 ε)
    (Y : Finset X) : 0 ≤ sideProb (baseLaw A0 ε) Y := by
  unfold sideProb
  refine Finset.sum_nonneg fun S _ => ?_
  split_ifs
  · exact baseLaw_nonneg A0 ε hε hκ S
  · exact le_rfl

theorem cross_of {A0 S : Finset X} {u v : X} (hu : u ∈ S) (huA : u ∈ A0) (hv : v ∈ S)
    (hvA : v ∉ A0) : Cross A0 S :=
  ⟨⟨u, Finset.mem_inter.mpr ⟨hu, huA⟩⟩, ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvA⟩⟩⟩

/-! ### The realizing law -/

/-- The law of Proposition 6.3 with side probabilities `x` on `A0` and `y` on `A0ᶜ`. -/
noncomputable def realLaw (A0 : Finset X) (ε x y : ℝ) (z₁ z₂ w₁ w₂ : X) : Finset X → ℝ :=
  fun S => baseLaw A0 ε S + (x - sideProb (baseLaw A0 ε) A0) * raise A0 z₁ z₂ S +
    (y - sideProb (baseLaw A0 ε) A0ᶜ) * raise A0ᶜ w₁ w₂ S

theorem sum_realLaw (s : Finset (Finset X)) (A0 : Finset X) (ε x y : ℝ) (z₁ z₂ w₁ w₂ : X) :
    ∑ S ∈ s, realLaw A0 ε x y z₁ z₂ w₁ w₂ S =
      ∑ S ∈ s, baseLaw A0 ε S + (x - sideProb (baseLaw A0 ε) A0) * ∑ S ∈ s, raise A0 z₁ z₂ S +
        (y - sideProb (baseLaw A0 ε) A0ᶜ) * ∑ S ∈ s, raise A0ᶜ w₁ w₂ S := by
  simp only [realLaw]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Hypotheses shared by the realizing law. -/
structure RealizeHyp (A0 : Finset X) (ε x y : ℝ) (z₁ z₂ w₁ w₂ : X) : Prop where
  hne : A0.Nonempty
  hcne : A0ᶜ.Nonempty
  hz₁ : z₁ ∉ A0
  hz₂ : z₂ ∉ A0
  hw₁ : w₁ ∈ A0
  hw₂ : w₂ ∈ A0
  hε : 0 < ε
  hεN : ε * NX X ≤ 1 / 2
  hx : ε * NX X < x
  hy : ε * NX X < y
  hsmall : 2 * (x + y) < 1 / (2 * NX X)

theorem RealizeHyp.coeffs {A0 : Finset X} {ε x y : ℝ} {z₁ z₂ w₁ w₂ : X}
    (H : RealizeHyp A0 ε x y z₁ z₂ w₁ w₂) :
    0 < x - sideProb (baseLaw A0 ε) A0 ∧ x - sideProb (baseLaw A0 ε) A0 ≤ x ∧
    0 < y - sideProb (baseLaw A0 ε) A0ᶜ ∧ y - sideProb (baseLaw A0 ε) A0ᶜ ≤ y := by
  have hcr := crossSets_nonempty A0 H.hne H.hcne
  have hκ := kappa_nonneg A0 ε H.hε.le H.hεN hcr
  have h1 := sideProb_base_le A0 ε H.hε.le A0 fun S hS hc => by
    obtain ⟨v, hv⟩ := hc.2
    exact (Finset.mem_sdiff.mp hv).2 (hS (Finset.mem_sdiff.mp hv).1)
  have h2 := sideProb_base_le A0 ε H.hε.le A0ᶜ fun S hS hc => by
    obtain ⟨u, hu⟩ := hc.1
    exact Finset.mem_compl.mp (hS (Finset.mem_inter.mp hu).1) (Finset.mem_inter.mp hu).2
  have h3 := sideProb_base_nonneg A0 ε H.hε.le hκ A0
  have h4 := sideProb_base_nonneg A0 ε H.hε.le hκ A0ᶜ
  refine ⟨by linarith [H.hx], by linarith, by linarith [H.hy], by linarith⟩

theorem realLaw_empty {A0 : Finset X} {ε x y : ℝ} {z₁ z₂ w₁ w₂ : X}
    (H : RealizeHyp A0 ε x y z₁ z₂ w₁ w₂) : realLaw A0 ε x y z₁ z₂ w₁ w₂ ∅ = 0 := by
  simp only [realLaw, baseLaw_empty, raise_empty A0 H.hne, raise_empty A0ᶜ H.hcne]
  ring

theorem realLaw_pos {A0 : Finset X} {ε x y : ℝ} {z₁ z₂ w₁ w₂ : X}
    (H : RealizeHyp A0 ε x y z₁ z₂ w₁ w₂) (S : Finset X) (hS : S ≠ ∅) :
    0 < realLaw A0 ε x y z₁ z₂ w₁ w₂ S := by
  obtain ⟨hcA, hcA', hcB, hcB'⟩ := H.coeffs
  have hcr := crossSets_nonempty A0 H.hne H.hcne
  have hκ := kappa_ge A0 ε H.hε.le H.hεN hcr
  obtain ⟨a0, ha0⟩ := H.hne
  obtain ⟨c0, hc0⟩ := H.hcne
  have hc0' : c0 ∉ A0 := Finset.mem_compl.mp hc0
  simp only [realLaw]
  by_cases hc : Cross A0 S
  · have hin : S ∉ innerSets A0 := fun h => (Finset.mem_filter.mp h).2.2 hc
    have hcs : S ∈ crossSets A0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    simp only [baseLaw, if_pos hcs, if_neg hin, add_zero]
    have r1 := raise_ge A0 z₁ z₂ S
    have r2 := raise_ge A0ᶜ w₁ w₂ S
    nlinarith [mul_nonneg hcA.le (by linarith : (0:ℝ) ≤ raise A0 z₁ z₂ S + 2),
      mul_nonneg hcB.le (by linarith : (0:ℝ) ≤ raise A0ᶜ w₁ w₂ S + 2), H.hsmall]
  · have hin : S ∈ innerSets A0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hc⟩
    have hcs : S ∉ crossSets A0 := fun h => hc (Finset.mem_filter.mp h).2
    simp only [baseLaw, if_neg hcs, if_pos hin, zero_add]
    have n1 : 0 ≤ raise A0 z₁ z₂ S := by
      refine raise_nonneg A0 z₁ z₂ S ?_ ?_ <;> intro h <;> apply hc <;> rw [h]
      · exact cross_of (Finset.mem_insert_of_mem ha0) ha0 (Finset.mem_insert_self _ _) H.hz₁
      · exact cross_of (Finset.mem_insert_of_mem ha0) ha0 (Finset.mem_insert_self _ _) H.hz₂
    have n2 : 0 ≤ raise A0ᶜ w₁ w₂ S := by
      refine raise_nonneg A0ᶜ w₁ w₂ S ?_ ?_ <;> intro h <;> apply hc <;> rw [h]
      · exact cross_of (Finset.mem_insert_self _ _) H.hw₁ (Finset.mem_insert_of_mem hc0) hc0'
      · exact cross_of (Finset.mem_insert_self _ _) H.hw₂ (Finset.mem_insert_of_mem hc0) hc0'
    nlinarith [mul_nonneg hcA.le n1, mul_nonneg hcB.le n2, H.hε]

theorem realLaw_sum {A0 : Finset X} {ε x y : ℝ} {z₁ z₂ w₁ w₂ : X}
    (H : RealizeHyp A0 ε x y z₁ z₂ w₁ w₂) : ∑ S, realLaw A0 ε x y z₁ z₂ w₁ w₂ S = 1 := by
  rw [sum_realLaw, baseLaw_sum A0 ε (crossSets_nonempty A0 H.hne H.hcne), raise_total,
    raise_total]
  ring

theorem sideProb_realLaw (A : ι → Finset X) {A0 : Finset X} {ε x y : ℝ} {z₁ z₂ w₁ w₂ : X}
    (H : RealizeHyp A0 ε x y z₁ z₂ w₁ w₂)
    (hsz : ∀ K, IsSide A K → K ⊆ A0ᶜ → K ≠ A0ᶜ → ¬ (z₁ ∈ K ∧ z₂ ∈ K))
    (hsw : ∀ K, IsSide A K → K ⊆ A0ᶜᶜ → K ≠ A0ᶜᶜ → ¬ (w₁ ∈ K ∧ w₂ ∈ K))
    (W : Finset X) (hW : IsSide A W) :
    sideProb (realLaw A0 ε x y z₁ z₂ w₁ w₂) W =
      sideProb (baseLaw A0 ε) W + (x - sideProb (baseLaw A0 ε) A0) * (if W = A0 then 1 else 0) +
        (y - sideProb (baseLaw A0 ε) A0ᶜ) * (if W = A0ᶜ then 1 else 0) := by
  have hw₁ : w₁ ∉ A0ᶜ := by rw [Finset.mem_compl, not_not]; exact H.hw₁
  have hw₂ : w₂ ∉ A0ᶜ := by rw [Finset.mem_compl, not_not]; exact H.hw₂
  rw [sideProb_eq (realLaw A0 ε x y z₁ z₂ w₁ w₂) W, sum_realLaw, ← sideProb_eq, ← sideProb_eq,
    ← sideProb_eq, sideProb_raise A A0 z₁ z₂ H.hz₁ H.hz₂ hsz W hW,
    sideProb_raise A A0ᶜ w₁ w₂ hw₁ hw₂ hsw W hW]

theorem incl_raise (Y : Finset X) (z₁ z₂ x : X) (hz₁ : z₁ ∉ Y) (hz₂ : z₂ ∉ Y) (hz : z₁ ≠ z₂) :
    ∑ S ∈ univ.filter (fun S => x ∈ S), raise Y z₁ z₂ S = 0 := by
  rw [sum_raise]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hY : x ∈ Y
  · norm_num [hY]
  · by_cases h1 : x = z₁
    · subst h1
      norm_num [hY, hz]
    · by_cases h2 : x = z₂
      · subst h2
        norm_num [hY, h1]
      · norm_num [hY, h1, h2]

/-- Inclusion probability of leaf `x` under `μ`. -/
noncomputable def incl (μ : Finset X → ℝ) (x : X) : ℝ := ∑ S ∈ univ.filter (fun S => x ∈ S), μ S

/-! ### Theorem 2.1(c) -/

/-- **Theorem 2.1(c).** On every tree, for every edge `e`, every choice of the other edge
lengths, and all counts `p < q < r` (with `p ≥ 1`), there are two weighted trees differing only
in the length of `e`, with full-support draw laws, whose matrices `D_p, D_q, D_r` coincide. If
every leaf has a pendant edge and `e` is internal, the two laws also give every leaf the same
inclusion probability. -/
theorem three_counts_insufficient [DecidableEq ι] (A : ι → Finset X)
    (hnt : ∀ e, (A e).Nonempty ∧ (A e)ᶜ.Nonempty)
    (hdist : ∀ e f, e ≠ f → A e ≠ A f ∧ A e ≠ (A f)ᶜ)
    (hcomp : ∀ e f, Compat (A e) (A f))
    (e : ι) (ℓo : ι → ℝ) (hℓo : ∀ f, 0 < ℓo f)
    (p q r : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r) :
    ∃ (ℓ ℓ' : ι → ℝ) (μ μ' : Finset X → ℝ),
      (∀ f, f ≠ e → ℓ f = ℓo f ∧ ℓ' f = ℓo f) ∧ (∀ f, 0 < ℓ f) ∧ (∀ f, 0 < ℓ' f) ∧
      ℓ e ≠ ℓ' e ∧
      μ ∅ = 0 ∧ (∀ S, S ≠ ∅ → 0 < μ S) ∧ ∑ S, μ S = 1 ∧
      μ' ∅ = 0 ∧ (∀ S, S ≠ ∅ → 0 < μ' S) ∧ ∑ S, μ' S = 1 ∧
      (∀ k : ℕ, (k = p ∨ k = q ∨ k = r) → ∀ i j,
        expectedDist μ A ℓ k i j = expectedDist μ' A ℓ' k i j) ∧
      ((∀ x : X, IsSide A {x}) → 2 ≤ (A e).card → 2 ≤ (A e)ᶜ.card →
        ∀ x, incl μ x = incl μ' x) := by
  have hN := (NX_pos : 0 < NX X)
  set A0 := A e with hA0
  have hne : A0.Nonempty := (hnt e).1
  have hcne : A0ᶜ.Nonempty := (hnt e).2
  -- Proposition 5.1 with bases below `η = 1 / (8 N)`
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
  obtain ⟨L, a, b, L', a', b', hL, hL', hLL, ha, haη, hb, hbη, ha', ha'η, hb', hb'η, hresp⟩ :=
    prop51 p q r hp' hpq' hqr' (1 / (8 * NX X)) (by positivity)
  set m := min (min a b) (min a' b') with hm
  have hm0 : 0 < m := lt_min (lt_min ha hb) (lt_min ha' hb')
  have hma : m ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hmb : m ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hma' : m ≤ a' := (min_le_right _ _).trans (min_le_left _ _)
  have hmb' : m ≤ b' := (min_le_right _ _).trans (min_le_right _ _)
  set ε := m / (2 * NX X) with hεdef
  have hε : 0 < ε := by positivity
  have hεN : ε * NX X = m / 2 := by
    rw [hεdef]
    first
    | (field_simp; ring)
    | field_simp
  have hη1 : 1 / (8 * NX X) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ NX X := by
      unfold NX; exact_mod_cast Fintype.card_pos
    linarith
  have hsmallη : 4 * (1 / (8 * NX X)) = 1 / (2 * NX X) := by
    first
    | (field_simp; ring)
    | field_simp
  -- perturbation points
  obtain ⟨z₁, z₂, hz₁, hz₂, hsz⟩ := exists_raise_points A hcomp A0 hne hcne
  obtain ⟨w₁, w₂, hw₁', hw₂', hsw⟩ := exists_raise_points A hcomp A0ᶜ hcne
    (by rw [compl_compl]; exact hne)
  have hw₁ : w₁ ∈ A0 := by rw [Finset.mem_compl, not_not] at hw₁'; exact hw₁'
  have hw₂ : w₂ ∈ A0 := by rw [Finset.mem_compl, not_not] at hw₂'; exact hw₂'
  have H : RealizeHyp A0 ε a b z₁ z₂ w₁ w₂ :=
    ⟨hne, hcne, hz₁, hz₂, hw₁, hw₂, hε, by rw [hεN]; linarith, by rw [hεN]; linarith,
      by rw [hεN]; linarith, by linarith⟩
  have H' : RealizeHyp A0 ε a' b' z₁ z₂ w₁ w₂ :=
    ⟨hne, hcne, hz₁, hz₂, hw₁, hw₂, hε, by rw [hεN]; linarith, by rw [hεN]; linarith,
      by rw [hεN]; linarith, by linarith⟩
  set μ := realLaw A0 ε a b z₁ z₂ w₁ w₂ with hμ
  set μ' := realLaw A0 ε a' b' z₁ z₂ w₁ w₂ with hμ'
  set ℓ : ι → ℝ := fun f => if f = e then L else ℓo f with hℓ
  set ℓ' : ι → ℝ := fun f => if f = e then L' else ℓo f with hℓ'
  have hA0ne : A0 ≠ A0ᶜ := by
    intro h
    obtain ⟨u, hu⟩ := hne
    have hu' := hu
    rw [h] at hu'
    exact Finset.mem_compl.mp hu' hu
  -- side probabilities
  have hsideA : ∀ x y : ℝ, ∀ Hx : RealizeHyp A0 ε x y z₁ z₂ w₁ w₂,
      sideProb (realLaw A0 ε x y z₁ z₂ w₁ w₂) A0 = x ∧
      sideProb (realLaw A0 ε x y z₁ z₂ w₁ w₂) A0ᶜ = y ∧
      ∀ W, IsSide A W → W ≠ A0 → W ≠ A0ᶜ →
        sideProb (realLaw A0 ε x y z₁ z₂ w₁ w₂) W = sideProb (baseLaw A0 ε) W := by
    intro x y Hx
    refine ⟨?_, ?_, ?_⟩
    · rw [sideProb_realLaw A Hx hsz hsw A0 ⟨e, Or.inl rfl⟩, if_pos rfl, if_neg hA0ne]; ring
    · rw [sideProb_realLaw A Hx hsz hsw A0ᶜ ⟨e, Or.inr rfl⟩, if_neg hA0ne.symm, if_pos rfl]; ring
    · intro W hW h1 h2
      rw [sideProb_realLaw A Hx hsz hsw W hW, if_neg h1, if_neg h2]; ring
  obtain ⟨sA, sB, sO⟩ := hsideA a b H
  obtain ⟨sA', sB', sO'⟩ := hsideA a' b' H'
  refine ⟨ℓ, ℓ', μ, μ', fun f hf => ⟨if_neg hf, if_neg hf⟩, ?_, ?_, ?_,
    realLaw_empty H, realLaw_pos H, realLaw_sum H,
    realLaw_empty H', realLaw_pos H', realLaw_sum H', ?_, ?_⟩
  · intro f; simp only [hℓ]; split_ifs; exacts [hL, hℓo f]
  · intro f; simp only [hℓ']; split_ifs; exacts [hL', hℓo f]
  · simp only [hℓ, hℓ', if_pos rfl]; exact hLL
  · intro k hk i j
    have hk1 : 1 ≤ k := by rcases hk with h | h | h <;> omega
    rw [expectedDist_eq_metric μ (realLaw_empty H) A ℓ k hk1,
      expectedDist_eq_metric μ' (realLaw_empty H') A ℓ' k hk1]
    congr 1
    funext f
    simp only [respW]
    by_cases hf : f = e
    · subst hf
      simp only [hℓ, hℓ', if_pos rfl]
      rw [← hA0, sA, sB, sA', sB']
      have hkr : ((k : ℝ) = p ∨ (k : ℝ) = q ∨ (k : ℝ) = r) := by
        rcases hk with h | h | h <;> simp [h]
      have := hresp k hkr
      simp only [Real.rpow_natCast] at this
      exact this
    · simp only [hℓ, hℓ', if_neg hf]
      have hd := hdist f e hf
      have h1 : A f ≠ A0 := hd.1
      have h2 : A f ≠ A0ᶜ := hd.2
      have h3 : (A f)ᶜ ≠ A0 := fun h => h2 (by rw [← h, compl_compl])
      have h4 : (A f)ᶜ ≠ A0ᶜ := fun h => h1 (compl_injective h)
      rw [sO (A f) ⟨f, Or.inl rfl⟩ h1 h2, sO' (A f) ⟨f, Or.inl rfl⟩ h1 h2,
        sO (A f)ᶜ ⟨f, Or.inr rfl⟩ h3 h4, sO' (A f)ᶜ ⟨f, Or.inr rfl⟩ h3 h4]
  · intro htriv hcard hcard' x
    have hz : z₁ ≠ z₂ := by
      intro h
      apply hsz {z₁} (htriv z₁) (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hz₁))
      · intro h'
        have := congrArg Finset.card h'
        rw [Finset.card_singleton] at this
        omega
      · exact ⟨Finset.mem_singleton_self _, by rw [h]; exact Finset.mem_singleton_self _⟩
    have hw : w₁ ≠ w₂ := by
      intro h
      apply hsw {w₁} (htriv w₁) (by rw [compl_compl]; exact Finset.singleton_subset_iff.mpr hw₁)
      · intro h'
        rw [compl_compl] at h'
        have := congrArg Finset.card h'
        rw [Finset.card_singleton] at this
        omega
      · exact ⟨Finset.mem_singleton_self _, by rw [h]; exact Finset.mem_singleton_self _⟩
    simp only [incl, hμ, hμ', sum_realLaw, incl_raise A0 z₁ z₂ x hz₁ hz₂ hz,
      incl_raise A0ᶜ w₁ w₂ x hw₁' hw₂' hw]
    ring

end FourCounts
