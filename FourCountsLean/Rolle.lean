import Mathlib

/-!
# Counting zeros through Rolle's theorem

If a differentiable real function vanishes on a finite set `Z`, its derivative
vanishes on a finite set with at most one point fewer.
-/

open Finset

namespace FourCounts

/-- **Rolle counting.** If `f` is differentiable and vanishes on the finite set `Z`, then
`deriv f` vanishes on some finite set `Z'` with `Z.card ≤ Z'.card + 1`. -/
theorem rolle_count (f : ℝ → ℝ) (hf : Differentiable ℝ f) (Z : Finset ℝ)
    (hZ : ∀ x ∈ Z, f x = 0) :
    ∃ Z' : Finset ℝ, Z.card ≤ Z'.card + 1 ∧ ∀ y ∈ Z', deriv f y = 0 := by
  have key : ∀ Z : Finset ℝ, (∀ x ∈ Z, f x = 0) →
      ∃ Z' : Finset ℝ, Z.card ≤ Z'.card + 1 ∧ (∀ y ∈ Z', deriv f y = 0) ∧
        ∀ y ∈ Z', ∃ x ∈ Z, y < x := by
    intro Z
    induction Z using Finset.induction_on_max with
    | empty => intro _; exact ⟨∅, by simp, by simp, by simp⟩
    | insert a s has ih =>
      intro hz
      have hs : ∀ x ∈ s, f x = 0 := fun x hx => hz x (mem_insert_of_mem hx)
      obtain ⟨Z', hcard, hder, hlt⟩ := ih hs
      have ha_notin : a ∉ s := fun h => lt_irrefl a (has a h)
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, by simp, by simp, by simp⟩
      · set b := s.max' hne with hb
        have hbs : b ∈ s := s.max'_mem hne
        have hba : b < a := has b hbs
        have hfab : f b = f a := by rw [hs b hbs, hz a (mem_insert_self a s)]
        obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hba hf.continuous.continuousOn hfab
        have hc_notin : c ∉ Z' := by
          intro hcZ
          obtain ⟨x, hx, hcx⟩ := hlt c hcZ
          have hxb : x ≤ b := s.le_max' x hx
          linarith [hc.1]
        refine ⟨insert c Z', ?_, ?_, ?_⟩
        · simp only [card_insert_eq_ite, if_neg ha_notin, if_neg hc_notin]
          omega
        · intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact hdc
          · exact hder y hy
        · intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact ⟨a, mem_insert_self a s, hc.2⟩
          · obtain ⟨x, hx, hyx⟩ := hlt y hy
            exact ⟨x, mem_insert_of_mem hx, hyx⟩
  obtain ⟨Z', h1, h2, -⟩ := key Z hZ
  exact ⟨Z', h1, h2⟩

end FourCounts
