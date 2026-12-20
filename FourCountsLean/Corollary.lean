import FourCountsLean.Realize

/-!
# Corollary 2.2: no set of at most three counts suffices
-/

namespace FourCounts

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]

/-- Any three positive counts (repeats allowed) lie in some strictly increasing triple. -/
theorem extend_to_triple (k₁ k₂ k₃ : ℕ) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) (h₃ : 1 ≤ k₃) :
    ∃ p q r : ℕ, 1 ≤ p ∧ p < q ∧ q < r ∧
      ∀ k, (k = k₁ ∨ k = k₂ ∨ k = k₃) → (k = p ∨ k = q ∨ k = r) := by
  first
  | exact ⟨k₁, k₂, k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, k₂, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, k₂, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, k₃, k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, k₃, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, k₃, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, (k₁ + k₂ + k₃ + 1), k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, (k₁ + k₂ + k₃ + 1), k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, (k₁ + k₂ + k₃ + 1), (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, (k₁ + k₂ + k₃ + 2), k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, (k₁ + k₂ + k₃ + 2), k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₁, (k₁ + k₂ + k₃ + 2), (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, k₁, k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, k₁, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, k₁, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, k₃, k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, k₃, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, k₃, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, (k₁ + k₂ + k₃ + 1), k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, (k₁ + k₂ + k₃ + 1), k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, (k₁ + k₂ + k₃ + 1), (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, (k₁ + k₂ + k₃ + 2), k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, (k₁ + k₂ + k₃ + 2), k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₂, (k₁ + k₂ + k₃ + 2), (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, k₁, k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, k₁, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, k₁, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, k₂, k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, k₂, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, k₂, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, (k₁ + k₂ + k₃ + 1), k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, (k₁ + k₂ + k₃ + 1), k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, (k₁ + k₂ + k₃ + 1), (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, (k₁ + k₂ + k₃ + 2), k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, (k₁ + k₂ + k₃ + 2), k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨k₃, (k₁ + k₂ + k₃ + 2), (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₁, k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₁, k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₁, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₂, k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₂, k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₂, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₃, k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₃, k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), k₃, (k₁ + k₂ + k₃ + 2), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), (k₁ + k₂ + k₃ + 2), k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), (k₁ + k₂ + k₃ + 2), k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 1), (k₁ + k₂ + k₃ + 2), k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₁, k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₁, k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₁, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₂, k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₂, k₃, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₂, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₃, k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₃, k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), k₃, (k₁ + k₂ + k₃ + 1), by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), (k₁ + k₂ + k₃ + 1), k₁, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), (k₁ + k₂ + k₃ + 1), k₂, by omega, by omega, by omega, fun k hk => by omega⟩
  | exact ⟨(k₁ + k₂ + k₃ + 2), (k₁ + k₂ + k₃ + 1), k₃, by omega, by omega, by omega, fun k hk => by omega⟩

/-- **Corollary 2.2.** For every tree, every edge and every set of at most three positive
counts `{k₁, k₂, k₃}` (repeats allowed), two weighted trees differing only in the length of
that edge, with full-support draw laws, have identical matrices at those counts. Hence no set of
at most three counts determines the edge lengths, and four is the exact threshold. -/
theorem at_most_three_counts_insufficient [DecidableEq ι] (A : ι → Finset X)
    (hnt : ∀ e, (A e).Nonempty ∧ (A e)ᶜ.Nonempty)
    (hdist : ∀ e f, e ≠ f → A e ≠ A f ∧ A e ≠ (A f)ᶜ)
    (hcomp : ∀ e f, Compat (A e) (A f))
    (e : ι) (ℓo : ι → ℝ) (hℓo : ∀ f, 0 < ℓo f)
    (k₁ k₂ k₃ : ℕ) (h₁ : 1 ≤ k₁) (h₂ : 1 ≤ k₂) (h₃ : 1 ≤ k₃) :
    ∃ (ℓ ℓ' : ι → ℝ) (μ μ' : Finset X → ℝ),
      (∀ f, f ≠ e → ℓ f = ℓo f ∧ ℓ' f = ℓo f) ∧ (∀ f, 0 < ℓ f) ∧ (∀ f, 0 < ℓ' f) ∧
      ℓ e ≠ ℓ' e ∧
      μ ∅ = 0 ∧ (∀ S, S ≠ ∅ → 0 < μ S) ∧ ∑ S, μ S = 1 ∧
      μ' ∅ = 0 ∧ (∀ S, S ≠ ∅ → 0 < μ' S) ∧ ∑ S, μ' S = 1 ∧
      ∀ k : ℕ, (k = k₁ ∨ k = k₂ ∨ k = k₃) → ∀ i j,
        expectedDist μ A ℓ k i j = expectedDist μ' A ℓ' k i j := by
  obtain ⟨p, q, r, hp, hpq, hqr, hsub⟩ := extend_to_triple k₁ k₂ k₃ h₁ h₂ h₃
  obtain ⟨ℓ, ℓ', μ, μ', hoth, hpos, hpos', hne, h0, hfs, hsum, h0', hfs', hsum', hD, -⟩ :=
    three_counts_insufficient A hnt hdist hcomp e ℓo hℓo p q r hp hpq hqr
  exact ⟨ℓ, ℓ', μ, μ', hoth, hpos, hpos', hne, h0, hfs, hsum, h0', hfs', hsum',
    fun k hk => hD k (hsub k hk)⟩

end FourCounts
