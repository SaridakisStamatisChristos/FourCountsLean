import FourCountsLean.Tree

/-!
# Tree-metric uniqueness (paper, Lemma 3.1) and the full Theorem 2.1(b)

A tree is a family of splits `A : ι → Finset X` (one side of each edge) that are
nontrivial, pairwise distinct as splits, and pairwise compatible. Its path metric
with edge weights `w` is `metric A w`.

* `exists_witness`: for every split there is a quartet `a, a' | b, b'` that no other
  split induces.
* `split_iff`: with positive weights, `P | Pᶜ` is a split of the tree iff every quartet
  across it has positive four-point value. So the metric determines the topology.
* `weight_eq`: the metric determines every edge weight, even across two trees.
* `four_counts_full`: Theorem 2.1(b) for two trees of unknown topology.
-/

open Finset

namespace FourCounts

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `Q` separates `i` and `j`. -/
abbrev Sep (Q : Finset X) (i j : X) : Prop := (i ∈ Q ∧ j ∉ Q) ∨ (j ∈ Q ∧ i ∉ Q)

/-- `Q` induces the quartet split `{a, a'} | {b, b'}`. -/
abbrev Induces (Q : Finset X) (a a' b b' : X) : Prop :=
  (a ∈ Q ∧ a' ∈ Q ∧ b ∉ Q ∧ b' ∉ Q) ∨ (a ∉ Q ∧ a' ∉ Q ∧ b ∈ Q ∧ b' ∈ Q)

/-- Compatible splits: the four intersections of their sides are not all nonempty. -/
def Compat (P Q : Finset X) : Prop :=
  ¬ ((∃ z, z ∈ P ∧ z ∈ Q) ∧ (∃ z, z ∈ P ∧ z ∉ Q) ∧ (∃ z, z ∉ P ∧ z ∈ Q) ∧
    (∃ z, z ∉ P ∧ z ∉ Q))

theorem Compat.symm {P Q : Finset X} (h : Compat P Q) : Compat Q P := by
  rintro ⟨⟨z1, h1, h1'⟩, ⟨z2, h2, h2'⟩, ⟨z3, h3, h3'⟩, ⟨z4, h4, h4'⟩⟩
  exact h ⟨⟨z1, h1', h1⟩, ⟨z3, h3', h3⟩, ⟨z2, h2', h2⟩, ⟨z4, h4', h4⟩⟩

theorem Compat.compl_left {P Q : Finset X} (h : Compat P Q) : Compat Pᶜ Q := by
  rintro ⟨⟨z1, h1, h1'⟩, ⟨z2, h2, h2'⟩, ⟨z3, h3, h3'⟩, ⟨z4, h4, h4'⟩⟩
  rw [Finset.mem_compl] at h1 h2
  rw [Finset.mem_compl, not_not] at h3 h4
  exact h ⟨⟨z3, h3, h3'⟩, ⟨z4, h4, h4'⟩, ⟨z1, h1, h1'⟩, ⟨z2, h2, h2'⟩⟩

theorem Compat.compl_right {P Q : Finset X} (h : Compat P Q) : Compat P Qᶜ :=
  h.symm.compl_left.symm

theorem Induces_compl (Q : Finset X) (a a' b b' : X) :
    Induces Qᶜ a a' b b' ↔ Induces Q a a' b b' := by
  simp only [Induces, Finset.mem_compl, not_not]
  constructor <;> intro h <;> tauto

/-- A split inducing `{a,a'}|{b,b'}` is incompatible with one inducing `{a,b}|{a',b'}`. -/
theorem not_compat_of_cross {P Q : Finset X} {a a' b b' : X}
    (h1 : Induces P a a' b b') (h2 : Induces Q a b a' b') : ¬ Compat P Q := by
  intro hc
  apply hc
  rcases h1 with ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p3, p4⟩ <;>
    rcases h2 with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | exact ⟨a, ‹_›, ‹_›⟩
    | exact ⟨a', ‹_›, ‹_›⟩
    | exact ⟨b, ‹_›, ‹_›⟩
    | exact ⟨b', ‹_›, ‹_›⟩

/-- Two compatible sides sharing a point and both missing a point are nested. -/
theorem laminar {K L : Finset X} (h : Compat K L) {z p : X} (hzK : z ∈ K) (hzL : z ∈ L)
    (hpK : p ∉ K) (hpL : p ∉ L) : K ⊆ L ∨ L ⊆ K := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨u, huK, huL⟩ := Finset.not_subset.mp hcon.1
  obtain ⟨v, hvL, hvK⟩ := Finset.not_subset.mp hcon.2
  exact h ⟨⟨z, hzK, hzL⟩, ⟨u, huK, huL⟩, ⟨v, hvK, hvL⟩, ⟨p, hpK, hpL⟩⟩

/-- In a laminar family of proper subsets of `R`, some two points of `R` (possibly equal)
lie together in no member of the family. -/
theorem pair_choice (R : Finset X) (hR : R.Nonempty) (p : X) (hp : p ∉ R)
    (Fam : Finset X → Prop) (hsub : ∀ K, Fam K → K ⊆ R ∧ K ≠ R)
    (hlam : ∀ K L, Fam K → Fam L → Compat K L) :
    ∃ u ∈ R, ∃ u' ∈ R, ∀ K, Fam K → ¬ (u ∈ K ∧ u' ∈ K) := by
  classical
  obtain ⟨u, hu⟩ := hR
  set G : Finset (Finset X) :=
    (Finset.univ : Finset (Finset X)).filter (fun K => Fam K ∧ u ∈ K) with hG
  by_cases hGne : G.Nonempty
  · obtain ⟨m, hmG, hmax⟩ := Finset.exists_max_image G Finset.card hGne
    have hmF : Fam m ∧ u ∈ m := (Finset.mem_filter.mp hmG).2
    obtain ⟨hmR, hmne⟩ := hsub m hmF.1
    obtain ⟨u', hu'R, hu'm⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hmR, hmne⟩)
    refine ⟨u, hu, u', hu'R, fun K hK hboth => ?_⟩
    have hKG : K ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hboth.1⟩
    have hpK : p ∉ K := fun h => hp ((hsub K hK).1 h)
    have hpm : p ∉ m := fun h => hp (hmR h)
    rcases laminar (hlam K m hK hmF.1) hboth.1 hmF.2 hpK hpm with h | h
    · exact hu'm (h hboth.2)
    · have hmK : m = K := Finset.eq_of_subset_of_card_le h (hmax K hKG)
      rw [← hmK] at hboth
      exact hu'm hboth.2
  · refine ⟨u, hu, u, hu, fun K hK hboth => hGne ⟨K, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hboth.1⟩

variable {ι : Type*} [Fintype ι]

/-- `K` is a side of some split of the family. -/
def IsSide (A : ι → Finset X) (K : Finset X) : Prop := ∃ f, K = A f ∨ K = (A f)ᶜ

theorem side_compat (A : ι → Finset X) (hcomp : ∀ e f, Compat (A e) (A f))
    {K L : Finset X} (hK : IsSide A K) (hL : IsSide A L) : Compat K L := by
  obtain ⟨f, rfl | rfl⟩ := hK <;> obtain ⟨g, rfl | rfl⟩ := hL
  · exact hcomp f g
  · exact (hcomp f g).compl_right
  · exact (hcomp f g).compl_left
  · exact (hcomp f g).compl_left.compl_right

/-- **Quartet witness.** For a bipartition `P | Pᶜ` compatible with every split, there are
`a, a' ∈ P` and `b, b' ∉ P` such that no split other than `P | Pᶜ` induces
`{a, a'} | {b, b'}`. -/
theorem exists_witness (A : ι → Finset X) (hcomp : ∀ e f, Compat (A e) (A f))
    (P : Finset X) (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) (hPcomp : ∀ f, Compat P (A f)) :
    ∃ a ∈ P, ∃ a' ∈ P, ∃ b ∈ Pᶜ, ∃ b' ∈ Pᶜ,
      ∀ f, A f ≠ P → A f ≠ Pᶜ → ¬ Induces (A f) a a' b b' := by
  obtain ⟨p0, hp0⟩ := hPc
  obtain ⟨q0, hq0⟩ := hP
  obtain ⟨a, ha, a', ha', hA⟩ := pair_choice P ⟨q0, hq0⟩ p0 (Finset.mem_compl.mp hp0)
    (fun K => IsSide A K ∧ K ⊆ P ∧ K ≠ P) (fun K hK => hK.2)
    (fun K L hK hL => side_compat A hcomp hK.1 hL.1)
  obtain ⟨b, hb, b', hb', hB⟩ := pair_choice Pᶜ ⟨p0, hp0⟩ q0
    (by rw [Finset.mem_compl, not_not]; exact hq0)
    (fun K => IsSide A K ∧ K ⊆ Pᶜ ∧ K ≠ Pᶜ) (fun K hK => hK.2)
    (fun K L hK hL => side_compat A hcomp hK.1 hL.1)
  refine ⟨a, ha, a', ha', b, hb, b', hb', fun f hfP hfPc hind => ?_⟩
  have key : ∀ Q : Finset X, IsSide A Q → IsSide A Qᶜ → Compat P Q → Q ≠ P →
      a ∈ Q → a' ∈ Q → b ∉ Q → b' ∉ Q → False := by
    intro Q hQ hQc hPQ hQP haQ ha'Q hbQ hb'Q
    by_cases h1 : ∃ z, z ∈ P ∧ z ∉ Q
    · have h2 : ¬ ∃ z, z ∉ P ∧ z ∈ Q := fun h2 =>
        hPQ ⟨⟨a, ha, haQ⟩, h1, h2, ⟨b, Finset.mem_compl.mp hb, hbQ⟩⟩
      have hQsub : Q ⊆ P := fun z hz => by
        by_contra hzP
        exact h2 ⟨z, hzP, hz⟩
      exact hA Q ⟨hQ, hQsub, hQP⟩ ⟨haQ, ha'Q⟩
    · have hQcsub : Qᶜ ⊆ Pᶜ := fun z hz => by
        rw [Finset.mem_compl] at hz ⊢
        intro hzP
        exact h1 ⟨z, hzP, hz⟩
      have hQcne : Qᶜ ≠ Pᶜ := fun h => hQP (compl_injective h)
      exact hB Qᶜ ⟨hQc, hQcsub, hQcne⟩ ⟨Finset.mem_compl.mpr hbQ, Finset.mem_compl.mpr hb'Q⟩
  rcases hind with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact key (A f) ⟨f, Or.inl rfl⟩ ⟨f, Or.inr rfl⟩ (hPcomp f) hfP h1 h2 h3 h4
  · refine key (A f)ᶜ ⟨f, Or.inr rfl⟩ ⟨f, Or.inl (compl_compl _)⟩ (hPcomp f).compl_right ?_
      (Finset.mem_compl.mpr h1) (Finset.mem_compl.mpr h2) ?_ ?_
    · intro h
      apply hfPc
      rw [← h, compl_compl]
    · rw [Finset.mem_compl, not_not]; exact h3
    · rw [Finset.mem_compl, not_not]; exact h4

/-! ### Path metric and the four-point value -/

/-- Path metric of the tree with edge weights `w`. -/
noncomputable def metric (A : ι → Finset X) (w : ι → ℝ) (i j : X) : ℝ :=
  ∑ e, if Sep (A e) i j then w e else 0

/-- Four-point value `d(a,b) + d(a',b') - d(a,a') - d(b,b')`. -/
noncomputable def phi (A : ι → Finset X) (w : ι → ℝ) (a a' b b' : X) : ℝ :=
  metric A w a b + metric A w a' b' - metric A w a a' - metric A w b b'

theorem quartet_term (Q : Finset X) (a a' b b' : X) (x : ℝ) :
    (if Sep Q a b then x else 0) + (if Sep Q a' b' then x else 0) -
      (if Sep Q a a' then x else 0) - (if Sep Q b b' then x else 0) =
    (if Induces Q a a' b b' then 2 * x else 0) - (if Induces Q a b a' b' then 2 * x else 0) := by
  by_cases ha : a ∈ Q <;> by_cases ha' : a' ∈ Q <;> by_cases hb : b ∈ Q <;>
    by_cases hb' : b' ∈ Q <;> simp [Sep, Induces, ha, ha', hb, hb'] <;> ring

theorem phi_eq (A : ι → Finset X) (w : ι → ℝ) (a a' b b' : X) :
    phi A w a a' b b' = ∑ e, ((if Induces (A e) a a' b b' then 2 * w e else 0) -
      (if Induces (A e) a b a' b' then 2 * w e else 0)) := by
  unfold phi metric
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => quartet_term (A e) a a' b b' (w e)

/-- If no split induces `{a,a'}|{b,b'}`, the four-point value is `≤ 0`. -/
theorem phi_nonpos (A : ι → Finset X) (w : ι → ℝ) (hw : ∀ e, 0 < w e) {a a' b b' : X}
    (hno : ∀ f, ¬ Induces (A f) a a' b b') : phi A w a a' b b' ≤ 0 := by
  rw [phi_eq]
  refine Finset.sum_nonpos fun f _ => ?_
  rw [if_neg (hno f)]
  split_ifs <;> linarith [hw f]

/-- A split of the tree has positive four-point value on every quartet across it. -/
theorem phi_pos (A : ι → Finset X) (w : ι → ℝ) (hw : ∀ e, 0 < w e)
    (hcomp : ∀ e f, Compat (A e) (A f)) (e : ι) {a a' b b' : X}
    (hind : Induces (A e) a a' b b') : 0 < phi A w a a' b b' := by
  rw [phi_eq]
  have hcross : ∀ f, ¬ Induces (A f) a b a' b' := fun f h =>
    not_compat_of_cross hind h (hcomp e f)
  have hsum : (∑ f, ((if Induces (A f) a a' b b' then 2 * w f else 0) -
      (if Induces (A f) a b a' b' then 2 * w f else 0))) =
      ∑ f, (if Induces (A f) a a' b b' then 2 * w f else 0) :=
    Finset.sum_congr rfl fun f _ => by rw [if_neg (hcross f), sub_zero]
  rw [hsum]
  have hnn : ∀ f ∈ (Finset.univ : Finset ι),
      0 ≤ (if Induces (A f) a a' b b' then 2 * w f else 0) := fun f _ => by
    split_ifs <;> linarith [hw f]
  calc (0 : ℝ) < 2 * w e := by linarith [hw e]
    _ = (if Induces (A e) a a' b b' then 2 * w e else 0) := (if_pos hind).symm
    _ ≤ ∑ f, (if Induces (A f) a a' b b' then 2 * w f else 0) :=
      Finset.single_le_sum hnn (Finset.mem_univ e)

/-- **Lemma 3.1, topology.** With positive weights, `P | Pᶜ` is a split of the tree iff
every quartet across it has positive four-point value. -/
theorem split_iff (A : ι → Finset X) (w : ι → ℝ) (hw : ∀ e, 0 < w e)
    (hcomp : ∀ e f, Compat (A e) (A f)) (P : Finset X) (hP : P.Nonempty)
    (hPc : Pᶜ.Nonempty) :
    (∃ e, A e = P ∨ A e = Pᶜ) ↔
      ∀ a ∈ P, ∀ a' ∈ P, ∀ b ∈ Pᶜ, ∀ b' ∈ Pᶜ, 0 < phi A w a a' b b' := by
  constructor
  · rintro ⟨e, he⟩ a ha a' ha' b hb b' hb'
    apply phi_pos A w hw hcomp e
    rw [Finset.mem_compl] at hb hb'
    rcases he with he | he
    · rw [he]; exact Or.inl ⟨ha, ha', hb, hb'⟩
    · rw [he]
      exact Or.inr ⟨fun h => Finset.mem_compl.mp h ha, fun h => Finset.mem_compl.mp h ha',
        Finset.mem_compl.mpr hb, Finset.mem_compl.mpr hb'⟩
  · intro hpos
    by_contra hnot
    push_neg at hnot
    by_cases hall : ∀ f, Compat P (A f)
    · obtain ⟨a, ha, a', ha', b, hb, b', hb', hw0⟩ := exists_witness A hcomp P hP hPc hall
      have := phi_nonpos A w hw (fun f => hw0 f (hnot f).1 (hnot f).2)
        (a := a) (a' := a') (b := b) (b' := b')
      linarith [hpos a ha a' ha' b hb b' hb']
    · push_neg at hall
      obtain ⟨T, hT⟩ := hall
      unfold Compat at hT
      rw [not_not] at hT
      obtain ⟨⟨a, ha, haT⟩, ⟨a', ha', ha'T⟩, ⟨b, hb, hbT⟩, ⟨b', hb', hb'T⟩⟩ := hT
      have hcrossT : Induces (A T) a b a' b' := Or.inl ⟨haT, hbT, ha'T, hb'T⟩
      have hno : ∀ f, ¬ Induces (A f) a a' b b' := fun f h =>
        not_compat_of_cross h hcrossT (hcomp f T)
      have := phi_nonpos A w hw hno
      linarith [hpos a ha a' ha' b (Finset.mem_compl.mpr hb) b' (Finset.mem_compl.mpr hb')]

variable {ι' : Type*} [Fintype ι']

theorem phi_congr (A : ι → Finset X) (w : ι → ℝ) (A' : ι' → Finset X) (w' : ι' → ℝ)
    (hd : ∀ i j, metric A w i j = metric A' w' i j) (a a' b b' : X) :
    phi A w a a' b b' = phi A' w' a a' b b' := by
  unfold phi
  rw [hd, hd, hd, hd]

/-- **Lemma 3.1, topology across two trees.** Equal metrics with positive weights give the
same splits. -/
theorem same_splits (A : ι → Finset X) (w : ι → ℝ) (A' : ι' → Finset X) (w' : ι' → ℝ)
    (hw : ∀ e, 0 < w e) (hw' : ∀ e, 0 < w' e)
    (hcomp : ∀ e f, Compat (A e) (A f)) (hcomp' : ∀ e f, Compat (A' e) (A' f))
    (hnt : ∀ e, (A e).Nonempty ∧ (A e)ᶜ.Nonempty)
    (hd : ∀ i j, metric A w i j = metric A' w' i j) :
    ∀ e, ∃ e', A' e' = A e ∨ A' e' = (A e)ᶜ := by
  intro e
  refine (split_iff A' w' hw' hcomp' (A e) (hnt e).1 (hnt e).2).mpr ?_
  intro a ha a' ha' b hb b' hb'
  rw [← phi_congr A w A' w' hd]
  exact (split_iff A w hw hcomp (A e) (hnt e).1 (hnt e).2).mp ⟨e, Or.inl rfl⟩
    a ha a' ha' b hb b' hb'

/-- **Lemma 3.1, weights.** Equal metrics with positive weights give equal weights on
matching edges, for two trees of possibly different presentation. -/
theorem weight_eq (A : ι → Finset X) (w : ι → ℝ) (A' : ι' → Finset X) (w' : ι' → ℝ)
    (hw : ∀ e, 0 < w e) (hw' : ∀ e, 0 < w' e)
    (hcomp : ∀ e f, Compat (A e) (A f)) (hcomp' : ∀ e f, Compat (A' e) (A' f))
    (hnt : ∀ e, (A e).Nonempty ∧ (A e)ᶜ.Nonempty)
    (hnt' : ∀ e, (A' e).Nonempty ∧ (A' e)ᶜ.Nonempty)
    (hdist : ∀ e f, e ≠ f → A e ≠ A f ∧ A e ≠ (A f)ᶜ)
    (hdist' : ∀ e f, e ≠ f → A' e ≠ A' f ∧ A' e ≠ (A' f)ᶜ)
    (hd : ∀ i j, metric A w i j = metric A' w' i j)
    (e : ι) (e' : ι') (he' : A' e' = A e ∨ A' e' = (A e)ᶜ) : w e = w' e' := by
  set P := A e with hPdef
  obtain ⟨a, ha, a', ha', b, hb, b', hb', hwit⟩ :=
    exists_witness A hcomp P (hnt e).1 (hnt e).2 (fun f => hcomp e f)
  have hbP : b ∉ P := Finset.mem_compl.mp hb
  have hb'P : b' ∉ P := Finset.mem_compl.mp hb'
  have hindP : Induces P a a' b b' := Or.inl ⟨ha, ha', hbP, hb'P⟩
  -- value in the first tree
  have h1 : phi A w a a' b b' = 2 * w e := by
    rw [phi_eq]
    rw [Finset.sum_eq_single e]
    · rw [if_pos hindP, if_neg (fun h => not_compat_of_cross hindP h (hcomp e e)), sub_zero]
    · intro f _ hfe
      have hcr : ¬ Induces (A f) a b a' b' := fun h =>
        not_compat_of_cross hindP h (hcomp e f)
      have hin : ¬ Induces (A f) a a' b b' :=
        hwit f (hdist f e hfe).1 (hdist f e hfe).2
      rw [if_neg hin, if_neg hcr, sub_zero]
    · intro h; exact absurd (Finset.mem_univ e) h
  -- the matching split in the second tree induces the same quartet
  have hindP' : Induces (A' e') a a' b b' := by
    rcases he' with h | h
    · rw [h]; exact hindP
    · rw [h, Induces_compl]; exact hindP
  -- every split of the second tree is a split of the first
  have hback := same_splits A' w' A w hw' hw hcomp' hcomp hnt' (fun i j => (hd i j).symm)
  have h2 : phi A' w' a a' b b' = 2 * w' e' := by
    rw [phi_eq]
    rw [Finset.sum_eq_single e']
    · rw [if_pos hindP', if_neg (fun h => not_compat_of_cross hindP' h (hcomp' e' e')),
        sub_zero]
    · intro f _ hfe
      have hcr : ¬ Induces (A' f) a b a' b' := fun h =>
        not_compat_of_cross hindP' h (hcomp' e' f)
      have hin : ¬ Induces (A' f) a a' b b' := by
        intro hf
        obtain ⟨g, hg⟩ := hback f
        have hdf := hdist' f e' hfe
        have hgP : A g ≠ P := by
          intro hgP
          rcases hg with hg | hg
          · rcases he' with h | h
            · exact hdf.1 (by rw [← hg, hgP, h])
            · exact hdf.2 (by rw [← hg, hgP, h, compl_compl])
          · rcases he' with h | h
            · exact hdf.2 (by rw [h, ← hgP, hg, compl_compl])
            · exact hdf.1 (by rw [h, ← hgP, hg, compl_compl])
        have hgPc : A g ≠ Pᶜ := by
          intro hgP
          rcases hg with hg | hg
          · rcases he' with h | h
            · exact hdf.2 (by rw [← hg, hgP, h])
            · exact hdf.1 (by rw [← hg, hgP, h])
          · rcases he' with h | h
            · exact hdf.1 (by rw [h, ← compl_compl (A' f), ← hg, hgP, compl_compl])
            · exact hdf.2 (by rw [h, ← compl_compl (A' f), ← hg, hgP])
        apply hwit g hgP hgPc
        rcases hg with hg | hg
        · rw [hg]; exact hf
        · rw [hg, Induces_compl]; exact hf
      rw [if_neg hin, if_neg hcr, sub_zero]
    · intro h; exact absurd (Finset.mem_univ e') h
  have := phi_congr A w A' w' hd a a' b b'
  linarith

/-! ### From expected distances to path metrics -/

/-- Edge response weights at count `k`. -/
noncomputable def respW (μ : Finset X → ℝ) (A : ι → Finset X) (ℓ : ι → ℝ) (k : ℕ) :
    ι → ℝ := fun e => ℓ e * (sideProb μ (A e) ^ k + sideProb μ (A e)ᶜ ^ k)

theorem expectedDist_eq_metric (μ : Finset X → ℝ) (hμ0 : μ ∅ = 0) (A : ι → Finset X)
    (ℓ : ι → ℝ) (k : ℕ) (hk : 1 ≤ k) (i j : X) :
    expectedDist μ A ℓ k i j = metric A (respW μ A ℓ k) i j := by
  rw [edge_response μ hμ0 A ℓ k hk i j, Finset.sum_filter]
  rfl

/-- **Theorem 2.1(b) and (a).** Two trees (unknown, possibly different presentations), each
with positive lengths and a draw law satisfying Assumption P, whose expected-distance
matrices agree at four distinct counts `k ≥ 1`: they have the same splits, and matching
edges have equal lengths and equal unordered pairs of side probabilities. -/
theorem four_counts_full (μ : Finset X → ℝ) (μ' : Finset X → ℝ) (hμ0 : μ ∅ = 0)
    (hμ0' : μ' ∅ = 0) (A : ι → Finset X) (A' : ι' → Finset X) (ℓ : ι → ℝ) (ℓ' : ι' → ℝ)
    (hℓ : ∀ e, 0 < ℓ e) (hℓ' : ∀ e, 0 < ℓ' e)
    (hnt : ∀ e, (A e).Nonempty ∧ (A e)ᶜ.Nonempty)
    (hnt' : ∀ e, (A' e).Nonempty ∧ (A' e)ᶜ.Nonempty)
    (hdist : ∀ e f, e ≠ f → A e ≠ A f ∧ A e ≠ (A f)ᶜ)
    (hdist' : ∀ e f, e ≠ f → A' e ≠ A' f ∧ A' e ≠ (A' f)ᶜ)
    (hcomp : ∀ e f, Compat (A e) (A f)) (hcomp' : ∀ e f, Compat (A' e) (A' f))
    (hP : ∀ e, 0 < sideProb μ (A e) ∧ 0 < sideProb μ (A e)ᶜ)
    (hP' : ∀ e, 0 < sideProb μ' (A' e) ∧ 0 < sideProb μ' (A' e)ᶜ)
    (k : Fin 4 → ℕ) (hk : Function.Injective k) (hk1 : ∀ m, 1 ≤ k m)
    (hD : ∀ m i j, expectedDist μ A ℓ (k m) i j = expectedDist μ' A' ℓ' (k m) i j) :
    (∀ e', ∃ e, A e = A' e' ∨ A e = (A' e')ᶜ) ∧
    ∀ e, ∃ e', (A' e' = A e ∨ A' e' = (A e)ᶜ) ∧ ℓ e = ℓ' e' ∧
      ({sideProb μ (A e), sideProb μ (A e)ᶜ} : Multiset ℝ) =
        {sideProb μ' (A' e'), sideProb μ' (A' e')ᶜ} := by
  have hW : ∀ m e, 0 < respW μ A ℓ (k m) e := fun m e =>
    mul_pos (hℓ e) (add_pos (pow_pos (hP e).1 _) (pow_pos (hP e).2 _))
  have hW' : ∀ m e, 0 < respW μ' A' ℓ' (k m) e := fun m e =>
    mul_pos (hℓ' e) (add_pos (pow_pos (hP' e).1 _) (pow_pos (hP' e).2 _))
  have hmet : ∀ m i j, metric A (respW μ A ℓ (k m)) i j =
      metric A' (respW μ' A' ℓ' (k m)) i j := fun m i j => by
    rw [← expectedDist_eq_metric μ hμ0 A ℓ (k m) (hk1 m),
      ← expectedDist_eq_metric μ' hμ0' A' ℓ' (k m) (hk1 m)]
    exact hD m i j
  refine ⟨same_splits A' _ A _ (hW' 0) (hW 0) hcomp' hcomp hnt'
    (fun i j => (hmet 0 i j).symm), fun e => ?_⟩
  obtain ⟨e', he'⟩ := same_splits A _ A' _ (hW 0) (hW' 0) hcomp hcomp' hnt (hmet 0) e
  have hwe : ∀ m, respW μ A ℓ (k m) e = respW μ' A' ℓ' (k m) e' := fun m =>
    weight_eq A _ A' _ (hW m) (hW' m) hcomp hcomp' hnt hnt' hdist hdist' (hmet m) e e' he'
  refine ⟨e', he', four_counts_two_point (ℓ e) (ℓ' e') (sideProb μ (A e)) (sideProb μ (A e)ᶜ)
    (sideProb μ' (A' e')) (sideProb μ' (A' e')ᶜ) (hℓ e) (hℓ' e') (hP e).1 (hP e).2
    (hP' e').1 (hP' e').2 (fun m => (k m : ℝ)) (fun m m' h => hk (Nat.cast_injective h)) ?_⟩
  intro m
  simp only [Real.rpow_natCast]
  exact hwe m

end FourCounts
