module

public import RuskeySavage.Grid.Extremes.Basic

@[expose] public section

/-!
# The lemma on extreme ranks: the local argument

`extreme_end`: suppose that from every covered end `b` (of the "odd" class `¬ E`) of an edge of `G` one can
reach a next edge of `G`, at a vertex `c` of the class `E`, without going down in rank, and keeping the rank
only through level prescriptions. Then an end of the odd class that has maximal rank is a hole. Two steps
suffice. It is used with `(E, r) = (even, k)` for the maximum and `(odd, -k)` for the minimum.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Extremes

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} (X : Ctx n)

/-- The step from an end of an edge of `G` to the next edge of `G`. -/
def Step (E : V n → Prop) (r : V n → ℝ) (P : V n → Prop) : Prop :=
  ∀ b, ¬ E b → P b → deg X.G b ≠ 0 → b ∉ holes X.M →
    ∃ c, E c ∧ P c ∧ deg X.G c ≠ 0 ∧ r b ≤ r c ∧
      (r c = r b → b ∈ levelEnds X.M X.k ∧ c ∈ levelEnds X.M X.k)

lemma extreme_end (E : V n → Prop) (r : V n → ℝ) (P : V n → Prop)
    (hpar : ∀ x y, s(x, y) ∈ X.G → (E x ↔ ¬ E y))
    (heq : ∀ x y, s(x, y) ∈ X.G → r x = r y)
    (hclos : ∀ x y, s(x, y) ∈ X.G → P x → P y)
    (hstep : Step X E r P)
    {b : V n} (hodd : ¬ E b) (hb : P b) (hbG : deg X.G b ≠ 0)
    (hmax : ∀ x, P x → deg X.G x ≠ 0 → r x ≤ r b) : b ∈ holes X.M := by
  by_contra hcov
  obtain ⟨c, hcE, hcP, hcG, hle, heqc⟩ := hstep b hodd hb hbG hcov
  have hrc : r c = r b := le_antisymm (hmax c hcP hcG) hle
  have hclev := (heqc hrc).2
  obtain ⟨d, hcd⟩ := X.exists_G hcG
  have hdc : s(d, c) ∈ X.G := by rwa [Sym2.eq_swap]
  have hdE : ¬ E d := (hpar c d hcd).1 hcE
  have hdP : P d := hclos c d hcd hcP
  have hrd : r d = r b := (heq d c hdc).trans hrc
  obtain ⟨hdlev, hdcov⟩ := X.G_level hcd hclev
  obtain ⟨e, _, heP, heG, hle', heqe⟩ := hstep d hdE hdP (X.deg_G_ne hdc) hdcov
  have hre : r e = r d := le_antisymm (hrd ▸ hmax e heP heG) hle'
  exact hdlev (heqe hre).1

/-- The class of the odd vertices for the minimum: a step for `(odd, -k)` read on `k`. -/
lemma step_neg {P : V n → Prop}
    (h : ∀ a, IsEvenV a → P a → deg X.G a ≠ 0 → a ∉ holes X.M →
      ∃ c, ¬ IsEvenV c ∧ P c ∧ deg X.G c ≠ 0 ∧ X.k c ≤ X.k a ∧
        (X.k c = X.k a → a ∈ levelEnds X.M X.k ∧ c ∈ levelEnds X.M X.k)) :
    Step X (fun v => ¬ IsEvenV v) (fun v => -X.k v) P := by
  intro a ha hP hG hcov
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h a (not_not.1 ha) hP hG hcov
  exact ⟨c, h1, h2, h3, neg_le_neg h4, fun e => h5 (neg_inj.1 e)⟩

/-- Maximum: an odd end of maximal rank is a hole. -/
lemma max_hole {u b : V n}
    (hstep : Step X IsEvenV X.k (Reach X.F u))
    (hodd : ¬ IsEvenV b) (hb : Reach X.F u b) (hbG : deg X.G b ≠ 0)
    (hmax : ∀ x, Reach X.F u x → deg X.G x ≠ 0 → X.k x ≤ X.k b) : b ∈ holes X.M :=
  extreme_end X IsEvenV X.k (Reach X.F u) (fun _ _ h => X.G_parity h) (fun _ _ h => X.G_rank h)
    (fun _ _ h hx => X.reach_G hx h) hstep hodd hb hbG hmax

/-- Minimum: an even end of minimal rank is a hole. -/
lemma min_hole {u a : V n}
    (hstep : Step X (fun v => ¬ IsEvenV v) (fun v => -X.k v) (Reach X.F u))
    (heven : IsEvenV a) (ha : Reach X.F u a) (haG : deg X.G a ≠ 0)
    (hmin : ∀ x, Reach X.F u x → deg X.G x ≠ 0 → X.k a ≤ X.k x) : a ∈ holes X.M :=
  extreme_end X (fun v => ¬ IsEvenV v) (fun v => -X.k v) (Reach X.F u)
    (fun _ _ h => not_congr (X.G_parity h)) (fun _ _ h => congrArg Neg.neg (X.G_rank h))
    (fun _ _ h hx => X.reach_G hx h) hstep (not_not_intro heven) ha haG
    (fun x hx hG => neg_le_neg (hmin x hx hG))

/-! ## From vertices to edges -/

/-- An edge of the component: its two ends, ordered by parity, are in the component. -/
lemma ends_of_inComp {u : V n} {g : Sym2 (V n)} (hg : g ∈ X.G) (hu : InComp X.F u g) :
    ∃ a b, g = s(a, b) ∧ IsEvenV a ∧ ¬ IsEvenV b ∧ Reach X.F u a ∧ Reach X.F u b := by
  obtain ⟨v, hv, hr⟩ := hu
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  have hw := X.reach_G hr hg
  have hp := X.G_parity hg
  by_cases he : IsEvenV v
  · exact ⟨v, w, rfl, he, hp.1 he, hr, hw⟩
  · have hew : IsEvenV w := by tauto
    exact ⟨w, v, Sym2.eq_swap, hew, he, hw, hr⟩

lemma inComp_of_reach {u x y : V n} (hx : Reach X.F u x) : InComp X.F u s(x, y) :=
  ⟨x, Sym2.mem_mk_left x y, hx⟩

lemma top_max {u : V n} {g : Sym2 (V n)} (hg : TopEdge X.F X.G X.k u g) {w x : V n}
    (hw : w ∈ g) (hx : Reach X.F u x) (hG : deg X.G x ≠ 0) : X.k x ≤ X.k w := by
  obtain ⟨y, hy⟩ := X.exists_G hG
  exact hg.2.2 _ hy (inComp_of_reach X hx) w hw x (Sym2.mem_mk_left x y)

lemma bottom_min {u : V n} {g : Sym2 (V n)} (hg : BottomEdge X.F X.G X.k u g) {w x : V n}
    (hw : w ∈ g) (hx : Reach X.F u x) (hG : deg X.G x ≠ 0) : X.k w ≤ X.k x := by
  obtain ⟨y, hy⟩ := X.exists_G hG
  exact hg.2.2 _ hy (inComp_of_reach X hx) w hw x (Sym2.mem_mk_left x y)

/-- A top edge touches an odd hole. -/
lemma top_hole {u : V n} (hstep : Step X IsEvenV X.k (Reach X.F u)) {g : Sym2 (V n)}
    (hg : TopEdge X.F X.G X.k u g) :
    ∃ h ∈ g, ¬ IsEvenV h ∧ h ∈ holes X.M ∧ Reach X.F u h ∧ deg X.G h ≠ 0 := by
  obtain ⟨a, b, rfl, _, hb, _, hrb⟩ := ends_of_inComp X hg.1 hg.2.1
  have hG : deg X.G b ≠ 0 := X.deg_G_ne (y := a) (by rw [Sym2.eq_swap]; exact hg.1)
  exact ⟨b, Sym2.mem_mk_right a b, hb,
    max_hole X hstep hb hrb hG fun x hx h => top_max X hg (Sym2.mem_mk_right a b) hx h, hrb, hG⟩

/-- A bottom edge touches an even hole. -/
lemma bottom_hole {u : V n}
    (hstep : Step X (fun v => ¬ IsEvenV v) (fun v => -X.k v) (Reach X.F u)) {g : Sym2 (V n)}
    (hg : BottomEdge X.F X.G X.k u g) :
    ∃ h ∈ g, IsEvenV h ∧ h ∈ holes X.M ∧ Reach X.F u h ∧ deg X.G h ≠ 0 := by
  obtain ⟨a, b, rfl, ha, _, hra, _⟩ := ends_of_inComp X hg.1 hg.2.1
  have hG : deg X.G a ≠ 0 := X.deg_G_ne hg.1
  exact ⟨a, Sym2.mem_mk_left a b, ha,
    min_hole X hstep ha hra hG fun x hx h => bottom_min X hg (Sym2.mem_mk_left a b) hx h, hra, hG⟩

end Combined.Extremes
