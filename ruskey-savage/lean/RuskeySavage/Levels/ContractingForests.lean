module

public import RuskeySavage.Basic.Forests

@[expose] public section

/-!
# Contracting links of a forest of paths

`merge_links`: `J` is a set of pairs of ends of paths of the forest `P`, all in different components. Adding the
edges of `J` gives a forest of paths; the degree goes up by one at the ends used; the components are those of `P`,
joined two by two.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The edges of a set of pairs. -/
def edgesOf (J : Finset (α × α)) : Finset (Sym2 α) := J.image fun p => s(p.1, p.2)

/-- The pairs join ends of paths, all in different components. -/
structure Apart (P : Finset (Sym2 α)) (J : Finset (α × α)) : Prop where
  ends : ∀ p ∈ J, deg P p.1 ≤ 1 ∧ deg P p.2 ≤ 1 ∧ ¬ Reach P p.1 p.2
  diff : ∀ p ∈ J, ∀ p' ∈ J, p ≠ p' → ¬ Reach P p.1 p'.1 ∧ ¬ Reach P p.1 p'.2 ∧
    ¬ Reach P p.2 p'.1 ∧ ¬ Reach P p.2 p'.2

variable {P : Finset (Sym2 α)} {J : Finset (α × α)}

lemma exists_role (other : α → α) (κ : Bool) (v : α) : ∃ b, ForestPieces.HasRole other κ v b := by
  unfold ForestPieces.HasRole ForestPieces.roleOf
  rcases ForestPieces.ea_eb_cases other v with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨κ, by rw [if_pos rfl]; exact h⟩
  · exact ⟨!κ, by rw [if_neg (by cases κ <;> simp)]; exact h⟩

lemma adj_reach {F : Finset (Sym2 α)} {x y : α} (h : s(x, y) ∈ F) : Reach F x y := by
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [edgeGraph, fromEdgeSet_adj]; exact ⟨h, hxy⟩

lemma reach_mono {F F' : Finset (Sym2 α)} (h : F ⊆ F') {x y : α} (hr : Reach F x y) : Reach F' x y :=
  hr.mono (fromEdgeSet_mono (by exact_mod_cast h))

/-- The end `x` of a pair determines the pair and the side. -/
lemma Apart.eq_of (hJ : Apart P J) {p p' : α × α} (hp : p ∈ J) (hp' : p' ∈ J) :
    (Reach P p.1 p'.1 → p = p') ∧ ¬ Reach P p.1 p'.2 ∧ ¬ Reach P p.2 p'.1 ∧ (Reach P p.2 p'.2 → p = p') := by
  by_cases h : p = p'
  · subst h
    exact ⟨fun _ => rfl, (hJ.ends p hp).2.2, fun h => (hJ.ends p hp).2.2 h.symm', fun _ => rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hJ.diff p hp p' hp' h
    exact ⟨fun h => absurd h h1, h2, h3, fun h => absurd h h4⟩

/-- **Contraction of several links.** -/
theorem merge_links (hP : IsLinearForest P) (hJ : Apart P J) :
    IsLinearForest (P ∪ edgesOf J) ∧
      (∀ v, (∀ p ∈ J, v ≠ p.1 ∧ v ≠ p.2) → deg (P ∪ edgesOf J) v = deg P v) ∧
      (∀ p ∈ J, deg (P ∪ edgesOf J) p.1 = deg P p.1 + 1 ∧ deg (P ∪ edgesOf J) p.2 = deg P p.2 + 1) ∧
      ∀ x y, Reach (P ∪ edgesOf J) x y ↔ Reach P x y ∨ ∃ p ∈ J, (Reach P x p.1 ∧ Reach P p.2 y) ∨
        (Reach P x p.2 ∧ Reach P p.1 y) := by
  classical
  obtain ⟨other, ho⟩ := ForestPieces.exists_pieceStr hP
  have hrr : ∀ p ∈ J, 0 < ForestPieces.rr P p.1 ∧ 0 < ForestPieces.rr P p.2 := fun p hp => by
    have := hJ.ends p hp; unfold ForestPieces.rr; omega
  -- orientation and level of the components
  let Φ : α → Bool → Prop := fun v b => ∀ p ∈ J, (Reach P p.1 v → ForestPieces.HasRole other false p.1 b) ∧
    (Reach P p.2 v → ForestPieces.HasRole other true p.2 b)
  have hΦ : ∀ v, ∃ b, Φ v b := by
    intro v
    by_cases h1 : ∃ p ∈ J, Reach P p.1 v
    · obtain ⟨p, hp, hpv⟩ := h1
      obtain ⟨b, hb⟩ := exists_role other false p.1
      refine ⟨b, fun p' hp' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [← (hJ.eq_of hp hp').1 (hpv.trans' h.symm')]; exact hb
      · exact absurd (hpv.trans' h.symm') (hJ.eq_of hp hp').2.1
    · by_cases h2 : ∃ p ∈ J, Reach P p.2 v
      · obtain ⟨p, hp, hpv⟩ := h2
        obtain ⟨b, hb⟩ := exists_role other true p.2
        refine ⟨b, fun p' hp' => ⟨fun h => absurd ⟨p', hp', h⟩ h1, fun h => ?_⟩⟩
        rw [← (hJ.eq_of hp hp').2.2.2 (hpv.trans' h.symm')]; exact hb
      · exact ⟨false, fun p' hp' => ⟨fun h => absurd ⟨p', hp', h⟩ h1, fun h => absurd ⟨p', hp', h⟩ h2⟩⟩
  have hinv : ∀ v w, Reach P v w → Φ v = Φ w := by
    intro v w h
    funext b
    refine propext (forall_congr' fun p => forall_congr' fun _ => and_congr ?_ ?_)
    · exact imp_congr_left ⟨fun h' => h'.trans' h, fun h' => h'.trans' h.symm'⟩
    · exact imp_congr_left ⟨fun h' => h'.trans' h, fun h' => h'.trans' h.symm'⟩
  let o : α → Bool := fun v => if Φ v true then true else false
  have hoΦ : ∀ v, Φ v (o v) := by
    intro v
    obtain ⟨b, hb⟩ := hΦ v
    simp only [o]
    split_ifs with h
    · exact h
    · cases b
      · exact hb
      · exact absurd hb h
  let lev : α → ℤ := fun v => if ∃ p ∈ J, Reach P p.2 v then 1 else 0
  have key := ForestPieces.joins_linForest hP ho o (fun v hv =>
      if_congr (iff_of_eq (congrFun (hinv v (other v) (ho.reach v hv)) true)).symm rfl rfl) lev (fun v hv => by
      have h : (∃ p ∈ J, Reach P p.2 (other v)) ↔ ∃ p ∈ J, Reach P p.2 v :=
        ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.trans' (ho.reach v hv).symm'⟩, fun ⟨p, hp, h⟩ =>
          ⟨p, hp, h.trans' (ho.reach v hv)⟩⟩
      simp only [lev, h]) J
    (fun p hp => ⟨(hrr p hp).1, (hoΦ p.1 p hp).1 (Reachable.refl _), (hrr p hp).2,
      (hoΦ p.2 p hp).2 (Reachable.refl _)⟩)
    (fun p hp => by
      have h1 : ¬ ∃ p' ∈ J, Reach P p'.2 p.1 := fun ⟨p', hp', h⟩ => (hJ.eq_of hp' hp).2.2.1 h
      have h2 : ∃ p' ∈ J, Reach P p'.2 p.2 := ⟨p, hp, Reachable.refl _⟩
      simp only [lev, if_neg h1, if_pos h2]; norm_num)
    (fun p hp p' hp' h => (hJ.eq_of hp hp').1 (by rw [h]; exact Reachable.refl _))
    (fun p hp p' hp' h => (hJ.eq_of hp hp').2.2.2 (by rw [h]; exact Reachable.refl _))
  refine ⟨key.1, fun v hv => ?_, fun p hp => ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h := key.2 v
    rw [filter_eq_empty_iff.2 fun p hp h => (hv p hp).1 h.symm,
      filter_eq_empty_iff.2 fun p hp h => (hv p hp).2 h.symm] at h
    simpa [edgesOf] using h
  · have h1 := key.2 p.1
    have h2 := key.2 p.2
    have e1 : J.filter (fun p' => p'.1 = p.1) = {p} := by
      ext p'; rw [mem_filter, mem_singleton]
      exact ⟨fun h => (hJ.eq_of h.1 hp).1 (by rw [h.2]; exact Reachable.refl _), fun h => by rw [h]; exact ⟨hp, rfl⟩⟩
    have e2 : J.filter (fun p' => p'.2 = p.1) = ∅ := filter_eq_empty_iff.2 fun p' hp' h =>
      (hJ.eq_of hp' hp).2.2.1 (by rw [h]; exact Reachable.refl _)
    have e3 : J.filter (fun p' => p'.1 = p.2) = ∅ := filter_eq_empty_iff.2 fun p' hp' h =>
      (hJ.eq_of hp' hp).2.1 (by rw [h]; exact Reachable.refl _)
    have e4 : J.filter (fun p' => p'.2 = p.2) = {p} := by
      ext p'; rw [mem_filter, mem_singleton]
      exact ⟨fun h => (hJ.eq_of h.1 hp).2.2.2 (by rw [h.2]; exact Reachable.refl _),
        fun h => by rw [h]; exact ⟨hp, rfl⟩⟩
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    exact ⟨by simpa [edgesOf] using h1, by simpa [edgesOf] using h2⟩
  · -- one follows the walk from `x`
    obtain ⟨w⟩ := h
    have hstep : ∀ y z, (Reach P x y ∨ ∃ p ∈ J, (Reach P x p.1 ∧ Reach P p.2 y) ∨
        (Reach P x p.2 ∧ Reach P p.1 y)) → s(y, z) ∈ P ∪ edgesOf J →
        (Reach P x z ∨ ∃ p ∈ J, (Reach P x p.1 ∧ Reach P p.2 z) ∨ (Reach P x p.2 ∧ Reach P p.1 z)) := by
      intro y z h he
      rcases mem_union.1 he with he | he
      · have hyz := adj_reach he
        rcases h with h | ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl (h.trans' hyz)
        · exact Or.inr ⟨p, hp, Or.inl ⟨h1, h2.trans' hyz⟩⟩
        · exact Or.inr ⟨p, hp, Or.inr ⟨h1, h2.trans' hyz⟩⟩
      · obtain ⟨p, hp, hpe⟩ := mem_image.1 he
        rcases Sym2.eq_iff.1 hpe with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rcases h with h | ⟨p', hp', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inr ⟨p, hp, Or.inl ⟨by rw [h3]; exact h, by rw [h4]; exact Reachable.refl _⟩⟩
          · rw [← h3] at h2; exact absurd h2 (hJ.eq_of hp' hp).2.2.1
          · rw [← h3] at h2
            have := (hJ.eq_of hp' hp).1 h2; subst this
            left; rw [← h4]; exact h1
        · rcases h with h | ⟨p', hp', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Or.inr ⟨p, hp, Or.inr ⟨by rw [h4]; exact h, by rw [h3]; exact Reachable.refl _⟩⟩
          · rw [← h4] at h2
            have := (hJ.eq_of hp' hp).2.2.2 h2; subst this
            left; rw [← h3]; exact h1
          · rw [← h4] at h2; exact absurd h2 (hJ.eq_of hp' hp).2.1
    -- induction from the end of the walk
    have hall : ∀ (u v : α) (w : (edgeGraph (P ∪ edgesOf J)).Walk u v),
        (Reach P x u ∨ ∃ p ∈ J, (Reach P x p.1 ∧ Reach P p.2 u) ∨ (Reach P x p.2 ∧ Reach P p.1 u)) →
        (Reach P x v ∨ ∃ p ∈ J, (Reach P x p.1 ∧ Reach P p.2 v) ∨ (Reach P x p.2 ∧ Reach P p.1 v)) := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons u z v h w ih =>
        intro hu
        rw [edgeGraph, fromEdgeSet_adj] at h
        exact ih (hstep u z hu (by exact_mod_cast h.1))
    exact hall x y w (Or.inl (Reachable.refl _))
  · have hmono : ∀ {x y}, Reach P x y → Reach (P ∪ edgesOf J) x y := reach_mono subset_union_left
    rcases h with h | ⟨p, hp, h⟩
    · exact hmono h
    · have hpe : Reach (P ∪ edgesOf J) p.1 p.2 :=
        adj_reach (mem_union_right _ (mem_image_of_mem _ hp))
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hmono h1).trans' (hpe.trans' (hmono h2))
      · exact (hmono h1).trans' (hpe.symm'.trans' (hmono h2))

end Combined.Lev
