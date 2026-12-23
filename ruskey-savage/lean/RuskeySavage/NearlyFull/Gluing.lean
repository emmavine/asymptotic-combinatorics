module

public import RuskeySavage.Foundations.Fink.Theorem
public import RuskeySavage.Statement

@[expose] public section

/-!
# Few free edges in one direction, step 1: gluing subcubes

Let `F₀` be a set of edges in which the vertices of `Ω` have degree one and all other vertices have degree
two. Suppose `Ω` is a disjoint union of pieces, and that every piece is a `Patch` (any pairing of its
vertices can be completed by edges of `G` to a connected graph; for subcubes this is Fink's theorem). Then
one can add inside the pieces a perfect matching `R` of `Ω` such that every piece lies in a single component
of `F₀ ∪ R`.

Proof: start from any perfect matching inside the pieces, and treat the pieces one after the other. Remove
the added edges of the piece `A`. Every component then contains an even number of vertices of `A`; pair them
inside the components, and complete this pairing by the property of `A`. No connection is ever lost.
-/

set_option linter.unusedSectionVars false

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage RuskeySavage.Pairing

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- In a graph with degree one on `Ω` and two elsewhere, a union of components contains an even number of
vertices of `Ω`. -/
lemma even_of_closed {F : Finset (Sym2 α)} (hl : IsLoopless F) (Ω : Finset α)
    (h1 : ∀ v ∈ Ω, deg F v = 1) (h2 : ∀ v, v ∉ Ω → deg F v = 2) (W : α → Prop) [DecidablePred W]
    (hW : ∀ e ∈ F, ∀ u ∈ e, W u → ∀ v ∈ e, W v) : Even (Ω.filter W).card := by
  have hK : ∀ x, deg (F.filter fun e => ∀ y ∈ e, W y) x =
      (if W x ∧ x ∈ Ω then 1 else 0) + 2 * (if W x ∧ x ∉ Ω then 1 else 0) := by
    intro x
    by_cases hr : W x
    · have : deg (F.filter fun e => ∀ y ∈ e, W y) x = deg F x :=
        deg_filter_eq _ _ _ fun e he hxe y hy => hW e he x hxe hr y hy
      by_cases hx : x ∈ Ω
      · simp [hr, hx, this, h1 x hx]
      · simp [hr, hx, this, h2 x hx]
    · have : deg (F.filter fun e => ∀ y ∈ e, W y) x = 0 :=
        deg_eq_zero_iff.2 fun e he hxe => hr ((mem_filter.1 he).2 x hxe)
      simp [hr, this]
  have hsum := Components.sum_deg (hl.mono (filter_subset (fun e => ∀ y ∈ e, W y) F))
  rw [sum_congr rfl fun x _ => hK x, sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at hsum
  have hfil : univ.filter (fun x => W x ∧ x ∈ Ω) = Ω.filter W := by
    ext x; simp [and_comm]
  rw [hfil] at hsum
  simp only [Nat.cast_id] at hsum
  exact ⟨(F.filter fun e => ∀ y ∈ e, W y).card - (univ.filter fun x => W x ∧ x ∉ Ω).card, by omega⟩

/-- A perfect matching of `Ω` whose edges stay inside the pieces. -/
def Inside (G : SimpleGraph α) (Ω : Finset α) (pc : α → Finset α) (R : Finset (Sym2 α)) : Prop :=
  IsPerfectMatchingOn G Ω R ∧ ∀ a b, s(a, b) ∈ R → b ∈ pc a

/-- One step: treat the piece `pc x`, keeping all connections. -/
lemma glue_step {F₀ R : Finset (Sym2 α)} (hl : IsLoopless F₀) {Ω : Finset α} {pc : α → Finset α}
    (h1 : ∀ v ∈ Ω, deg F₀ v = 1) (h2 : ∀ v, v ∉ Ω → deg F₀ v = 2)
    (hself : ∀ v ∈ Ω, v ∈ pc v) (hsub : ∀ v ∈ Ω, pc v ⊆ Ω)
    (heq : ∀ v ∈ Ω, ∀ w ∈ pc v, pc w = pc v) (hR : Inside G Ω pc R) {x : α} (hx : x ∈ Ω)
    (hP : Patch G (pc x)) :
    ∃ R', Inside G Ω pc R' ∧ (∀ u v, Reach (F₀ ∪ R) u v → Reach (F₀ ∪ R') u v) ∧
      ∀ u ∈ pc x, ∀ v ∈ pc x, Reach (F₀ ∪ R') u v := by
  classical
  set A := pc x with hA
  have hAΩ : A ⊆ Ω := hsub x hx
  set Ro := R.filter fun e => ∀ v ∈ e, v ∉ A with hRo
  have hends : ∀ a b, s(a, b) ∈ R → (a ∈ A ↔ b ∈ A) := by
    intro a b hab
    have ha : a ∈ Ω := (hR.1.1.1 _ hab).2 a (Sym2.mem_mk_left _ _)
    have hb : b ∈ Ω := (hR.1.1.1 _ hab).2 b (Sym2.mem_mk_right _ _)
    have e1 := heq a ha b (hR.2 a b hab)
    constructor
    · intro h
      have := heq x hx a h
      rw [hA, ← this, ← e1]; exact hself b hb
    · intro h
      have := heq x hx b h
      rw [hA, ← this, e1]; exact hself a ha
  have hRoP : IsPerfectMatchingOn G (Ω \ A) Ro := by
    refine ⟨⟨fun e he => ?_, fun v => (deg_filter_le _ _ v).trans (hR.1.1.2 v)⟩, fun v hv => ?_⟩
    · obtain ⟨he, h⟩ := mem_filter.1 he
      exact ⟨(hR.1.1.1 e he).1, fun v hv => mem_sdiff.2 ⟨(hR.1.1.1 e he).2 v hv, h v hv⟩⟩
    · obtain ⟨hv, hvA⟩ := mem_sdiff.1 hv
      rw [hRo, deg_filter_eq, hR.1.2 v hv]
      intro e he hve w hw
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hve
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hvA
      · exact fun h => hvA ((hends _ _ he).2 h)
  have hequiv : Equivalence (Reach (F₀ ∪ Ro)) :=
    ⟨fun _ => Reachable.refl _, fun h => h.symm', fun h h' => h.trans' h'⟩
  have hclosed : ∀ v, ∀ e ∈ F₀ ∪ Ro, ∀ u ∈ e, Reach (F₀ ∪ Ro) v u → ∀ w ∈ e, Reach (F₀ ∪ Ro) v w := by
    intro v e he u hu hr w hw
    have hl' : IsLoopless (F₀ ∪ Ro) := fun e he => (mem_union.1 he).elim (hl e)
      fun h => not_isDiag_of_edge (hRoP.1.1 e h).1
    exact hr.trans' (reach_of_mem hl' he hu hw)
  have heven : ∀ v ∈ A, Even (A.filter (Reach (F₀ ∪ Ro) v)).card := by
    intro v _
    have e1 := even_of_closed hl Ω h1 h2 (Reach (F₀ ∪ Ro) v)
      fun e he => hclosed v e (mem_union_left _ he)
    have e2 := closed_even hRoP (Reach (F₀ ∪ Ro) v) fun e he => hclosed v e (mem_union_right _ he)
    have e3 : (Ω.filter (Reach (F₀ ∪ Ro) v)).card =
        ((Ω \ A).filter (Reach (F₀ ∪ Ro) v)).card + (A.filter (Reach (F₀ ∪ Ro) v)).card := by
      rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
        sdiff_union_of_subset hAΩ]
    obtain ⟨a, ha⟩ := e1
    obtain ⟨b, hb⟩ := e2
    exact ⟨a - b, by omega⟩
  obtain ⟨B, hB, hBr⟩ := Components.exists_pairing _ hequiv A heven
  obtain ⟨N, hN, hNr⟩ := hP.2 B hB
  have hsubs : F₀ ∪ Ro ⊆ F₀ ∪ (Ro ∪ N) := union_subset_union (Subset.refl _) subset_union_left
  have hBN : ∀ a b, s(a, b) ∈ B ∪ N → Reach (F₀ ∪ (Ro ∪ N)) a b := by
    intro a b he
    rcases mem_union.1 he with h | h
    · exact reach_mono hsubs (hBr _ _ h)
    · exact Components.reach_of_pair_mem (mem_union_right _ (mem_union_right _ h))
  have hAA : ∀ u ∈ A, ∀ v ∈ A, Reach (F₀ ∪ (Ro ∪ N)) u v :=
    fun u hu v hv => Components.reach_transport hBN (hNr u hu v hv)
  refine ⟨Ro ∪ N, ⟨?_, ?_⟩, ?_, hAA⟩
  · have := perfect_union hRoP hN sdiff_disjoint
    rwa [sdiff_union_of_subset hAΩ] at this
  · intro a b he
    rcases mem_union.1 he with h | h
    · exact hR.2 a b (mem_filter.1 h).1
    · have ha := (hN.1.1 _ h).2 a (Sym2.mem_mk_left _ _)
      have hb := (hN.1.1 _ h).2 b (Sym2.mem_mk_right _ _)
      rw [heq x hx a ha]; exact hb
  · intro u v huv
    refine Components.reach_transport (fun a b he => ?_) huv
    rcases mem_union.1 he with h | h
    · exact Components.reach_of_pair_mem (mem_union_left _ h)
    · by_cases ha : a ∈ A
      · exact hAA a ha b ((hends a b h).1 ha)
      · refine Components.reach_of_pair_mem (mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨h, ?_⟩)))
        intro w hw
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact ha
        · exact fun h' => ha ((hends _ _ h).2 h')

/-- **Gluing lemma.** -/
theorem glue {F₀ R₀ : Finset (Sym2 α)} (hl : IsLoopless F₀) {Ω : Finset α} {pc : α → Finset α}
    (h1 : ∀ v ∈ Ω, deg F₀ v = 1) (h2 : ∀ v, v ∉ Ω → deg F₀ v = 2)
    (hself : ∀ v ∈ Ω, v ∈ pc v) (hsub : ∀ v ∈ Ω, pc v ⊆ Ω)
    (heq : ∀ v ∈ Ω, ∀ w ∈ pc v, pc w = pc v) (hR : Inside G Ω pc R₀)
    (hP : ∀ v ∈ Ω, Patch G (pc v)) :
    ∃ R, Inside G Ω pc R ∧ ∀ v ∈ Ω, ∀ w ∈ pc v, Reach (F₀ ∪ R) v w := by
  classical
  suffices h : ∀ S ⊆ Ω, ∃ R, Inside G Ω pc R ∧
      ∀ v ∈ S, ∀ u ∈ pc v, ∀ w ∈ pc v, Reach (F₀ ∪ R) u w by
    obtain ⟨R, h3, h4⟩ := h Ω (Subset.refl _)
    exact ⟨R, h3, fun v hv w hw => h4 v hv v (hself v hv) w hw⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨R₀, hR, fun v hv => absurd hv (notMem_empty v)⟩
  | insert x S hx ih =>
    intro hS
    obtain ⟨R, h3, h4⟩ := ih ((subset_insert _ _).trans hS)
    have hxΩ := hS (mem_insert_self x S)
    obtain ⟨R', h5, h6, h7⟩ := glue_step hl h1 h2 hself hsub heq h3 hxΩ (hP x hxΩ)
    refine ⟨R', h5, fun v hv u hu w hw => ?_⟩
    rcases mem_insert.1 hv with rfl | hv
    · exact h7 u hu w hw
    · exact h6 _ _ (h4 v hv u hu w hw)

end Combined.FewHoles
