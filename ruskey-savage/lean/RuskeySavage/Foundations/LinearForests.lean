module

public import RuskeySavage.Foundations.Definitions
public import RuskeySavage.Foundations.EdgeSets

@[expose] public section

/-!
# Ends of the paths of a linear forest
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace RuskeySavage
namespace ForestPieces

open Finset SimpleGraph

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of edges missing at `v`. -/
def rr (H : Finset (Sym2 α)) (v : α) : ℕ := 2 - deg H v

/-- `other` exchanges the two ends of every path of the linear forest `H`. -/
structure PieceStr (H : Finset (Sym2 α)) (other : α → α) : Prop where
  end_other : ∀ v, 0 < rr H v → 0 < rr H (other v)
  invol : ∀ v, 0 < rr H v → other (other v) = v
  fixed_iff : ∀ v, 0 < rr H v → (other v = v ↔ rr H v = 2)
  reach : ∀ v, 0 < rr H v → Reach H v (other v)
  uniq : ∀ u v, 0 < rr H u → 0 < rr H v → Reach H u v → u = v ∨ u = other v

lemma sum_deg_eq {F : Finset (Sym2 α)} (hF : IsLoopless F) : ∑ y, deg F y = 2 * F.card := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h => hF _ he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rw [← card_filter]
    have : univ.filter (fun y => y ∈ s(a, b)) = {a, b} := by
      ext y; simp [Sym2.mem_iff]
    rw [this, card_pair hab]
    norm_num

/-- A forest has at most `|V| - 1` edges. -/
lemma forest_bound {F : Finset (Sym2 α)} (hl : IsLoopless F) (hF : IsAcyc F) (hne : F.Nonempty) :
    F.card + 1 ≤ (verts F).card := by
  induction F using Finset.strongInduction with
  | H F ih =>
    obtain ⟨v, hv⟩ := hF F subset_rfl hne
    obtain ⟨e, he⟩ := card_eq_one.1 hv
    have hmem : e ∈ F.filter (fun e => v ∈ e) := by rw [he]; exact mem_singleton_self e
    have heF : e ∈ F := (mem_filter.1 hmem).1
    have hve : v ∈ e := (mem_filter.1 hmem).2
    have hdeg' : deg (F.erase e) v = 0 := by
      rw [deg_eq_zero_iff]
      intro e' he' hv'
      have : e' ∈ F.filter (fun e => v ∈ e) := mem_filter.2 ⟨(mem_erase.1 he').2, hv'⟩
      rw [he, mem_singleton] at this
      exact (mem_erase.1 he').1 this
    have hsub : verts (F.erase e) ⊆ (verts F).erase v := by
      intro y hy
      simp only [verts, mem_filter, mem_univ, true_and] at hy
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl; omega
      · simp only [verts, mem_filter, mem_univ, true_and]
        exact lt_of_lt_of_le hy (deg_le_of_subset (erase_subset _ _) y)
    have hvF : v ∈ verts F := by
      simp only [verts, mem_filter, mem_univ, true_and]; rw [hv]; norm_num
    have hcF : (F.erase e).card + 1 = F.card := card_erase_add_one heF
    rcases (F.erase e).eq_empty_or_nonempty with h0 | h0
    · have hF1 : F = {e} := by
        have := card_erase_add_one heF
        rw [h0, card_empty] at this
        exact (card_eq_one.1 this.symm).elim fun a ha => by rw [ha]; rw [ha] at heF; simp_all
      subst hF1
      induction e using Sym2.ind with
      | h a b =>
        have hab : a ≠ b := fun h => hl _ (mem_singleton_self _) (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
        have : verts ({s(a, b)} : Finset (Sym2 α)) = {a, b} := by
          ext y
          simp only [verts, mem_filter, mem_univ, true_and, deg_pos_iff, mem_singleton,
            exists_eq_left, Sym2.mem_iff, mem_insert]
        rw [this, card_pair hab, card_singleton]
    · have h1 := ih (F.erase e) (erase_ssubset heF) (hl.mono (erase_subset _ _))
        (hF.mono (erase_subset _ _)) h0
      have h2 := card_le_card hsub
      rw [card_erase_of_mem hvF] at h2
      have h3 : 1 ≤ (verts F).card := card_pos.2 ⟨v, hvF⟩
      omega

lemma reach_isolated {H : Finset (Sym2 α)} {x y : α} (hx : deg H x = 0) (h : Reach H x y) :
    x = y := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    rw [edgeGraph, SimpleGraph.fromEdgeSet_adj] at hadj
    rw [deg_eq_zero_iff] at hx
    exact absurd (Sym2.mem_mk_left _ _) (hx _ hadj.1)

open Classical in
/-- A connected set of edges on `m` vertices has at least `m - 1` elements. -/
lemma conn_bound (H : Finset (Sym2 α)) (x : α) :
    (univ.filter (fun y => Reach H x y)).card ≤
      (H.filter (fun e => ∀ y ∈ e, Reach H x y)).card + 1 := by
  classical
  set G := edgeGraph H
  set c := G.connectedComponentMk x
  have hc := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hK : Nat.card c = (univ.filter (fun y => Reach H x y)).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro y
    simp only [mem_filter, mem_univ, true_and]
    change G.connectedComponentMk y = c ↔ _
    rw [ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hE : Nat.card c.toSimpleGraph.edgeSet ≤
      (H.filter (fun e => ∀ y ∈ e, Reach H x y)).card := by
    rw [← Nat.card_eq_finsetCard]
    have hmem : ∀ y : c, Reach H x (y : α) := by
      intro y
      have : G.connectedComponentMk (y : α) = c := y.2
      rw [ConnectedComponent.eq] at this
      exact this.symm
    refine Nat.card_le_card_of_injective
      (fun e => ⟨Sym2.map Subtype.val e.1, ?_⟩) ?_
    · obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet, ConnectedComponent.toSimpleGraph, SimpleGraph.induce_adj] at he
        change (SimpleGraph.fromEdgeSet (H : Set (Sym2 α))).Adj _ _ at he
        rw [SimpleGraph.fromEdgeSet_adj] at he
        simp only [Sym2.map_mk, mem_filter]
        refine ⟨he.1, ?_⟩
        intro y hy
        rcases Sym2.mem_iff.1 hy with rfl | rfl
        · exact hmem a
        · exact hmem b
    · intro e1 e2 h
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  omega

open Classical in
lemma comp_sum {H : Finset (Sym2 α)} (hH : IsLinearForest H) (x : α) :
    ∑ y ∈ univ.filter (fun y => Reach H x y), rr H y = 2 := by
  set K := univ.filter (fun y => Reach H x y) with hK
  set EK := H.filter (fun e => ∀ y ∈ e, Reach H x y) with hEK
  have hxK : x ∈ K := by
    simp only [hK, mem_filter, mem_univ, true_and]; exact Reachable.refl _
  have hdegK : ∀ y ∈ K, deg H y = deg EK y := by
    intro y hy
    simp only [hK, mem_filter, mem_univ, true_and] at hy
    symm
    apply deg_filter_eq
    intro e he hye z hz
    exact hy.trans' (reach_of_mem hH.1 he hye hz)
  have hdeg0 : ∀ y ∉ K, deg EK y = 0 := by
    intro y hy
    rw [deg_eq_zero_iff]
    intro e he hye
    exact hy (by simp only [hK, mem_filter, mem_univ, true_and]; exact (mem_filter.1 he).2 y hye)
  have hsumdeg : ∑ y ∈ K, deg H y = 2 * EK.card := by
    rw [← sum_deg_eq (hH.1.mono (filter_subset _ _))]
    rw [← sum_subset (subset_univ K)]
    · exact sum_congr rfl hdegK
    · intro y _ hy; exact hdeg0 y hy
  have hcard : K.card = EK.card + 1 := by
    have hcb : K.card ≤ EK.card + 1 := conn_bound H x
    refine le_antisymm hcb ?_
    rcases EK.eq_empty_or_nonempty with h0 | h0
    · rw [h0, card_empty]; exact card_pos.2 ⟨x, hxK⟩
    · have h1 := forest_bound (hH.1.mono (filter_subset _ _)) (hH.2.2.mono (filter_subset _ _)) h0
      have h2 : verts EK ⊆ K := by
        intro y hy
        simp only [verts, mem_filter, mem_univ, true_and] at hy
        obtain ⟨e, he, hye⟩ := deg_pos_iff.1 hy
        simp only [hK, mem_filter, mem_univ, true_and]
        exact (mem_filter.1 he).2 y hye
      exact h1.trans (card_le_card h2)
  have hle : ∀ y, deg H y ≤ 2 := hH.2.1
  have h2 : ∑ y ∈ K, (rr H y + deg H y) = 2 * K.card := by
    rw [card_eq_sum_ones, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold rr; have := hle y; omega
  rw [sum_add_distrib, hsumdeg, hcard] at h2
  omega

/-- The ends of the paths of a linear forest can be exchanged. -/
theorem exists_pieceStr {H : Finset (Sym2 α)} (hH : IsLinearForest H) :
    ∃ other, PieceStr H other := by
  classical
  have hrr2 : ∀ v, rr H v ≤ 2 := fun v => by unfold rr; omega
  have hsum : ∀ x (T : Finset α), (∀ y ∈ T, Reach H x y) → ∑ y ∈ T, rr H y ≤ 2 := by
    intro x T hT
    rw [← comp_sum hH x]
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy; simp only [mem_filter, mem_univ, true_and]; exact hT y hy
    · intros; exact Nat.zero_le _
  have U1 : ∀ u v w, 0 < rr H u → 0 < rr H v → 0 < rr H w → Reach H u v → Reach H u w →
      u ≠ v → u ≠ w → v ≠ w → False := by
    intro u v w hu hv hw huv huw h1 h2 h3
    have := hsum u {u, v, w} (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact huv
      · exact huw)
    rw [sum_insert (by simp [h1, h2]), sum_pair h3] at this
    omega
  have U2 : ∀ v w, rr H v = 2 → 0 < rr H w → Reach H v w → v ≠ w → False := by
    intro v w hv hw hvw hne
    have := hsum v {v, w} (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Reachable.refl _
      · exact hvw)
    rw [sum_pair hne] at this
    omega
  have U3 : ∀ v, rr H v = 1 → ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w := by
    intro v hv
    by_contra hno
    push Not at hno
    have h := comp_sum hH v
    have : ∑ y ∈ univ.filter (fun y => Reach H v y), rr H y = rr H v := by
      apply sum_eq_single_of_mem v (by simp only [mem_filter, mem_univ, true_and]; exact Reachable.refl _)
      intro y hy hyv
      simp only [mem_filter, mem_univ, true_and] at hy
      by_contra hne
      exact (hno y hyv (Nat.pos_of_ne_zero hne)) hy
    omega
  let other : α → α := fun v =>
    if h : ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w then Classical.choose h else v
  have hspec : ∀ v (h : ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w),
      other v ≠ v ∧ 0 < rr H (other v) ∧ Reach H v (other v) := by
    intro v h
    simp only [other, dif_pos h]
    exact Classical.choose_spec h
  have hnot : ∀ v, ¬ (∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w) → other v = v := by
    intro v h; simp only [other, dif_neg h]
  refine ⟨other, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w
    · exact (hspec v h).2.1
    · rw [hnot v h]; exact hv
  · intro v hv
    by_cases h : ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w
    · obtain ⟨h1, h2, h3⟩ := hspec v h
      have h' : ∃ w', w' ≠ other v ∧ 0 < rr H w' ∧ Reach H (other v) w' :=
        ⟨v, h1.symm, hv, h3.symm'⟩
      obtain ⟨g1, g2, g3⟩ := hspec (other v) h'
      by_contra hne
      exact U1 v (other v) (other (other v)) hv h2 g2 h3 (h3.trans' g3) h1.symm
        (Ne.symm hne) (Ne.symm g1)
    · rw [hnot v h, hnot v h]
  · intro v hv
    constructor
    · intro heq
      have h : ¬ ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w := fun h => (hspec v h).1 heq
      by_contra h2
      have : rr H v = 1 := by have := hrr2 v; omega
      exact h (U3 v this)
    · intro h2
      apply hnot
      rintro ⟨w, hw1, hw2, hw3⟩
      exact U2 v w h2 hw2 hw3 (Ne.symm hw1)
  · intro v hv
    by_cases h : ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w
    · exact (hspec v h).2.2
    · rw [hnot v h]; exact Reachable.refl _
  · intro u v hu hv huv
    by_cases heq : u = v
    · left; exact heq
    right
    have h : ∃ w, w ≠ v ∧ 0 < rr H w ∧ Reach H v w := ⟨u, heq, hu, huv.symm'⟩
    obtain ⟨h1, h2, h3⟩ := hspec v h
    by_contra hne
    exact U1 v (other v) u hv h2 hu h3 huv.symm' (Ne.symm h1) (Ne.symm heq) (fun h => hne h.symm)

def pc (other : α → α) (v : α) : Sym2 α := s(v, other v)

noncomputable def ea (other : α → α) (v : α) : α := (Quot.out (pc other v)).1

noncomputable def eb (other : α → α) (v : α) : α := (Quot.out (pc other v)).2

noncomputable def rep (H : Finset (Sym2 α)) (other : α → α) (v : α) : α :=
  if 0 < rr H v then ea other v else v

noncomputable def roleOf (other : α → α) (κ : Bool) (v : α) (o : Bool) : α :=
  if κ = o then ea other v else eb other v

/-- The end `v` has the role `o` (entry or exit). -/
def HasRole (other : α → α) (κ : Bool) (v : α) (o : Bool) : Prop := roleOf other κ v o = v

noncomputable instance (other : α → α) (κ : Bool) (v : α) (o : Bool) :
    Decidable (HasRole other κ v o) :=
  inferInstanceAs (Decidable (_ = _))

section PartB

variable {H : Finset (Sym2 α)} {other : α → α}

lemma rr_le_two (H : Finset (Sym2 α)) (v : α) : rr H v ≤ 2 := by unfold rr; omega

lemma ea_eb_cases (other : α → α) (v : α) :
    (ea other v = v ∧ eb other v = other v) ∨ (ea other v = other v ∧ eb other v = v) := by
  have h : s(ea other v, eb other v) = s(v, other v) := Quot.out_eq (pc other v)
  exact Sym2.eq_iff.1 h

lemma pc_other (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) :
    pc other (other v) = pc other v := by
  unfold pc; rw [hP.invol v hv]; exact Sym2.eq_swap

lemma ea_other (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) :
    ea other (other v) = ea other v := by
  unfold ea; rw [pc_other hP hv]

lemma eb_other (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) :
    eb other (other v) = eb other v := by
  unfold eb; rw [pc_other hP hv]

lemma roleOf_other (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) (κ o : Bool) :
    roleOf other κ (other v) o = roleOf other κ v o := by
  unfold roleOf; rw [ea_other hP hv, eb_other hP hv]

lemma rep_end {v : α} (hv : 0 < rr H v) : rep H other v = ea other v := if_pos hv

lemma rep_other (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) :
    rep H other (other v) = rep H other v := by
  rw [rep_end hv, rep_end (hP.end_other v hv), ea_other hP hv]

lemma same_piece (hP : PieceStr H other) {u v : α} (hu : 0 < rr H u) (hv : 0 < rr H v)
    (h : Reach H u v) : rep H other u = rep H other v ∧
      ∀ κ o, roleOf other κ u o = roleOf other κ v o := by
  rcases hP.uniq u v hu hv h with rfl | rfl
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rep_other hP hv, fun κ o => roleOf_other hP hv κ o⟩

lemma hasRole_unique (hP : PieceStr H other) {u v : α} (hu : 0 < rr H u) (hv : 0 < rr H v)
    (h : Reach H u v) {κ o : Bool} (h1 : HasRole other κ u o) (h2 : HasRole other κ v o) :
    u = v := by
  unfold HasRole at h1 h2
  rw [← h1, ← h2]
  exact (same_piece hP hu hv h).2 κ o

lemma cnt_ea_eb (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) :
    (if ea other v = v then 1 else 0) + (if eb other v = v then 1 else 0) = rr H v := by
  have hfix := hP.fixed_iff v hv
  have h2 := rr_le_two H v
  rcases ea_eb_cases other v with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
  · rw [h1, h1', if_pos rfl]
    by_cases hov : other v = v
    · rw [if_pos hov]; have := hfix.1 hov; omega
    · rw [if_neg hov]; have : rr H v ≠ 2 := fun h => hov (hfix.2 h); omega
  · rw [h1, h1', if_pos rfl]
    by_cases hov : other v = v
    · rw [if_pos hov]; have := hfix.1 hov; omega
    · rw [if_neg hov]; have : rr H v ≠ 2 := fun h => hov (hfix.2 h); omega

lemma roleOf_cases (other : α → α) (v : α) (o : Bool) :
    (roleOf other false v o = ea other v ∧ roleOf other true v o = eb other v) ∨
      (roleOf other false v o = eb other v ∧ roleOf other true v o = ea other v) := by
  cases o <;> simp [roleOf]

lemma ite_one_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℕ) else 0) = if q then 1 else 0 := by
  by_cases hq : q
  · rw [if_pos (h.2 hq), if_pos hq]
  · rw [if_neg (mt h.1 hq), if_neg hq]

lemma role_count (hP : PieceStr H other) {v : α} (hv : 0 < rr H v) (o : Bool) :
    (if HasRole other false v o then 1 else 0) + (if HasRole other true v o then 1 else 0) =
      rr H v := by
  rcases roleOf_cases other v o with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_one_congr (show HasRole other false v o ↔ ea other v = v by rw [HasRole, h1]),
      ite_one_congr (show HasRole other true v o ↔ eb other v = v by rw [HasRole, h2])]
    exact cnt_ea_eb hP hv
  · rw [ite_one_congr (show HasRole other false v o ↔ eb other v = v by rw [HasRole, h1]),
      ite_one_congr (show HasRole other true v o ↔ ea other v = v by rw [HasRole, h2]), add_comm]
    exact cnt_ea_eb hP hv

end PartB

/-- Joining the paths of a linear forest along links that never close a cycle gives a linear forest. -/
theorem joins_linForest {H : Finset (Sym2 α)} {other : α → α} (hH : IsLinearForest H)
    (hP : PieceStr H other) (o : α → Bool) (ho : ∀ v, 0 < rr H v → o (other v) = o v)
    (lev : α → ℤ) (hlev : ∀ v, 0 < rr H v → lev (other v) = lev v) (J : Finset (α × α))
    (hJ1 : ∀ p ∈ J, 0 < rr H p.1 ∧ HasRole other false p.1 (o p.1) ∧ 0 < rr H p.2 ∧
      HasRole other true p.2 (o p.2))
    (hJlev : ∀ p ∈ J, lev p.1 < lev p.2)
    (hJfst : ∀ p ∈ J, ∀ p' ∈ J, p.1 = p'.1 → p = p')
    (hJsnd : ∀ p ∈ J, ∀ p' ∈ J, p.2 = p'.2 → p = p') :
    IsLinearForest (H ∪ J.image (fun p => s(p.1, p.2))) ∧
      ∀ v, deg (H ∪ J.image (fun p => s(p.1, p.2))) v =
        deg H v + (J.filter (fun p => p.1 = v)).card + (J.filter (fun p => p.2 = v)).card := by
  classical
  set Z := J.image (fun p => s(p.1, p.2)) with hZ
  have hlevR : ∀ u v, 0 < rr H u → 0 < rr H v → Reach H u v → lev u = lev v := by
    intro u v hu hv h
    rcases hP.uniq u v hu hv h with rfl | rfl
    · rfl
    · exact hlev v hv
  have hoR : ∀ u v, 0 < rr H u → 0 < rr H v → Reach H u v → o u = o v := by
    intro u v hu hv h
    rcases hP.uniq u v hu hv h with rfl | rfl
    · rfl
    · exact ho v hv
  have hne : ∀ p ∈ J, p.1 ≠ p.2 := fun p hp h => by
    have := hJlev p hp; rw [h] at this; exact lt_irrefl _ this
  have hinj : ∀ p ∈ J, ∀ p' ∈ J, s(p.1, p.2) = s(p'.1, p'.2) → p = p' := by
    intro p hp p' hp' h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have a := hJlev p hp
      have b := hJlev p' hp'
      rw [h1, h2] at a
      linarith
  have hdisj : Disjoint H Z := by
    rw [Finset.disjoint_left]
    intro e heH heZ
    obtain ⟨p, hp, rfl⟩ := mem_image.1 heZ
    have hr := reach_of_mem hH.1 heH (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    obtain ⟨h1, -, h3, -⟩ := hJ1 p hp
    have e1 := hlevR p.1 p.2 h1 h3 hr
    have e2 := hJlev p hp
    omega
  have hdegZ : ∀ v, deg Z v =
      (J.filter (fun p => p.1 = v)).card + (J.filter (fun p => p.2 = v)).card := by
    intro v
    unfold deg
    rw [hZ, filter_image, card_image_of_injOn]
    · rw [← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_filter, mem_union, Sym2.mem_iff]
        constructor
        · rintro ⟨hp, h | h⟩
          · exact Or.inl ⟨hp, h.symm⟩
          · exact Or.inr ⟨hp, h.symm⟩
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
          · exact ⟨hp, Or.inl h.symm⟩
          · exact ⟨hp, Or.inr h.symm⟩
      · rw [disjoint_filter]
        intro p hp h1 h2
        exact hne p hp (h1.trans h2.symm)
    · intro p hp p' hp' h
      exact hinj p (mem_filter.1 hp).1 p' (mem_filter.1 hp').1 h
  have hdeg : ∀ v, deg (H ∪ Z) v =
      deg H v + (J.filter (fun p => p.1 = v)).card + (J.filter (fun p => p.2 = v)).card := by
    intro v
    rw [deg_union_of_disjoint hdisj, hdegZ, add_assoc]
  have hc1 : ∀ v, (J.filter (fun p => p.1 = v)).card ≤
      if 0 < rr H v ∧ HasRole other false v (o v) then 1 else 0 := by
    intro v
    split_ifs with h
    · rw [card_le_one]
      intro p hp p' hp'
      rw [mem_filter] at hp hp'
      exact hJfst p hp.1 p' hp'.1 (hp.2.trans hp'.2.symm)
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hp hpv
      obtain ⟨h1, h2, -, -⟩ := hJ1 p hp
      rw [hpv] at h1 h2
      exact h ⟨h1, h2⟩
  have hc2 : ∀ v, (J.filter (fun p => p.2 = v)).card ≤
      if 0 < rr H v ∧ HasRole other true v (o v) then 1 else 0 := by
    intro v
    split_ifs with h
    · rw [card_le_one]
      intro p hp p' hp'
      rw [mem_filter] at hp hp'
      exact hJsnd p hp.1 p' hp'.1 (hp.2.trans hp'.2.symm)
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hp hpv
      obtain ⟨-, -, h1, h2⟩ := hJ1 p hp
      rw [hpv] at h1 h2
      exact h ⟨h1, h2⟩
  have hdeg2 : ∀ v, deg (H ∪ Z) v ≤ 2 := by
    intro v
    rw [hdeg]
    have a1 := hc1 v
    have a2 := hc2 v
    have hHv := hH.2.1 v
    by_cases hv : 0 < rr H v
    · have hrc := role_count hP hv (o v)
      have : rr H v = 2 - deg H v := rfl
      simp only [hv, true_and] at a1 a2
      omega
    · simp only [hv, false_and, ite_false] at a1 a2
      omega
  have hloop : IsLoopless (H ∪ Z) := by
    intro e he
    rcases mem_union.1 he with h | h
    · exact hH.1 e h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      rw [Sym2.mk_isDiag_iff]
      exact hne p hp
  have hacyc : IsAcyc (H ∪ Z) := by
    intro T hT hTne
    by_cases hTZ : ∀ e ∈ T, e ∉ Z
    · have hTH : T ⊆ H := fun e he => by
        rcases mem_union.1 (hT he) with h | h
        · exact h
        · exact absurd h (hTZ e he)
      exact hH.2.2 T hTH hTne
    push Not at hTZ
    set JS := J.filter (fun p => s(p.1, p.2) ∈ T) with hJS
    have hJSne : JS.Nonempty := by
      obtain ⟨e, heT, heZ⟩ := hTZ
      obtain ⟨p, hp, rfl⟩ := mem_image.1 heZ
      exact ⟨p, mem_filter.2 ⟨hp, heT⟩⟩
    obtain ⟨p0, hp0, hmax⟩ := JS.exists_max_image (fun p => lev p.2) hJSne
    have hp0J : p0 ∈ J := (mem_filter.1 hp0).1
    have hp0T : s(p0.1, p0.2) ∈ T := (mem_filter.1 hp0).2
    obtain ⟨hx0e, hx0r, hy0e, hy0r⟩ := hJ1 p0 hp0J
    have claimA : ∀ p ∈ JS, (Reach H p0.2 p.1 ∨ Reach H p0.2 p.2) → p = p0 := by
      intro p hp hr
      have hpJ := (mem_filter.1 hp).1
      obtain ⟨h1e, h1r, h2e, h2r⟩ := hJ1 p hpJ
      rcases hr with hr | hr
      · exfalso
        have a := hlevR p0.2 p.1 hy0e h1e hr
        have b := hmax p hp
        have c := hJlev p hpJ
        omega
      · have hpo : o p.2 = o p0.2 := (hoR p0.2 p.2 hy0e h2e hr).symm
        rw [hpo] at h2r
        have : p.2 = p0.2 := hasRole_unique hP h2e hy0e hr.symm' h2r hy0r
        exact hJsnd p hpJ p0 hp0J this
    have hx0K : ¬ Reach H p0.2 p0.1 := by
      intro hr
      have a := hlevR p0.2 p0.1 hy0e hx0e hr
      have b := hJlev p0 hp0J
      omega
    set TH := T.filter (fun e => e ∈ H ∧ ∀ y ∈ e, Reach H p0.2 y) with hTH
    have hTedge : ∀ w, Reach H p0.2 w → ∀ e ∈ T, w ∈ e → e ∈ TH ∨ e = s(p0.1, p0.2) := by
      intro w hw e he hwe
      rcases mem_union.1 (hT he) with heH | heZ
      · left
        exact mem_filter.2 ⟨he, heH, fun y hy => hw.trans' (reach_of_mem hH.1 heH hwe hy)⟩
      · right
        obtain ⟨p, hp, rfl⟩ := mem_image.1 heZ
        have hpJS : p ∈ JS := mem_filter.2 ⟨hp, he⟩
        have : p = p0 := claimA p hpJS (by
          rcases Sym2.mem_iff.1 hwe with h | h
          · left; rw [← h]; exact hw
          · right; rw [← h]; exact hw)
        rw [this]
    rcases TH.eq_empty_or_nonempty with h0 | h0
    · refine ⟨p0.2, ?_⟩
      unfold deg
      rw [card_eq_one]
      refine ⟨s(p0.1, p0.2), ?_⟩
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨he, hy⟩
        rcases hTedge p0.2 (Reachable.refl _) e he hy with h | h
        · rw [h0] at h; exact absurd h (Finset.notMem_empty e)
        · exact h
      · rintro rfl; exact ⟨hp0T, Sym2.mem_mk_right _ _⟩
    · obtain ⟨w1, w2, hw12, hw1, hw2⟩ :=
        two_leaves hH.1 hH.2.2 TH (fun e he => (mem_filter.1 he).2.1) h0
      have key : ∀ w, deg TH w = 1 → w ≠ p0.2 → deg T w = 1 := by
        intro w hw hwy
        obtain ⟨e, he, hwe⟩ := deg_pos_iff.1 (by omega : 0 < deg TH w)
        have hwK : Reach H p0.2 w := (mem_filter.1 he).2.2 w hwe
        rw [← hw, hTH]
        symm
        apply deg_filter_eq
        intro e' he' hwe'
        rcases hTedge w hwK e' he' hwe' with h | h
        · exact (mem_filter.1 h).2
        · exfalso
          rw [h] at hwe'
          rcases Sym2.mem_iff.1 hwe' with h' | h'
          · rw [h'] at hwK; exact hx0K hwK
          · exact hwy h'
      by_cases h1 : w1 = p0.2
      · exact ⟨w2, key w2 hw2 (fun h => hw12 (h1.trans h.symm))⟩
      · exact ⟨w1, key w1 hw1 h1⟩
  exact ⟨⟨hloop, hdeg2, hacyc⟩, hdeg⟩

end Generic

end ForestPieces

end RuskeySavage
