module

public import Duplex.Exchange.Objects

@[expose] public section

/-!
# The demands of a centre, and the centres which are kept

`request f` is the list of demands of the centre `f`, with the collection of each of them.
`Good f` contains the ten properties which hold for all but few centres.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

noncomputable section

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ} {B : Table V Cell n} {E : Exps} {S : Selection B E}
  {G : Type} [AddCommGroup G] (g : Grid S G)

theorem rev_ne (k : Fin 2) : k ≠ k.rev := by fin_cases k <;> simp

/-- The cells touch the centre at two distinct letters. -/
def Table.Hit (B : Table V Cell n) (f e e' : Cell) : Prop :=
  ∃ x ∈ B.A e, ∃ y ∈ B.A e', x ≠ y ∧ x ∈ B.A f ∧ y ∈ B.A f

namespace Selection
variable (S)

/-- The cells which were removed. -/
def lost : Finset Cell := (range (S.m + 1)).biUnion S.cand

/-- The cells which were removed one by one. -/
def single : Finset Cell := (range (S.m + 1)).biUnion S.R

/-- The place of the mark `v` which contains the central letter of the `k`-th other type. -/
def spot (f : Cell) (v : V) (k : Fin 2) : Option Cell := S.plc v (B.lab f ((B.ty v).succAbove k))

/-- The place where a cell is. -/
def slot (f q : Cell) : Option (V × Fin 2) :=
  if h : ∃ p : V × Fin 2, S.spot f p.1 p.2 = some q then some h.choose else none

/-- The collection of a cell: its support is at the other central letter. -/
def coll (f q : Cell) : Option (V × Fin 3) :=
  (S.slot f q).map fun p => (B.lab f ((B.ty p.1).succAbove p.2.rev), B.ty p.1)

end Selection

namespace Grid

def request (f : Cell) (kept : Finset Cell) : Request V Cell where
  O := {e | e ∉ S.dom S.m ∧ ¬ Disjoint (B.A e) (B.A f)}
  init := {e | (e ∉ S.dom S.m ∧ ¬ Disjoint (B.A e) (B.A f)) ∧ ¬ Disjoint (B.A e) (S.X 0)}
  free := {e | (e ∉ S.dom S.m ∧ ¬ Disjoint (B.A e) (B.A f)) ∧ Disjoint (B.A e) S.marks}
  kept := kept
  odd := {e | ∃ v k, S.spot f v k = some e ∧ e ∈ g.exc v (S.lev e)}
  rare := {e | g.Rare (S.coll f e) (S.lev e) e}
  place := S.spot f
  lev := S.lev
  pivot e := g.piv (S.coll f e) (S.lev e) e
  ent e := g.ent (S.coll f e) (S.lev e)
  side e _ := ((S.slot f e).elim 0 Prod.snd).rev

/-- The cells without mark of pivot `u`. -/
def pivots (u : V) : Finset Cell := {q | ∃ i ≤ S.m, q ∈ S.free i ∧ g.piv none i q = some u}

/-- **The properties of a centre which is kept.** -/
structure Good (f : Cell) : Prop where
  mem : f ∈ S.F
  central : Disjoint (B.A f) S.marks
  one_mark : ∀ e, ¬ Disjoint (B.A e) (B.A f) → #(B.A e ∩ S.marks) ≤ 1
  count : ∀ i ≤ S.m, (#{e ∈ S.cand i | Disjoint (B.A e) (S.X 0) ∧ ¬ Disjoint (B.A f) (B.A e)} : ℝ) ≤
    n ^ᵣ (E.s i + 2 * E.b)
  partner : ∀ v ∉ S.X 0, ∀ i ≤ S.m, ∀ i' ≤ i, ∀ e ∈ g.exc v i, ∀ e' ∈ S.role v i', ¬ B.Hit f e e'
  defect_free : ∀ i ≤ S.m, ∀ e ∈ g.defect none i, Disjoint (B.A e) (B.A f)
  defect_role : ∀ y ∈ B.A f, ∀ r, ∀ i ≤ S.m, ∀ e ∈ g.defect (some (y, r)) i, ∀ x ∈ B.A e, x ∈ B.A f → x = y
  apart : ∀ u ∉ S.marks, ∀ e ∈ S.lost, ∀ e' ∈ S.lost, u ∈ B.A e → u ∈ B.A e' → ¬ Disjoint (B.A e) S.marks →
    ¬ B.Hit f e e'
  dup : (#{v | v ∉ S.Xs ∧ ∃ e ∈ S.single, ∃ e' ∈ S.single, v ∈ B.A e ∧ v ∈ B.A e' ∧ B.Hit f e e'} : ℝ) ≤
    n ^ᵣ (E.s S.m - E.b / 2)
  double : (#{u | ∃ e ∈ g.pivots u, ∃ e' ∈ g.pivots u, B.Hit f e e'} : ℝ) ≤ n ^ᵣ (E.s₀ / 2)
  charge : ∑ e ∈ S.lost with ¬ Disjoint (B.A f) (B.A e), ∑ v ∈ B.A e, g.c v ≤ n ^ᵣ (-E.b / 2)

end Grid

namespace Selection
variable {f e : Cell} {v : V} {k : Fin 2}

theorem ty_spot : B.ty v ≠ B.ty (B.lab f ((B.ty v).succAbove k)) := by
  rw [B.ty_lab]
  exact (Fin.succAbove_ne _ _).symm

theorem spot_some (h : S.spot f v k = some e) : v ∈ S.marks ∧ v ∉ S.X 0 ∧ e ∉ S.dom S.m ∧ v ∈ B.A e ∧
    B.lab f ((B.ty v).succAbove k) ∈ B.A e := by
  obtain ⟨h1, h2, h3, rfl⟩ := plc_some h
  exact ⟨h1, h2, h3, B.join_left _ _ ty_spot, B.join_right _ _ ty_spot⟩

theorem spot_touch (h : S.spot f v k = some e) : ¬ Disjoint (B.A e) (B.A f) :=
  not_disjoint_iff.mpr ⟨_, (spot_some h).2.2.2.2, B.lab_mem _ _⟩

/-- A removed cell which contains the mark `v` and a central letter of another type is a place. -/
theorem spot_eq (hv : v ∈ S.marks) (hv' : v ∉ S.X 0) (he : e ∉ S.dom S.m) (h1 : v ∈ B.A e)
    (h2 : B.lab f ((B.ty v).succAbove k) ∈ B.A e) : S.spot f v k = some e := by
  have h3 := B.eq_join h1 h2 ty_spot
  unfold spot plc
  rw [← h3, if_pos ⟨hv, hv', he⟩]

end Selection

namespace Grid.Good
variable {g} {f e : Cell} {v v' : V} {k k' : Fin 2} (hf : g.Good f)
include hf

theorem cand (h1 : ¬ Disjoint (B.A e) (B.A f)) (h2 : e ∉ S.dom S.m) : S.lev e ≤ S.m ∧ e ∈ S.cand (S.lev e) :=
  Selection.demand hf.mem h1 h2

theorem lost (h1 : ¬ Disjoint (B.A e) (B.A f)) (h2 : e ∉ S.dom S.m) : e ∈ S.lost :=
  mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (hf.cand h1 h2).1), (hf.cand h1 h2).2⟩

theorem not_mark {x : V} (hx : x ∈ B.A f) : x ∉ S.marks := disjoint_left.mp hf.central hx

theorem inter_eq (h1 : ¬ Disjoint (B.A e) (B.A f)) (hv : v ∈ B.A e) (hv' : v ∈ S.marks) : B.A e ∩ S.marks = {v} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, hv'⟩))
    ((hf.one_mark e h1).trans (card_singleton v).ge)).symm

theorem spot_role (h : S.spot f v k = some e) : S.lev e ≤ S.m ∧ e ∈ S.role v (S.lev e) := by
  obtain ⟨h1, -, h3, h4, -⟩ := Selection.spot_some h
  have h5 := hf.cand (Selection.spot_touch h) h3
  exact ⟨h5.1, Selection.mem_role.mpr ⟨h5.2, hf.inter_eq (Selection.spot_touch h) h4 h1⟩⟩

/-- A cell with a mark and a central letter meets the centre only once. -/
theorem touch_once {x y : V} (hv : v ∈ S.marks) (hve : v ∈ B.A e) (hx : x ∈ B.A e) (hy : y ∈ B.A e) (hx' : x ∈ B.A f)
    (hy' : y ∈ B.A f) : x = y := by
  by_contra hne
  obtain rfl := B.linear _ _ x y hne hx hy hx' hy'
  exact hf.not_mark hve hv

theorem spot_inj (h : S.spot f v k = some e) (h' : S.spot f v' k' = some e) : v = v' ∧ k = k' := by
  obtain ⟨h1, -, -, h4, h5⟩ := Selection.spot_some h
  obtain ⟨h1', -, -, h4', h5'⟩ := Selection.spot_some h'
  have h6 := hf.inter_eq (Selection.spot_touch h) h4 h1
  have hv : v = v' := (mem_singleton.mp (h6 ▸ mem_inter.mpr ⟨h4', h1'⟩)).symm
  subst hv
  refine ⟨rfl, ?_⟩
  have h7 := congrArg B.ty (hf.touch_once h1 h4 h5 h5' (B.lab_mem _ _) (B.lab_mem _ _))
  rw [B.ty_lab, B.ty_lab] at h7
  exact Fin.succAbove_right_injective h7

theorem slot_eq (h : S.spot f v k = some e) : S.slot f e = some (v, k) := by
  have h1 : ∃ p : V × Fin 2, S.spot f p.1 p.2 = some e := ⟨(v, k), h⟩
  rw [Selection.slot, dif_pos h1]
  have h2 := hf.spot_inj h1.choose_spec h
  exact congrArg some (Prod.ext h2.1 h2.2)

theorem slot_free (h : Disjoint (B.A e) S.marks) : S.slot f e = none := by
  refine dif_neg ?_
  rintro ⟨p, hp⟩
  obtain ⟨h1, -, -, h4, -⟩ := Selection.spot_some hp
  exact disjoint_left.mp h h4 h1

/-- Two removed cells at the two places of a role hit the centre at distinct letters. -/
theorem hit_spot (h : S.spot f v k = some e) {e' : Cell} (h' : S.spot f v k' = some e') (hk : k ≠ k') : B.Hit f e e' :=
  ⟨_, (Selection.spot_some h).2.2.2.2, _, (Selection.spot_some h').2.2.2.2, fun h3 => hk (by
    have := congrArg B.ty h3
    rw [B.ty_lab, B.ty_lab] at this
    exact Fin.succAbove_right_injective this), B.lab_mem _ _, B.lab_mem _ _⟩

/-- **Partner of an exception:** it is empty, or normal and of a later layer. -/
theorem later (h : S.spot f v k = some e) (ho : e ∈ g.exc v (S.lev e)) {e' : Cell} (h' : S.spot f v k.rev = some e') :
    S.lev e < S.lev e' ∧ e' ∉ g.exc v (S.lev e') := by
  have hv := (Selection.spot_some h).2.1
  have hk := rev_ne k
  have h1 := hf.spot_role h
  have h2 := hf.spot_role h'
  have h3 : S.lev e < S.lev e' := by
    by_contra! hc
    exact hf.partner v hv _ h1.1 _ hc e ho e' h2.2 (hf.hit_spot h h' hk)
  exact ⟨h3, fun h4 => hf.partner v hv _ h2.1 _ h3.le e' h4 e h1.2 (hf.hit_spot h' h hk.symm)⟩

/-- **A demand is an entry of its collection.** -/
theorem odd_ent (h : S.spot f v k = some e) (ho : e ∈ g.exc v (S.lev e)) :
    S.coll f e = some (B.lab f ((B.ty v).succAbove k.rev), B.ty v) ∧ e ∈ g.ent (S.coll f e) (S.lev e) := by
  have h1 : S.coll f e = some (B.lab f ((B.ty v).succAbove k.rev), B.ty v) := by
    rw [Selection.coll, hf.slot_eq h]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  refine mem_filter.mpr ⟨mem_univ _, v, (Selection.spot_some h).2.1, rfl, ?_, ho, fun e' he' => ?_⟩
  · rw [B.ty_lab]
    exact (Fin.succAbove_ne _ _).symm
  · have h2 := hf.later h ho he'
    exact ⟨_, (hf.spot_role he').1, h2.1, (hf.spot_role he').2, h2.2⟩

theorem coll_free (h : Disjoint (B.A e) S.marks) : S.coll f e = none := by
  rw [Selection.coll, hf.slot_free h]
  rfl

/-- The type of the marks of the collection of an exception, and the place which each entry uses. -/
theorem side_eq (h : S.spot f v k = some e) (kept : Finset Cell) (w : V) : (g.request f kept).side e w = k.rev := by
  show ((S.slot f e).elim 0 Prod.snd).rev = k.rev
  rw [hf.slot_eq h]
  rfl

/-- The value of an entry, for the demand and for its collection. -/
theorem val_eq (kept : Finset Cell) {q : Cell} (hq : q ∈ (g.request f kept).need) (he : e ∈ g.ent (S.coll f q) (S.lev q)) :
    (g.request f kept).val g.site q e = g.val (S.coll f q) e := by
  rcases mem_union.mp hq with hq | hq
  · have h1 := hf.coll_free (mem_filter.mp hq).2.2
    rw [h1] at he ⊢
    have h2 : B.A e ∩ S.marks = ∅ := disjoint_iff_inter_eq_empty.mp (Selection.mem_free.mp he).2
    show g.site.sig e - ∑ v ∈ B.A e ∩ S.marks, _ = g.site.sig e
    rw [h2, sum_empty, sub_zero]
  · obtain ⟨-, v, k, h1, h2⟩ := mem_filter.mp hq
    have h3 := (hf.odd_ent h1 h2).1
    rw [h3] at he ⊢
    show g.site.sig e - ∑ w ∈ B.A e ∩ S.marks, _ = g.site.sig e - _
    congr 1
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨-, v', -, h4, -, h5, -⟩ := mem_filter.mp he
    have h6 : w = v' := mem_singleton.mp ((Selection.mem_role.mp (exc_sub h5)).2 ▸ hw)
    rw [hf.side_eq h1 kept w]
    show g.site.osig (S.spot f w k.rev) = _
    rw [Selection.spot, h6, h4]

end Grid.Good

end

end Duplex.Exchange
