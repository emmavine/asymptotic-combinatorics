module

public import Resolutions.Install.Main

/-!
# The resources which remain after the random sets and the installed sets
-/

@[expose] public section

namespace Resolutions.Cor

open Finset Inst
open scoped Classical

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]

/-- What is used about the sets `P i`. -/
structure Base (K : ℕ) (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W)) :
    Prop where
  set : Setting K V E U
  val : d.Valid V E U
  blocks : ∀ i, P i ⊆ E \ d.E₀
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  zero : ∀ i v, v ∈ U i ∨ v ∈ d.R i → deg (P i) v = 0
  two : ∀ i, ∀ v ∈ d.T i, deg (P i) v = 2
  one : ∀ i v, v ∉ d.T i → deg (P i) v ≤ 1

variable (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) (d : Draw W ι) (P : ι → Finset (Finset W))

def COk (e : Finset W) : Prop := e ∉ d.E₀ ∧ ∀ i, e ∉ P i

def POk (i : ι) (v : W) : Prop := (v ∈ V ∧ v ∉ U i) ∧ v ∉ d.R i ∧ deg (P i) v = 0

/-- The remaining resources. -/
noncomputable def RS : Finset (Res E ι) := univ.filter fun u => Sum.elim (fun e => COk d P e.1) (fun p => POk V U d P p.1 p.2) u

variable {V E U d P} {K : ℕ}

theorem mem_inl {e : {e // e ∈ E}} : (.inl e : Res E ι) ∈ RS V E U d P ↔ COk d P e.1 := by simp [RS]

theorem mem_inr {i : ι} {v : W} : (.inr (i, v) : Res E ι) ∈ RS V E U d P ↔ POk V U d P i v := by simp [RS]

/-- Counting blocks of `E`. -/
theorem sub_card (p : Finset W → Prop) [DecidablePred fun e : {e // e ∈ E} => p e.1] [DecidablePred p] : (univ.filter fun e : {e // e ∈ E} => p e.1).card = (E.filter p).card := by
  refine card_bij (fun e _ => e.1) (fun e he => mem_filter.2 ⟨e.2, (mem_filter.1 he).2⟩) (fun a _ b _ h => Subtype.ext h) fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  exact ⟨⟨e, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩

omit [AddCommGroup W] [Fintype W] in
theorem deg_sdiff {Q Q' : Finset (Finset W)} (h : Q ⊆ Q') (v : W) : deg (Q' \ Q) v + deg Q v = deg Q' v := by
  rw [← deg_union sdiff_disjoint, sdiff_union_of_subset h]

omit [AddCommGroup W] [Fintype W] in
theorem deg_biUnion {Q : ι → Finset (Finset W)} (h : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (v : W) :
    deg (univ.biUnion Q) v = ∑ i, deg (Q i) v := by
  simp only [deg_eq]
  exact sum_biUnion fun i _ j _ ne => h i j ne

variable (B : Base K V E U d P)
include B

theorem used_sub : d.E₀ ∪ univ.biUnion P ⊆ E :=
  union_subset B.val.blocks (biUnion_subset.2 fun i _ => (B.blocks i).trans sdiff_subset)

theorem deg_used (v : W) : deg (d.E₀ ∪ univ.biUnion P) v = deg d.E₀ v + ∑ i, deg (P i) v := by
  have h1 : Disjoint d.E₀ (univ.biUnion P) := by
    refine disjoint_left.2 fun e h h' => ?_
    obtain ⟨i, _, h'⟩ := mem_biUnion.1 h'
    exact (mem_sdiff.1 (B.blocks i h')).2 h
  rw [deg_union h1, deg_biUnion B.disj]

omit B in
theorem cok_iff {e : Finset W} : COk d P e ↔ e ∉ d.E₀ ∪ univ.biUnion P := by simp [COk]

/-- The remaining blocks which contain a point. -/
theorem count_cells (v : W) :
    (univ.filter fun e : {e // e ∈ E} => v ∈ e.1 ∧ (.inl e : Res E ι) ∈ RS V E U d P).card + (deg d.E₀ v + ∑ i, deg (P i) v) = deg E v := by
  rw [← deg_used B, ← deg_sdiff (used_sub B) v]
  congr 1
  simp only [mem_inl]
  rw [sub_card (E := E) fun e => v ∈ e ∧ COk d P e]
  unfold deg
  congr 1
  ext e
  rw [mem_filter, mem_filter, mem_sdiff, cok_iff]
  tauto

theorem R_out {i : ι} {v : W} (h : v ∈ d.R i) : v ∈ V ∧ v ∉ U i := mem_sdiff.1 (B.val.R_sub i h)
theorem T_out {i : ι} {v : W} (h : v ∈ d.T i) : v ∈ V ∧ v ∉ U i := mem_sdiff.1 (B.val.T_sub i h)

/-- The blocks of `P i` consist of points of `V`. -/
theorem P_V {i : ι} {v : W} (h : v ∉ V) : deg (P i) v = 0 := by
  by_contra q
  obtain ⟨e, he, hv⟩ := deg_ne.1 q
  exact h ((B.set.sys.triple e (mem_sdiff.1 (B.blocks i he)).1).1 hv)

theorem pair_eq (i : ι) {v : W} (hv : v ∈ V) : (if POk V U d P i v then 1 else 0) + (if v ∈ U i then 1 else 0) +
    (if v ∈ d.R i then 1 else 0) + deg (P i) v = 1 + if v ∈ d.T i then 1 else 0 := by
  by_cases u : v ∈ U i
  · have r : v ∉ d.R i := fun h => (R_out B h).2 u
    have t : v ∉ d.T i := fun h => (T_out B h).2 u
    rw [if_neg fun h => h.1.2 u, if_pos u, if_neg r, if_neg t, B.zero i v (.inl u)]
  · by_cases r : v ∈ d.R i
    · have t : v ∉ d.T i := fun h => disjoint_left.1 (B.val.disj i) r h
      rw [if_neg fun h => h.2.1 r, if_neg u, if_pos r, if_neg t, B.zero i v (.inr r)]
    · by_cases t : v ∈ d.T i
      · have h2 := B.two i v t
        rw [if_neg fun h => by have := h.2.2; omega, if_neg u, if_neg r, if_pos t, h2]
      · have h1 := B.one i v t
        by_cases z : deg (P i) v = 0
        · rw [if_pos ⟨⟨hv, u⟩, r, z⟩, if_neg u, if_neg r, if_neg t, z]
        · rw [if_neg fun h => z h.2.2, if_neg u, if_neg r, if_neg t]; omega

/-- The remaining indices for a point. -/
theorem count_indices {v : W} (hv : v ∈ V) :
    (univ.filter fun i : ι => (.inr (i, v) : Res E ι) ∈ RS V E U d P).card + (univ.filter fun i => v ∈ U i).card +
      (univ.filter fun i => v ∈ d.R i).card + ∑ i, deg (P i) v = Fintype.card ι + (univ.filter fun i => v ∈ d.T i).card := by
  simp only [mem_inr, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun i _ => pair_eq B i hv, sum_add_distrib, sum_const,
    card_univ]
  simp

end Resolutions.Cor
