module

public import Resolutions.Steps
public import Groups.Install.Tools

/-!
# Tools for the installation: blocks and points

The greedy choice with conflicts and loads is `Groups.Inst.greedy_choice`.
-/

@[expose] public section

namespace Resolutions.Inst

open Finset

variable {W : Type} [DecidableEq W]

/-- What is used about the blocks: three points; two points determine the block. -/
structure Geo (E : Finset (Finset W)) : Prop where
  three : ∀ t ∈ E, t.card = 3
  lin : ∀ t ∈ E, ∀ t' ∈ E, ∀ x y, x ≠ y → x ∈ t → y ∈ t → x ∈ t' → y ∈ t' → t = t'

theorem geo_of [AddCommGroup W] {E : Finset (Finset W)} (h : ∀ t ∈ E, t.card = 3 ∧ ∑ x ∈ t, x = 0) : Geo E where
  three t ht := (h t ht).1
  lin := by
    have key : ∀ t ∈ E, ∀ x y, x ≠ y → x ∈ t → y ∈ t → t = {x, y, -(x + y)} := by
      intro t ht x y ne hx hy
      obtain ⟨h3, h0⟩ := h t ht
      have h1 : (t.erase x).erase y = {-(x + y)} := by
        have hy' : y ∈ t.erase x := mem_erase.2 ⟨ne.symm, hy⟩
        have c : ((t.erase x).erase y).card = 1 := by rw [card_erase_of_mem hy', card_erase_of_mem hx, h3]
        obtain ⟨z, hz⟩ := card_eq_one.1 c
        have s : x + (y + z) = 0 := by
          rw [← h0, ← add_sum_erase t _ hx, ← add_sum_erase _ _ hy', hz, sum_singleton]
        rw [hz, eq_neg_of_add_eq_zero_right (by rw [← s]; abel : x + y + z = 0)]
      rw [← insert_erase hx, ← insert_erase (mem_erase.2 ⟨ne.symm, hy⟩), h1]
    intro t ht t' ht' x y ne h1 h2 h3 h4
    rw [key t ht x y ne h1 h2, key t' ht' x y ne h3 h4]

theorem deg_eq (Q : Finset (Finset W)) (v : W) : deg Q v = ∑ e ∈ Q, if v ∈ e then 1 else 0 := by
  unfold deg; rw [card_filter]

theorem deg_ne {Q : Finset (Finset W)} {v : W} : deg Q v ≠ 0 ↔ ∃ e ∈ Q, v ∈ e := by
  unfold deg
  rw [← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨e, he⟩; exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  · rintro ⟨e, he, h⟩; exact ⟨e, mem_filter.2 ⟨he, h⟩⟩

theorem deg_union {Q Q' : Finset (Finset W)} (h : Disjoint Q Q') (v : W) : deg (Q ∪ Q') v = deg Q v + deg Q' v := by
  rw [deg_eq, deg_eq, deg_eq, sum_union h]

theorem deg_mono {Q Q' : Finset (Finset W)} (h : Q ⊆ Q') (v : W) : deg Q v ≤ deg Q' v :=
  card_le_card (filter_subset_filter _ h)

theorem deg_single {e : Finset W} {v : W} : deg {e} v ≠ 0 ↔ v ∈ e := by
  rw [deg_ne]; exact ⟨fun ⟨x, hx, h⟩ => by rwa [mem_singleton.1 hx] at h, fun h => ⟨e, mem_singleton_self _, h⟩⟩

/-- Two blocks of a matching with a common point are equal. -/
theorem matching_eq {Q : Finset (Finset W)} (h : Matching Q) {e e' : Finset W} (he : e ∈ Q) (he' : e' ∈ Q) {v : W} (h1 : v ∈ e)
    (h2 : v ∈ e') : e = e' :=
  card_le_one.1 (h v) e (mem_filter.2 ⟨he, h1⟩) e' (mem_filter.2 ⟨he', h2⟩)

/-- `v` is a point of `e` different from `x`. -/
def Oth (e : Finset W) (x v : W) : Prop := v ≠ x ∧ v ∈ e

variable {E : Finset (Finset W)} (G : Geo E)
include G

theorem card_oth [Fintype W] [∀ e : Finset W, ∀ x : W, DecidablePred (Oth e x)] {e : Finset W} (he : e ∈ E) {x : W} (h : x ∈ e) :
    (univ.filter fun v => Oth e x v).card = 2 := by
  have : (univ.filter fun v => Oth e x v) = e.erase x := by
    ext v
    rw [mem_filter]
    exact ⟨fun h => mem_erase.2 h.2, fun h => ⟨mem_univ _, mem_erase.1 h⟩⟩
  rw [this, card_erase_of_mem h, G.three e he]

/-- The blocks through `x` which contain another point of `V`. -/
theorem card_through (x : W) (V : Finset W) : (E.filter fun e => x ∈ e ∧ ∃ v ∈ V, v ≠ x ∧ v ∈ e).card ≤ V.card := by
  classical
  have : (E.filter fun e => x ∈ e ∧ ∃ v ∈ V, v ≠ x ∧ v ∈ e) ⊆ V.biUnion fun v => E.filter fun e => x ∈ e ∧ v ≠ x ∧ v ∈ e := by
    intro e he
    obtain ⟨h0, h1, v, h2, h3⟩ := mem_filter.1 he
    exact mem_biUnion.2 ⟨v, h2, mem_filter.2 ⟨h0, h1, h3⟩⟩
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 1 fun v _ => ?_).trans (by rw [mul_one]))
  refine card_le_one.2 fun e he e' he' => ?_
  obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 he
  obtain ⟨h0', h1', -, h3'⟩ := mem_filter.1 he'
  exact G.lin e h0 e' h0' v x h2 h3 h1 h3' h1'

end Resolutions.Inst
