module

public import Duplex.Dense.Basic

@[expose] public section

/-!
# Equal arcs of the circle, and boxes of a product

The circle is divided into `N` equal half open arcs, numbered by the integers modulo `N`. A translate of an arc meets at most two arcs,
and the points at distance a little more than one arc are in four arcs. A box of `H × (Fin d → ℝ/ℤ)` has an exact first component and
one arc for each angle. The origins of the boxes form a subgroup.
-/

namespace Duplex.Signature
open Finset Duplex.Dense

noncomputable section

/-- The number of the arc of a point. -/
def arc (N : ℕ) (x : UnitAddCircle) : ZMod N := (⌊N * rep x⌋ : ℤ)

section Arc
variable {N : ℕ}

theorem exists_int {a b : ℝ} (h : (a : UnitAddCircle) = b) : ∃ k : ℤ, a = b + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub] at h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith⟩

theorem arc_coe (a : ℝ) : arc N (a : UnitAddCircle) = (⌊N * a⌋ : ℤ) := by
  obtain ⟨k, hk⟩ := exists_int (coe_rep (a : UnitAddCircle))
  have h1 : (N : ℝ) * (a + k) = N * a + ((N * k : ℤ) : ℝ) := by push_cast; ring
  rw [arc, hk, h1, Int.floor_add_intCast]
  simp

variable [NeZero N]

theorem N_pos (N : ℕ) [NeZero N] : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

/-- A point is at most one arc away from the origin of its arc. -/
theorem norm_sub_arc (x : UnitAddCircle) : ‖x - ZMod.toAddCircle (arc N x)‖ ≤ 1 / N := by
  have hN := N_pos N
  obtain ⟨a, rfl, -⟩ := exists_rep x
  rw [arc_coe, ZMod.toAddCircle_intCast, ← AddCircle.coe_sub]
  refine (norm_coe_le _).trans ?_
  have h1 := Int.floor_le (N * a)
  have h2 := Int.lt_floor_add_one (N * a)
  have h3 : a - (⌊N * a⌋ : ℤ) / N = (N * a - (⌊N * a⌋ : ℤ)) / N := by field_simp
  rw [h3, abs_of_nonneg (div_nonneg (by linarith) hN.le)]
  gcongr
  linarith

/-- Two points of the same arc. -/
theorem norm_sub_le_of_arc {x y : UnitAddCircle} (h : arc N x = arc N y) : ‖x - y‖ ≤ 1 / N := by
  have hN := N_pos N
  obtain ⟨a, rfl, -⟩ := exists_rep x
  obtain ⟨b, rfl, -⟩ := exists_rep y
  rw [arc_coe, arc_coe, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  have hk' : ((⌊N * a⌋ : ℤ) : ℝ) - (⌊N * b⌋ : ℤ) = N * k := by exact_mod_cast hk
  have h1 : ((a - b - k : ℝ) : UnitAddCircle) = (a : UnitAddCircle) - b := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [← h1]
  refine (norm_coe_le _).trans ?_
  have h6 : |a - b - k| * N = |(a - b - k) * N| := by rw [abs_mul, abs_of_pos hN]
  rw [le_div_iff₀ hN, h6, abs_le]
  have h2 := Int.floor_le (N * a)
  have h3 := Int.lt_floor_add_one (N * a)
  have h4 := Int.floor_le (N * b)
  have h5 := Int.lt_floor_add_one (N * b)
  constructor <;> nlinarith

omit [NeZero N] in
/-- **A translate of an arc meets at most two arcs.** -/
theorem arc_add (x g : UnitAddCircle) : ∃ i : Fin 2, arc N (x + g) = arc N x + arc N g + ((i : ℕ) : ZMod N) := by
  obtain ⟨a, rfl, -⟩ := exists_rep x
  obtain ⟨b, rfl, -⟩ := exists_rep g
  rw [← AddCircle.coe_add, arc_coe, arc_coe, arc_coe, mul_add]
  have h1 := Int.le_floor_add (N * a) (N * b : ℝ)
  have h2 := Int.le_floor_add_floor (N * a) (N * b : ℝ)
  obtain h3 | h3 : ⌊(N * a + N * b : ℝ)⌋ = ⌊(N * a : ℝ)⌋ + ⌊(N * b : ℝ)⌋ + 0 ∨
    ⌊(N * a + N * b : ℝ)⌋ = ⌊(N * a : ℝ)⌋ + ⌊(N * b : ℝ)⌋ + 1 := by omega
  · exact ⟨0, by rw [h3]; push_cast; simp⟩
  · exact ⟨1, by rw [h3]; push_cast; simp⟩

omit [NeZero N] in
/-- **The points near a given one are in four arcs.** -/
theorem arc_close (g : UnitAddCircle) {r : ℝ} (hr : 2 * (N * r) < 3) :
    ∃ k : ZMod N, ∀ x, ‖x - g‖ ≤ r → ∃ i : Fin 4, arc N x = k + ((i : ℕ) : ZMod N) := by
  obtain ⟨b, rfl, -⟩ := exists_rep g
  refine ⟨(⌊N * b - N * r⌋ : ℤ), fun x hx => ?_⟩
  obtain ⟨t, h1, h2⟩ := exists_rep (x - b)
  have h3 : x = ((b + t : ℝ) : UnitAddCircle) := by rw [AddCircle.coe_add, h1]; abel
  rw [← h2, abs_le] at hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h4 : ⌊(N * b - N * r : ℝ)⌋ ≤ ⌊(N * (b + t) : ℝ)⌋ := Int.floor_mono (by nlinarith)
  have h5 : ⌊(N * (b + t) : ℝ)⌋ < ⌊(N * b - N * r : ℝ)⌋ + 4 := by
    rw [Int.floor_lt]
    push_cast
    have := Int.lt_floor_add_one (N * b - N * r : ℝ)
    nlinarith
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h4)
  refine ⟨⟨i, by omega⟩, ?_⟩
  rw [h3, arc_coe, show ⌊(N * (b + t) : ℝ)⌋ = ⌊(N * b - N * r : ℝ)⌋ + (i : ℤ) by omega]
  push_cast
  rfl

end Arc

/-! ## Products -/

variable {H : Type} [AddCommGroup H] {d : ℕ}

/-- The boxes: an exact component, and one arc for each angle. -/
abbrev Boxes (H : Type) {d : ℕ} (N : Fin d → ℕ) : Type := H × ((j : Fin d) → ZMod (N j))

def boxOf (N : Fin d → ℕ) (g : H × (Fin d → UnitAddCircle)) : Boxes H N := (g.1, fun j => arc (N j) (g.2 j))

section Product
variable (N : Fin d → ℕ) [∀ j, NeZero (N j)]

/-- The origin of a box. -/
def origin : Boxes H N →+ H × (Fin d → UnitAddCircle) where
  toFun β := (β.1, fun j => ZMod.toAddCircle (β.2 j))
  map_zero' := by ext <;> simp
  map_add' β β' := by ext <;> simp

theorem origin_fst (β : Boxes H N) : (origin N β).1 = β.1 := rfl

theorem origin_snd (β : Boxes H N) (j : Fin d) : (origin N β).2 j = ZMod.toAddCircle (β.2 j) := rfl

theorem sub_origin (g : H × (Fin d → UnitAddCircle)) :
    (g - origin N (boxOf N g)).1 = 0 ∧ ∀ j, ‖(g - origin N (boxOf N g)).2 j‖ ≤ 1 / N j :=
  ⟨sub_self _, fun j => norm_sub_arc (N := N j) (g.2 j)⟩

variable {N} in
theorem sub_of_box {g g' : H × (Fin d → UnitAddCircle)} (h : boxOf N g = boxOf N g') :
    (g - g').1 = 0 ∧ ∀ j, ‖(g - g').2 j‖ ≤ 1 / N j := by
  have h1 := Prod.ext_iff.mp h
  exact ⟨sub_eq_zero.mpr h1.1, fun j => norm_sub_le_of_arc (N := N j) (congrFun h1.2 j)⟩

omit [∀ j, NeZero (N j)] in
theorem exists_shift (β : Boxes H N) (g : H × (Fin d → UnitAddCircle)) :
    ∃ W : Finset (Boxes H N), #W ≤ 2 ^ d ∧ ∀ x, boxOf N x = β → boxOf N (x + g) ∈ W := by
  classical
  refine ⟨univ.image fun f : Fin d → Fin 2 => (β.1 + g.1, fun j => β.2 j + arc (N j) (g.2 j) + ((f j : ℕ) : ZMod (N j))),
    card_image_le.trans (by simp), ?_⟩
  rintro x rfl
  choose f hf using fun j => arc_add (N := N j) (x.2 j) (g.2 j)
  exact mem_image.mpr ⟨f, mem_univ _, Prod.ext rfl (funext fun j => (hf j).symm)⟩

omit [∀ j, NeZero (N j)] in
theorem exists_close (g : H × (Fin d → UnitAddCircle)) {r : Fin d → ℝ} (hr : ∀ j, 2 * (N j * r j) < 3) :
    ∃ W : Finset (Boxes H N), #W ≤ 4 ^ d ∧ ∀ x, (x - g).1 = 0 → (∀ j, ‖(x - g).2 j‖ ≤ r j) → boxOf N x ∈ W := by
  classical
  choose k hk using fun j => arc_close (N := N j) (g.2 j) (hr j)
  refine ⟨univ.image fun f : Fin d → Fin 4 => (g.1, fun j => k j + ((f j : ℕ) : ZMod (N j))),
    card_image_le.trans (by simp), fun x h1 h2 => ?_⟩
  choose f hf using fun j => hk j (x.2 j) (h2 j)
  exact mem_image.mpr ⟨f, mem_univ _, Prod.ext (sub_eq_zero.mp h1).symm (funext fun j => (hf j).symm)⟩

end Product

end

end Duplex.Signature
