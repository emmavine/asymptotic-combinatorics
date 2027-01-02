module

public import Duplex.Statement
public import ProperPlex.Phases.Wave
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProperPlex.Phases.Bounds
public import ProperPlex.LatinParity.Stars
public import ProperPlex.Arithmetic.Weights

@[expose] public section

/-!
# Letters, cells and phases of a Latin square

The letters of a square of order `n` are the pairs `(type, value)`; the type is `0` for rows, `1` for columns, `2` for symbols.
The letters of the cell `e` form the set `latin L e`. For a function `b` on letters, `cellSum (latin L) b e` is its sum over `e`.
A phase has its values in the circle `ℝ / ℤ`, where the norm is the distance to the nearest integer.
-/

namespace Duplex.Dense
open Finset ProperPlex ProperPlex.LatinParity

noncomputable section

abbrev Letter (n : ℕ) := Fin 3 × Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Phase (n : ℕ) := Letter n → UnitAddCircle

variable {n : ℕ} {L : Duplex.Square n}

theorem proper (hL : Duplex.IsLatin L) : ProperPlex.IsLatin L :=
  ⟨fun i => Finite.injective_iff_bijective.mp (hL.1 i), fun j => Finite.injective_iff_bijective.mp (hL.2 j)⟩

/-! ## Incidences -/

theorem three (L : Duplex.Square n) (e : Cell n) : #(latin L e) = 3 := latin_triples L e

theorem mem_label {v : Letter n} {e : Cell n} : v ∈ latin L e ↔ label L v.1 e = v.2 := mem_latin

theorem label_mem (i : Fin 3) (e : Cell n) : (i, label L i e) ∈ latin L e := mem_latin.mpr rfl

/-- Two letters determine the cell. -/
theorem linear (hL : Duplex.IsLatin L) {e e' : Cell n} {v w : Letter n} (h : v ≠ w) (h1 : v ∈ latin L e)
    (h2 : w ∈ latin L e) (h3 : v ∈ latin L e') (h4 : w ∈ latin L e') : e = e' := by
  rw [mem_label] at h1 h2 h3 h4
  have ht : v.1 ≠ w.1 := fun he => h (Prod.ext he (by rw [← h1, ← h2, he]))
  exact ((proper hL).labels _ _ ht).1 (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))

theorem card_star (hL : Duplex.IsLatin L) (v : Letter n) : #{e | v ∈ latin L e} = n := (proper hL).regular v

/-- The sum over a cell, in any order of the three types. -/
theorem cell_eq {R : Type} [AddCommMonoid R] {i b c : Fin 3} (h : Triple i b c) (f : Letter n → R) (e : Cell n) :
    cellSum (latin L) f e = f (i, label L i e) + f (b, label L b e) + f (c, label L c e) := by
  rw [latin_sum, ← h.total fun k => f (k, label L k e), Fin.sum_univ_three]
  rfl

theorem cell_total {R : Type} [AddCommMonoid R] (f : Letter n → R) (e : Cell n) :
    cellSum (latin L) f e = ∑ k, f (k, label L k e) := by
  rw [latin_sum, Fin.sum_univ_three]
  rfl

theorem star_total {R : Type} [AddCommMonoid R] (hL : Duplex.IsLatin L) {i b : Fin 3} (h : i ≠ b) (x : Fin n) (f : Fin n → R) :
    ∑ e with (i, x) ∈ latin L e, f (label L b e) = ∑ y, f y := (proper hL).star_sum h x f

/-- Exchange of the sums over letters and over cells. -/
theorem swap {R : Type} [AddCommMonoid R] (D : Finset (Cell n)) (f : Cell n → Letter n → R) :
    ∑ e ∈ D, ∑ v ∈ latin L e, f e v = ∑ v, ∑ e ∈ D with v ∈ latin L e, f e v := swap_incidence _ _ _

/-- A letter meets every other letter at most once. -/
theorem others_le (hL : Duplex.IsLatin L) (v : Letter n) {s : Finset (Cell n)} (hs : ∀ e ∈ s, v ∈ latin L e)
    {f : Letter n → ℝ} (hf : ∀ w, 0 ≤ f w) : ∑ e ∈ s, ∑ w ∈ (latin L e).erase v, f w ≤ ∑ w, f w := by
  have h : ∀ e ∈ s, ∑ w ∈ (latin L e).erase v, f w = ∑ w ∈ latin L e, if w = v then 0 else f w := fun e he => by
    rw [← add_sum_erase _ _ (hs e he), if_pos rfl, zero_add]
    exact sum_congr rfl fun w hw => (if_neg (ne_of_mem_erase hw)).symm
  rw [sum_congr rfl h, swap]
  refine sum_le_sum fun w _ => ?_
  rw [sum_const, nsmul_eq_mul]
  split_ifs with hw
  · simpa using hf w
  have h1 : #{e ∈ s | w ∈ latin L e} ≤ 1 := card_le_one.mpr fun a ha b hb => by
    rw [mem_filter] at ha hb
    exact linear hL (Ne.symm hw) (hs a ha.1) ha.2 (hs b hb.1) hb.2
  calc _ ≤ (1 : ℝ) * f w := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (hf w)
    _ = _ := one_mul _

/-- Among many cells at a letter, one avoids a small set of letters. -/
theorem exists_clean (hL : Duplex.IsLatin L) (v : Letter n) {s : Finset (Cell n)} (hs : ∀ e ∈ s, v ∈ latin L e)
    (B : Finset (Letter n)) (h : #B < #s) : ∃ e ∈ s, ∀ w ∈ latin L e, w ≠ v → w ∉ B := by
  by_contra! hc
  have h1 := others_le hL v hs (f := fun w => if w ∈ B then 1 else 0) (fun w => by split_ifs <;> norm_num)
  have h2 : ∑ e ∈ s, (1 : ℝ) ≤ ∑ e ∈ s, ∑ w ∈ (latin L e).erase v, if w ∈ B then (1 : ℝ) else 0 := by
    refine sum_le_sum fun e he => ?_
    obtain ⟨w, h3, h4, h5⟩ := hc e he
    refine le_trans (by rw [if_pos h5]) (single_le_sum (f := fun w => if w ∈ B then (1 : ℝ) else 0)
      (fun w _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨h4, h3⟩))
  have h3 := h2.trans h1
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_ite_mem, univ_inter] at h3
  exact absurd (by exact_mod_cast h3) (not_le.mpr h)

/-! ## The circle -/

theorem exists_rep (t : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = t ∧ |r| = ‖t‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨x - round x, ?_, ?_⟩
  · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  · exact (UnitAddCircle.norm_eq (x := x)).symm

/-- The real number of least absolute value above a point of the circle. -/
def rep (t : UnitAddCircle) : ℝ := (exists_rep t).choose

@[simp] theorem coe_rep (t : UnitAddCircle) : (rep t : UnitAddCircle) = t := (exists_rep t).choose_spec.1

@[simp] theorem abs_rep (t : UnitAddCircle) : |rep t| = ‖t‖ := (exists_rep t).choose_spec.2

theorem norm_le_half (t : UnitAddCircle) : ‖t‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := t) one_ne_zero

theorem norm_coe_eq_dist (x : ℝ) : ‖(x : UnitAddCircle)‖ = turnDist x := UnitAddCircle.norm_eq

theorem norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [norm_coe_eq_dist]
  exact turnDist_le_abs x

theorem norm_coe_eq {x : ℝ} (h : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| := by
  rw [norm_coe_eq_dist, turnDist_eq_abs h]

/-- A real number of absolute value less than one, zero on the circle, is zero. -/
theorem eq_zero_of_coe {x : ℝ} (h : (x : UnitAddCircle) = 0) (hx : |x| < 1) : x = 0 := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
  rw [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at hx ⊢
  have h1 : |k| < 1 := by exact_mod_cast hx
  rw [Int.abs_lt_one_iff.mp h1, Int.cast_zero]

/-- Distance to the integers, away from the half integers. -/
theorem abs_le_two_norm {x : ℝ} (h : |x| ≤ 2 / 3) : |x| ≤ 2 * ‖(x : UnitAddCircle)‖ := by
  rcases le_total |x| (1 / 2) with h1 | h1
  · rw [norm_coe_eq h1]
    linarith [abs_nonneg x]
  · have h2 : 1 / 3 ≤ ‖(x : UnitAddCircle)‖ := by
      obtain ⟨r, hr, hr'⟩ := exists_rep (x : UnitAddCircle)
      rw [← hr']
      by_contra! h3
      have h4 : (x - r : ℝ) = 0 := eq_zero_of_coe (by rw [AddCircle.coe_sub, hr, sub_self])
        (by linarith [abs_sub x r])
      rw [sub_eq_zero.mp h4] at h1
      linarith
    linarith

theorem coe_cell (b : Letter n → ℝ) (e : Cell n) :
    ((cellSum (latin L) b e : ℝ) : UnitAddCircle) = cellSum (latin L) (fun v => (b v : UnitAddCircle)) e := by
  simp only [latin_sum, AddCircle.coe_add]

/-! ## Phases -/

section Gauge
variable {R : Type} [AddCommGroup R]

/-- A function of the type only, with sum zero, vanishes on all cells. -/
theorem cell_gauge {γ : Fin 3 → R} (h : ∑ i, γ i = 0) (e : Cell n) : cellSum (latin L) (fun v => γ v.1) e = 0 := by
  rw [cell_total, h]

theorem cell_sub (f g : Letter n → R) (e : Cell n) :
    cellSum (latin L) (f - g) e = cellSum (latin L) f e - cellSum (latin L) g e := by
  simp only [cellSum, Pi.sub_apply, sum_sub_distrib]

theorem cell_add (f g : Letter n → R) (e : Cell n) :
    cellSum (latin L) (f + g) e = cellSum (latin L) f e + cellSum (latin L) g e := by
  simp only [cellSum, Pi.add_apply, sum_add_distrib]

theorem cell_sub_gauge {γ : Fin 3 → R} (h : ∑ i, γ i = 0) (f : Letter n → R) (e : Cell n) :
    cellSum (latin L) (fun v => f v - γ v.1) e = cellSum (latin L) f e := by
  have := cell_sub (L := L) f (fun v => γ v.1) e
  rw [cell_gauge h, sub_zero] at this
  exact this

end Gauge

/-- The cost of a phase on a domain. -/
def cost (L : Duplex.Square n) (D : Finset (Cell n)) (θ : Phase n) : ℝ := ∑ e ∈ D, ‖cellSum (latin L) θ e‖

theorem cost_nonneg (D : Finset (Cell n)) (θ : Phase n) : 0 ≤ cost L D θ := sum_nonneg fun _ _ => norm_nonneg _

theorem cost_sub_le (D : Finset (Cell n)) (θ ψ : Phase n) : cost L D (θ - ψ) ≤ cost L D θ + cost L D ψ := by
  rw [cost, cost, cost, ← sum_add_distrib]
  exact sum_le_sum fun e _ => by rw [cell_sub]; exact norm_sub_le _ _

theorem cost_mono {D D' : Finset (Cell n)} (h : D ⊆ D') (θ : Phase n) : cost L D θ ≤ cost L D' θ :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => norm_nonneg _

/-- A phase close to a gauge, in mean square over all letters. Two phases are close if their difference is `Near`. -/
def Near (θ : Phase n) : Prop :=
  ∃ γ : Fin 3 → UnitAddCircle, ∑ i, γ i = 0 ∧ ∑ v, ‖θ v - γ v.1‖ ^ 2 < 3 * n / 10 ^ 4

theorem Near.neg {θ : Phase n} (h : Near θ) : Near (-θ) := by
  obtain ⟨γ, h1, h2⟩ := h
  refine ⟨-γ, by simp [h1], ?_⟩
  convert h2 using 3 with v
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem near_sub_comm {θ ψ : Phase n} : Near (θ - ψ) ↔ Near (ψ - θ) :=
  ⟨fun h => by simpa using h.neg, fun h => by simpa using h.neg⟩

/-- `z` is a lift of `θ` on `D`, of maximum at most `r`. -/
structure Lift (L : Duplex.Square n) (D : Finset (Cell n)) (r : ℝ) (θ : Phase n) (z : Cell n → ℝ) : Prop where
  eq : ∀ e ∈ D, (z e : UnitAddCircle) = cellSum (latin L) θ e
  le : ∀ e ∈ D, |z e| ≤ r

namespace Lift
variable {D D' : Finset (Cell n)} {r r' : ℝ} {θ ψ : Phase n} {z w : Cell n → ℝ}

theorem mono (h : Lift L D r θ z) (hD : D' ⊆ D) (hr : r ≤ r') : Lift L D' r' θ z :=
  ⟨fun e he => h.eq e (hD he), fun e he => (h.le e (hD he)).trans hr⟩

theorem add (h : Lift L D r θ z) (h' : Lift L D r' ψ w) : Lift L D (r + r') (θ + ψ) (z + w) :=
  ⟨fun e he => by rw [Pi.add_apply, AddCircle.coe_add, h.eq e he, h'.eq e he, cell_add],
    fun e he => (abs_add_le _ _).trans (add_le_add (h.le e he) (h'.le e he))⟩

/-- An exact phase has the lift zero. -/
theorem zero (h : ∀ e ∈ D, cellSum (latin L) θ e = 0) : Lift L D 0 θ 0 :=
  ⟨fun e he => by rw [h e he]; simp, fun e _ => by simp⟩

theorem cost_le (h : Lift L D r θ z) : cost L D θ ≤ ∑ e ∈ D, |z e| :=
  sum_le_sum fun e he => by rw [← h.eq e he]; exact norm_coe_le _

/-- The lift of least absolute value. -/
theorem principal (h : ∀ e ∈ D, ‖cellSum (latin L) θ e‖ ≤ r) : Lift L D r θ fun e => rep (cellSum (latin L) θ e) :=
  ⟨fun e _ => coe_rep _, fun e he => by rw [abs_rep]; exact h e he⟩

/-- Change of a phase by real potentials. -/
theorem shift (h : Lift L D r θ z) (b : Letter n → ℝ) (e : Cell n) (he : e ∈ D) :
    ((z e - cellSum (latin L) b e : ℝ) : UnitAddCircle) =
      cellSum (latin L) (fun v => θ v - (b v : UnitAddCircle)) e := by
  rw [AddCircle.coe_sub, h.eq e he, coe_cell]
  exact (cell_sub θ (fun v => (b v : UnitAddCircle)) e).symm

end Lift

end

end Duplex.Dense
