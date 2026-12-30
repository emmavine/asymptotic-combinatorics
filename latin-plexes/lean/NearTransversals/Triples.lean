module

public import NearTransversals.Flattening
public import NearTransversals.WordBlocks

@[expose] public section

/-! A common space of outcomes for one, two or three active places. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

abbrev Box (n : ℕ) := Fin 3 → Fin n

variable {n : ℕ} {w : Array3 n}

def put (i : Fin 3) (x y z : Fin n) : Box n :=
  fun j => if j = i then x else if j = i+1 then y else z

@[simp] theorem put_first (i : Fin 3) (x y z : Fin n) : put i x y z i = x := by simp [put]

@[simp] theorem put_second (i : Fin 3) (x y z : Fin n) : put i x y z (i+1) = y := by
  rw [put, if_neg (show i+1 ≠ i by fin_cases i <;> decide), if_pos rfl]

@[simp] theorem put_third (i : Fin 3) (x y z : Fin n) : put i x y z (i+2) = z := by
  rw [put, if_neg (show i+2 ≠ i by fin_cases i <;> decide),
    if_neg (show i+2 ≠ i+1 by fin_cases i <;> decide)]

theorem put_all (i : Fin 3) (v : Box n) : put i (v i) (v (i+1)) (v (i+2)) = v := by
  ext j
  fin_cases i <;> fin_cases j <;> rfl

def putEquiv (n : ℕ) (i : Fin 3) : Entry n ≃ Box n where
  toFun t := put i t.1 t.2.1 t.2.2
  invFun v := (v i,v (i+1),v (i+2))
  left_inv t := by simp
  right_inv v := put_all _ _

theorem box_sum {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Box n → M) :
    ∑ v, f v = ∑ x, ∑ y, ∑ z, f (put i x y z) := by
  rw [← Equiv.sum_comp (putEquiv n i) f, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,putEquiv,Equiv.coe_fn_mk]

theorem box_sum_last {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Box n → M) :
    ∑ v, f v = ∑ y, ∑ z, ∑ x, f (put i x y z) := by
  rw [box_sum i,sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem box_card (n : ℕ) : Fintype.card (Box n) = n^3 := by
  rw [← Fintype.card_congr (putEquiv n 0)]
  simp [Entry,pow_succ,mul_assoc]

theorem triple_prod {M : Type*} [CommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∏ j, f j = f i * f (i+1) * f (i+2) := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · rfl
  · change _ = f 1 * f 2 * f 0
    ac_rfl
  · change _ = f 2 * f 0 * f 1
    ac_rfl

def raw (w : Array3 n) (v : Box n) := w (v 0) (v 1) (v 2)

def wheel (w : Array3 n) (i : Fin 3) : Array3 n := fun x y z => raw w (put i x y z)

def probability (w : Array3 n) (v : Box n) := raw w v / (n:ℝ)^2

theorem Polystochastic.wheel (h : Polystochastic w) (i : Fin 3) :
    Polystochastic (NearTransversals.wheel w i) := by
  fin_cases i
  · exact h
  · exact h.rotate
  · exact h.rotate.rotate

theorem Polystochastic.raw_nonneg (h : Polystochastic w) (v : Box n) :
    0 ≤ raw w v := h.nonneg _ _ _

theorem Polystochastic.raw_le (h : Polystochastic w) (v : Box n) :
    raw w v ≤ 1 := by
  rw [raw, ← h.symbol (v 0) (v 1)]
  exact single_le_sum (f := w (v 0) (v 1)) (fun _ _ => h.nonneg _ _ _) (mem_univ _)

theorem Polystochastic.prob_nonneg (h : Polystochastic w) (v : Box n) :
    0 ≤ probability w v := div_nonneg (h.raw_nonneg v) (sq_nonneg _)

theorem Polystochastic.prob_line (h : Polystochastic w) (i : Fin 3) (y z : Fin n) :
    ∑ x, probability w (put i x y z) = 1/(n:ℝ)^2 := by
  simp only [probability,← sum_div]
  rw [show (∑ x, raw w (put i x y z)) = 1 from (h.wheel i).row y z]

theorem Polystochastic.prob_total (h : Polystochastic w) (hn : 0 < n) :
    ∑ v, probability w v = 1 := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [box_sum_last 0]
  simp only [h.prob_line, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
  field_simp

end

end NearTransversals
