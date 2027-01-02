module

public import Duplex.Definitions

@[expose] public section

/-!
# Two copies of a letter

Each part carries an involution `twin`; a fixed point is a letter with one copy. `sign` is `1` and `-1` on the two copies
of a letter and `0` on a letter with one copy. Sums are split into parts which are even and odd under the involutions.
-/

namespace Duplex.Signs
open Finset Function Duplex
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ}

structure Twins (m : ℕ) where
  twin : Fin 3 → Fin m → Fin m
  invol : ∀ i x, twin i (twin i x) = x
  sign : Fin 3 → Fin m → ℝ
  sign_twin : ∀ i x, sign i (twin i x) = -sign i x
  sign_sq : ∀ i x, sign i x ^ 2 = if twin i x = x then 0 else 1

namespace Twins
variable (T : Twins m)

/-- Replace the coordinate `i` by the other copy. -/
def flip (i : Fin 3) (e : Triple m) : Triple m := update e i (T.twin i (e i))

@[simp] theorem flip_same (i : Fin 3) (e : Triple m) : T.flip i e i = T.twin i (e i) := update_self ..

theorem flip_other {i j : Fin 3} (h : j ≠ i) (e : Triple m) : T.flip i e j = e j := update_of_ne h ..

theorem flip_flip (i : Fin 3) (e : Triple m) : T.flip i (T.flip i e) = e := by
  funext j
  by_cases h : j = i
  · subst h; simp [T.invol]
  · rw [T.flip_other h, T.flip_other h]

theorem sum_flip {A : Type*} [AddCommMonoid A] (i : Fin 3) (F : Triple m → A) : ∑ e, F (T.flip i e) = ∑ e, F e :=
  (Equiv.mk (T.flip i) (T.flip i) (T.flip_flip i) (T.flip_flip i)).sum_comp F

theorem sum_twin {A : Type*} [AddCommMonoid A] (i : Fin 3) (F : Fin m → A) : ∑ x, F (T.twin i x) = ∑ x, F x :=
  (Equiv.mk (T.twin i) (T.twin i) (T.invol i) (T.invol i)).sum_comp F

/-- A sum which changes sign under one flip vanishes. -/
theorem sum_zero (i : Fin 3) {F : Triple m → ℝ} (h : ∀ e, F (T.flip i e) = -F e) : ∑ e, F e = 0 := by
  have := T.sum_flip i F
  simp only [h, sum_neg_distrib] at this
  linarith

theorem sum_zero' (i : Fin 3) {F : Triple m → ℂ} (h : ∀ e, F (T.flip i e) = -F e) : ∑ e, F e = 0 := by
  have := T.sum_flip i F
  simp only [h, sum_neg_distrib] at this
  linear_combination (-1/2 : ℂ) * this

theorem sign_abs (i : Fin 3) (x : Fin m) : |T.sign i x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, T.sign_sq]
  split_ifs <;> norm_num

theorem sign_fixed {i : Fin 3} {x : Fin m} (h : T.twin i x = x) : T.sign i x = 0 := by
  have := T.sign_sq i x
  rw [if_pos h] at this
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- A function of the letters only. -/
def Flat {A : Type*} (F : Triple m → A) : Prop := ∀ i e, F (T.flip i e) = F e

/-- Half sum over the two copies. -/
def even (i : Fin 3) (f : Fin m → ℂ) (x : Fin m) : ℂ := (f x + f (T.twin i x)) / 2

/-- Half difference, with the sign removed. -/
def odd (i : Fin 3) (f : Fin m → ℂ) (x : Fin m) : ℂ := T.even i (fun y => T.sign i y * f y) x

theorem even_twin (i : Fin 3) (f : Fin m → ℂ) (x : Fin m) : T.even i f (T.twin i x) = T.even i f x := by
  simp only [even, T.invol]; ring

theorem odd_twin (i : Fin 3) (f : Fin m → ℂ) (x : Fin m) : T.odd i f (T.twin i x) = T.odd i f x := T.even_twin ..

theorem odd_eq (i : Fin 3) (f : Fin m → ℂ) (x : Fin m) :
    T.odd i f x = T.sign i x * (f x - f (T.twin i x)) / 2 := by
  simp only [odd, even, T.sign_twin]; push_cast; ring

/-- The two parts of a function share its square norm. -/
theorem norm_split (i : Fin 3) (f : Fin m → ℂ) :
    ∑ x, ‖T.even i f x‖ ^ 2 + ∑ x, ‖T.odd i f x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  have h : ∀ x, ‖T.even i f x‖ ^ 2 + ‖T.odd i f x‖ ^ 2 = (‖f x‖ ^ 2 + ‖f (T.twin i x)‖ ^ 2) / 2 := by
    intro x
    rw [T.odd_eq, even]
    by_cases hx : T.twin i x = x
    · rw [T.sign_fixed hx, hx]
      have : (f x + f x) / 2 = f x := by ring
      rw [this]; simp
    · have hs := T.sign_sq i x
      rw [if_neg hx] at hs
      have h1 : |T.sign i x| ^ 2 = 1 := by rw [sq_abs, hs]
      rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow, div_pow, mul_pow, h1]
      have := parallelogram_law_with_norm ℝ (f x) (f (T.twin i x))
      norm_num
      nlinarith [this]
  rw [← sum_add_distrib, sum_congr rfl fun x _ => h x, ← sum_div, sum_add_distrib,
    T.sum_twin i fun x => ‖f x‖ ^ 2]
  ring

/-- In one coordinate a flat weight only sees the even part. -/
theorem sum_even (i : Fin 3) {G : Triple m → ℂ} (hG : ∀ e, G (T.flip i e) = G e) (f : Fin m → ℂ) :
    ∑ e, G e * f (e i) = ∑ e, G e * T.even i f (e i) := by
  have h := T.sum_flip i fun e => G e * f (e i)
  simp only [hG, flip_same] at h
  have : ∑ e, G e * T.even i f (e i) = (∑ e, G e * f (e i) + ∑ e, G e * f (T.twin i (e i))) / 2 := by
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun e _ => by rw [even]; ring
  rw [this, h]; ring

/-- A flat trilinear form only sees the even parts. -/
theorem form_even {W : Triple m → ℝ} (hW : T.Flat W) (u : Vect m) :
    ∑ e, (W e : ℂ) * ∏ i, u i (e i) = ∑ e, (W e : ℂ) * ∏ i, T.even i (u i) (e i) := by
  have h0 := T.sum_even 0 (G := fun e => (W e : ℂ) * (u 1 (e 1) * u 2 (e 2)))
    (fun e => by simp only [hW 0 e, T.flip_other (show (1 : Fin 3) ≠ 0 by decide), T.flip_other (show (2 : Fin 3) ≠ 0 by decide)]) (u 0)
  have h1 := T.sum_even 1 (G := fun e => (W e : ℂ) * (T.even 0 (u 0) (e 0) * u 2 (e 2)))
    (fun e => by simp only [hW 1 e, T.flip_other (show (0 : Fin 3) ≠ 1 by decide), T.flip_other (show (2 : Fin 3) ≠ 1 by decide)]) (u 1)
  have h2 := T.sum_even 2 (G := fun e => (W e : ℂ) * (T.even 0 (u 0) (e 0) * T.even 1 (u 1) (e 1)))
    (fun e => by simp only [hW 2 e, T.flip_other (show (0 : Fin 3) ≠ 2 by decide), T.flip_other (show (1 : Fin 3) ≠ 2 by decide)]) (u 2)
  calc _ = ∑ e, (W e : ℂ) * (u 1 (e 1) * u 2 (e 2)) * u 0 (e 0) :=
        sum_congr rfl fun e _ => by rw [Fin.prod_univ_three]; ring
    _ = ∑ e, (W e : ℂ) * (T.even 0 (u 0) (e 0) * u 2 (e 2)) * u 1 (e 1) := by
        rw [h0]; exact sum_congr rfl fun e _ => by ring
    _ = ∑ e, (W e : ℂ) * (T.even 0 (u 0) (e 0) * T.even 1 (u 1) (e 1)) * u 2 (e 2) := by
        rw [h1]; exact sum_congr rfl fun e _ => by ring
    _ = _ := by rw [h2]; exact sum_congr rfl fun e _ => by rw [Fin.prod_univ_three]; ring

end Twins

end

end Duplex.Signs
