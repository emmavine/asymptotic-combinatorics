module

public import SteinerMaxima.Equations.Recurrence

@[expose] public section

/-! Dependence on the degree test and expansions before centering. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices

namespace Equations

variable {n : ℕ}
variable {t : Table n} {u : Phase n}

theorem X_sub (u : Phase n) (t : Table n) (f g : ℕ → ℂ) (j : ℕ) :
    X u t (f-g) j = X u t f j - X u t g j := by
  induction j with
  | zero =>
    funext b
    simp only [Pi.sub_apply, X_zero, sub_smul]
  | succ j ih =>
    rw [X_next, ih, map_sub, smul_sub, X_next _ _ f j, X_next _ _ g j]

theorem X_smul (u : Phase n) (t : Table n) (c : ℂ) (f : ℕ → ℂ) (j : ℕ) :
    X u t (c • f) j = c • X u t f j := by
  induction j with
  | zero =>
    funext b
    simp only [Pi.smul_apply, X_zero, smul_eq_mul, mul_smul]
  | succ j ih =>
    rw [X_next, ih, map_smul, smul_comm, X_next _ _ f j]

theorem X_test (u : Phase n) (t : Table n) {f g : ℕ → ℂ} {j b : ℕ}
    (h : ∀ i, b+2*j ≤ i → i ≤ b+4*j → f i = g i) :
    X u t f j b = X u t g j b := by
  induction j generalizing b with
  | zero => rw [X_zero, X_zero, h b (by omega) (by omega)]
  | succ j ih =>
    simp only [X_next _ _ _ j, Pi.smul_apply, W_apply]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
    have ha := len_le a
    have hl : 2 ≤ len a := by unfold len; omega
    rw [ih (b:=b+len a) (fun i hi hj => h i (by omega) (by omega))]

theorem X_vanish (u : Phase n) (t : Table n) {f : ℕ → ℂ} {j b : ℕ}
    (h : ∀ i, b+2*j ≤ i → i ≤ b+4*j → f i = 0) : X u t f j b = 0 := by
  have he : X u t ((0:ℂ) • f : ℕ → ℂ) j = 0 := by
    rw [X_smul, zero_smul]
  rw [X_test u t (g := (0:ℂ) • f) (by simpa using h), he]
  rfl

theorem X_one (u : Phase n) (t : Table n) (j b : ℕ) :
    X u t 1 j b = X u t 1 j 0 := by
  induction j generalizing b with
  | zero => simp [X_zero]
  | succ j ih =>
    simp only [X_next _ _ _ j, Pi.smul_apply, W_apply, ih]

theorem X_free (u : Phase n) (t : Table n) (f : ℕ → ℂ) (j b : ℕ) (H S : Site n) :
    ((j:ℂ)+1) * X u t f (j+1) b H S =
      ∑ x, ∑ y, ∑ a, t x y a * act N (row x y a) (X u t f j (b+len a)) H S := by
  have he := congrArg (fun F : Stream n => F b H S) (X_succ u t f j)
  simpa only [W_apply, Pi.smul_apply, smul_eq_mul, field_sum] using he

theorem X_pin (h : Centered u t) (f : ℕ → ℂ) (j b : ℕ) (H S : Site n)
    (x : Fin n) (hh : x ∉ H) (hs : x ∈ S) :
    X u t f (j+1) b H S =
      ∑ y, ∑ a, (len a:ℂ) * t x y a *
        act N (y :: suffix a) (X u t f j (b+len a)) (insert x H) (S.erase x) := by
  have he := congrArg (fun F : Stream n => F b H S) (X_mark h f j x)
  simpa only [M_apply, if_pos hs, V_apply _ _ b H S x hh hs] using he

end Equations

end

end SteinerMaxima
