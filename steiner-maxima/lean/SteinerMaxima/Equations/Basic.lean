module

public import SteinerMaxima.Tensor.Line
public import SteinerMaxima.Prices.Data

@[expose] public section

/-! Commuting degree shifts, a marked position and the full line. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices

namespace Equations

variable {n : ℕ}

abbrev Stream (n : ℕ) := ℕ → Field n
abbrev Op (n : ℕ) := Module.End ℂ (Stream n)

def B : Op n where
  toFun F b := F (b+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Z (y : Fin n) : Op n where
  toFun F b := N y (F (b+1))
  map_add' F G := by funext b; exact map_add (N y) _ _
  map_smul' c F := by funext b; exact map_smul (N y) _ _

def M (x : Fin n) : Op n where
  toFun F b H S := if x ∈ S then F b H S else 0
  map_add' F G := by funext b H S; by_cases h : x ∈ S <;> simp [h]
  map_smul' c F := by funext b H S; by_cases h : x ∈ S <;> simp [h]

def J (x : Fin n) : Op n := M x * Z x

theorem B_apply (F : Stream n) (b : ℕ) : B F b = F (b+1) := rfl
theorem Z_apply (x : Fin n) (F : Stream n) (b : ℕ) :
    Z x F b = N x (F (b+1)) := rfl

theorem M_apply (x : Fin n) (F : Stream n) (b : ℕ) (H S : Site n) :
    M x F b H S = if x ∈ S then F b H S else 0 := rfl

lemma Z_comm (x y : Fin n) : Commute (Z x) (Z y) := by
  show Z x * Z y = Z y * Z x
  apply LinearMap.ext
  intro F
  funext b
  exact LinearMap.congr_fun (N_comm x y).eq (F (b+1+1))

lemma Z_sq (x : Fin n) : Z x * Z x = 0 := by
  apply LinearMap.ext
  intro F
  funext b
  exact LinearMap.congr_fun (N_sq x) (F (b+1+1))

lemma Z_M (x : Fin n) : Z x * M x = 0 := by
  apply LinearMap.ext
  intro F
  funext b H S
  simp [Module.End.mul_apply, Z_apply, N_apply, M_apply]

lemma M_comm {x y : Fin n} (h : y ≠ x) : Commute (M x) (Z y) := by
  show M x * Z y = Z y * M x
  apply LinearMap.ext
  intro F
  funext b H S
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ H <;>
    simp [Module.End.mul_apply, Z_apply, N_apply, M_apply, hx, hy, Ne.symm h]

lemma differential (x : Fin n) : Bracket (M x) (J x) Z x := by
  refine ⟨by rw [diff, Z_M, sub_zero, J], ?_, ?_⟩
  · intro y h
    rw [diff, (M_comm h).eq, sub_self]
  · intro y
    by_cases h : y = x
    · subst y
      show J x * Z x = Z x * J x
      rw [J, mul_assoc, Z_sq, ← mul_assoc, Z_M, mul_zero, zero_mul]
    exact (M_comm h).mul_left (Z_comm x y)

def W (t : Table n) : Op n := line t Z

def V (t : Table n) (x : Fin n) : Op n := J x * anchored t Z x

lemma V_comm (t : Table n) (x : Fin n) : Commute (V t x) (W t) := by
  apply commute_line
  intro y
  exact ((differential x).commute y).mul_left (commute_anchored (Z_comm y) t x).symm

lemma M_W {t : Table n} {u : Phase n} (h : Centered u t) (x : Fin n) :
    M x * W t = V t x + W t * M x :=
  sub_eq_iff_eq_add.mp ((differential x).line h)

def weighted (u : Phase n) (x : Fin n) : Op n := Z x - u x • B

lemma weighted_apply (u : Phase n) (x : Fin n) (F : Stream n) (b : ℕ) :
    weighted u x F b = D u x (F (b+1)) := rfl

lemma word_apply (X : Fin n → Op n) (op : Fin n → Module.End ℂ (Field n))
    (h : ∀ x (F : Stream n) b, X x F b = op x (F (b+1)))
    (l : List (Fin n)) (F : Stream n) (b : ℕ) :
    (l.map X).prod F b = act op l (F (b+l.length)) := by
  induction l generalizing b with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, h, ih,
      List.length_cons, act_cons]
    rw [show b+1+l.length = b+(l.length+1) by omega]

lemma W_eq {t : Table n} {u : Phase n} (h : Centered u t) : W t = line t (weighted u) :=
  (h.line Z B).symm

lemma V_eq {t : Table n} {u : Phase n} (h : Centered u t) (x : Fin n) :
    V t x = J x * anchored t (weighted u) x :=
  congrArg (J x * ·) (h.anchored Z B x).symm

end Equations

end

end SteinerMaxima
