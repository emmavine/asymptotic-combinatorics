module

public import Mathlib

@[expose] public section

/-! Square-free shifts and fresh letters. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

abbrev Site (n : ℕ) := Finset (Fin n)
abbrev Field (n : ℕ) := Site n → Site n → ℂ
abbrev Phase (n : ℕ) := Fin n → ℂ

def N (x : Fin n) : Module.End ℂ (Field n) where
  toFun F H S := if x ∈ H then 0 else F (insert x H) (S.erase x)
  map_add' F G := by ext H S : 2; by_cases h : x ∈ H <;> simp [h]
  map_smul' c F := by ext H S : 2; by_cases h : x ∈ H <;> simp [h]

theorem N_apply (x : Fin n) (F : Field n) (H S : Site n) :
    N x F H S = if x ∈ H then 0 else F (insert x H) (S.erase x) := rfl

theorem N_sq (x : Fin n) : N x * N x = 0 := by
  apply LinearMap.ext
  intro F
  funext H S
  simp [Module.End.mul_apply, N_apply]

theorem N_comm (x y : Fin n) : Commute (N x) (N y) := by
  show N x * N y = N y * N x
  apply LinearMap.ext
  intro F
  funext H S
  by_cases he : x = y
  · rw [he]
  have h : y ≠ x := Ne.symm he
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
    simp [Module.End.mul_apply, N_apply, hx, hy, he, h, insert_comm, erase_right_comm]

def D (u : Phase n) (x : Fin n) : Module.End ℂ (Field n) :=
  N x - u x • 1

theorem D_apply (u : Phase n) (x : Fin n) (F : Field n) (H S : Site n) :
    D u x F H S = N x F H S - u x * F H S := rfl

theorem D_comm (u : Phase n) (x y : Fin n) : Commute (D u x) (D u y) := by
  unfold D
  exact ((N_comm x y).sub_right ((Commute.one_right _).smul_right _)).sub_left
    ((Commute.one_left _).smul_left _)

def Fresh (u : Phase n) (F : Field n) : Prop :=
  ∀ (H S : Site n) (x : Fin n), x ∉ H → x ∉ S →
    F H S = conj (u x) * F (insert x H) S + F H (insert x S)

def delta (u : Phase n) (x : Fin n) := 1 - ‖u x‖^2

variable {u : Phase n} {F G : Field n}

theorem Fresh.step (hf : Fresh u F) (z : Fin n) : Fresh u (N z F) := by
  intro H S x h h'
  by_cases hz : z ∈ H
  · simp [N_apply,hz]
  by_cases he : x = z
  · subst z
    simp [N_apply,h,h']
  simpa [N_apply,hz,Ne.symm he,Finset.erase_insert_of_ne he,insert_comm] using
    hf (insert z H) (S.erase z) x (by simp [he,h]) (by simp [h'])

theorem Fresh.sub (hf : Fresh u F) (hg : Fresh u G) : Fresh u (F-G) := by
  intro H S x hx hy
  simp only [Pi.sub_apply, hf H S x hx hy, hg H S x hx hy]
  ring

theorem Fresh.smul (hf : Fresh u F) (c : ℂ) : Fresh u (c • F) := by
  intro H S x hx hy
  simp only [Pi.smul_apply, smul_eq_mul, hf H S x hx hy]
  ring

theorem Fresh.diff (hf : Fresh u F) (z : Fin n) : Fresh u (D u z F) :=
  (hf.step z).sub (hf.smul (u z))

theorem Fresh.eval (hf : Fresh u F) {H S : Site n} {x : Fin n} (hx : x ∉ H)
    (hs : x ∉ S) : D u x F H S =
    (delta u x : ℂ) * F (insert x H) S - u x * F H (insert x S) := by
  rw [D_apply, N_apply, if_neg hx, erase_eq_of_notMem hs, hf H S x hx hs]
  simp only [delta, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

end Shift

end

end SteinerMaxima
