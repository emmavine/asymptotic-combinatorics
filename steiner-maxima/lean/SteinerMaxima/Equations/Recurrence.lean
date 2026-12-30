module

public import SteinerMaxima.Equations.Apply

@[expose] public section

/-! Factorially normalized line powers satisfy both recursions. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices

namespace Equations

variable {n : ℕ}
variable {t : Table n} {u : Phase n}

def X (u : Phase n) (t : Table n) (f : ℕ → ℂ) : ℕ → Stream n
  | 0 => fun b => f b • initial u
  | j+1 => ((j:ℂ)+1)⁻¹ • W t (X u t f j)

lemma X_zero (u : Phase n) (t : Table n) (f : ℕ → ℂ) (b : ℕ) :
    X u t f 0 b = f b • initial u := rfl

lemma X_next (u : Phase n) (t : Table n) (f : ℕ → ℂ) (j : ℕ) :
    X u t f (j+1) = ((j:ℂ)+1)⁻¹ • W t (X u t f j) := by rw [X]

lemma X_succ (u : Phase n) (t : Table n) (f : ℕ → ℂ) (j : ℕ) :
    ((j:ℂ)+1) • X u t f (j+1) = W t (X u t f j) := by
  rw [X, smul_inv_smul₀]
  exact_mod_cast Nat.succ_ne_zero j

lemma X_mark (h : Centered u t) (f : ℕ → ℂ) (j : ℕ) (x : Fin n) :
    M x (X u t f (j+1)) = V t x (X u t f j) := by
  have hw (F : Stream n) :
      M x (W t F) = V t x F + W t (M x F) := LinearMap.congr_fun (M_W h x) F
  have hadd (c : ℂ) (v : Stream n) : v + c • v = (1+c) • v := by rw [add_smul, one_smul]
  induction j with
  | zero =>
    have h0 : M x (X u t f 0) = 0 := by
      funext b H S
      rw [M_apply, X_zero]
      by_cases hs : x ∈ S
      · simp [hs, initial, ne_empty_of_mem hs]
      simp [hs]
    rw [X_next, map_smul, hw, h0]
    simp
  | succ j ih =>
    rw [X_next _ _ _ (j+1), map_smul, hw, ih,
      show W t (V t x (X u t f j)) = V t x (W t (X u t f j)) from
        LinearMap.congr_fun (V_comm t x).symm.eq _, ← X_succ, map_smul,
      hadd, show (1:ℂ)+((j:ℂ)+1) = ((j+1:ℕ):ℂ)+1 by push_cast; ring,
      inv_smul_smul₀]
    exact_mod_cast Nat.succ_ne_zero (j+1)

lemma X_fresh (u : Phase n) (t : Table n) (f : ℕ → ℂ) (j b : ℕ) :
    Fresh u (X u t f j b) := by
  induction j generalizing b with
  | zero => exact (fresh_initial u).smul _
  | succ j ih =>
    rw [X, Pi.smul_apply, W_apply]
    apply Fresh.smul
    exact fresh_sum _ _ fun _ _ => fresh_sum _ _ fun _ _ => fresh_sum _ _ fun a _ =>
      ((ih (b+len a)).wordN _).smul _

def Compatible (F : Field n) : Prop :=
  ∀ (H S : Site n) x, x ∈ H → x ∈ S → F H S = 0

lemma Compatible.word {F : Field n} (h : Compatible F) (l : List (Fin n)) :
    Compatible (act N l F) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    intro H S x hh hs
    rw [act_cons, Module.End.mul_apply, N_apply]
    split
    · rfl
    next hy =>
      exact ih _ _ x (mem_insert_of_mem hh) (mem_erase.mpr ⟨by rintro rfl; contradiction, hs⟩)

lemma X_compatible (u : Phase n) (t : Table n) (f : ℕ → ℂ) (j b : ℕ) :
    Compatible (X u t f j b) := by
  induction j generalizing b with
  | zero =>
    intro H S x _ hs
    simp [X_zero, initial, ne_empty_of_mem hs]
  | succ j ih =>
    intro H S x hh hs
    simp only [X_next _ _ _ j, Pi.smul_apply, W_apply, field_sum, smul_eq_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => sum_eq_zero fun z _ =>
      sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
    exact (ih (b+len a)).word _ H S x hh hs

theorem recurrence (h : Centered u t) (f : ℕ → ℂ) :
    Recurrence u t f (X u t f) := by
  refine ⟨X_zero u t f, X_fresh u t f, ?_, ?_, X_compatible u t f⟩
  · intro j b H S
    have e := congrArg (fun F : Stream n => F b H S) (X_succ u t f j)
    simpa only [Pi.smul_apply, smul_eq_mul, W_apply_D h, field_sum, freeRow, children] using e
  · intro j b H S x hh hs
    have e := congrArg (fun F : Stream n => F b H S) (X_mark h f j x)
    simp only [M_apply, if_pos hs, V_apply_D h _ b H S x hh hs] at e
    exact e

end Equations

end

end SteinerMaxima
