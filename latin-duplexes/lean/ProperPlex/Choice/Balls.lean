module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ByContra

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

variable {H : Type} [AddCommGroup H] [Fintype H]

/-- A ball of radius zero contains the origin. Radii can be added under subtraction. -/
structure Balls (H : Type) [AddCommGroup H] where
  mem : ℕ → H → Prop
  origin : ∀ i, mem i 0
  mono : ∀ {i j x}, i ≤ j → mem i x → mem j x
  sub : ∀ {i j x y}, mem i x → mem j y → mem (i+j) (x-y)

namespace Balls

variable (R : Balls H)

theorem neg {i x} (hx : R.mem i x) : R.mem i (-x) := by
  simpa using R.sub (R.origin 0) hx

theorem add {i j x y} (hx : R.mem i x) (hy : R.mem j y) : R.mem (i+j) (x+y) := by
  simpa using R.sub hx (R.neg hy)

open scoped Classical in
noncomputable def level (i : ℕ) : Finset H := univ.filter (R.mem i)

@[simp] theorem mem_level {i x} : x ∈ R.level i ↔ R.mem i x := by
  classical
  simp [level]

theorem card_pos (i : ℕ) : 0 < (R.level i).card :=
  Finset.card_pos.mpr ⟨0,R.mem_level.mpr (R.origin i)⟩

private theorem slow_growth_aux (a : ℕ → ℕ) (h0 : 0 < a 0) (L : ℕ)
    (h : a (4 * L) < 2 ^ L) : ∃ i < 4 * L, 4 * a (i + 1) ≤ 5 * a i := by
  by_contra! hbad
  have he (j : ℕ) (hj : j ≤ L) : 2 ^ j ≤ a (4*j) := by
    induction j with
    | zero => simpa using (Nat.succ_le_iff.mpr h0)
    | succ j ih =>
      have h₀ := hbad (4*j) (by omega)
      have h₁ := hbad (4*j+1) (by omega)
      have h₂ := hbad (4*j+2) (by omega)
      have h₃ := hbad (4*j+3) (by omega)
      rw [pow_succ, show 4 * (j+1) = 4*j+4 by omega]
      change 5 * a (4*j+1) < 4 * a (4*j+2) at h₁
      change 5 * a (4*j+2) < 4 * a (4*j+3) at h₂
      change 5 * a (4*j+3) < 4 * a (4*j+4) at h₃
      specialize ih (by omega)
      omega
  exact h.not_ge (he L le_rfl)

theorem slow_growth {L : ℕ} (h : Fintype.card H < 2 ^ L) :
    ∃ i < 4 * L, 4 * (R.level (i + 1)).card ≤ 5 * (R.level i).card :=
  slow_growth_aux (fun i => (R.level i).card) (R.card_pos 0) L
    (lt_of_le_of_lt (card_le_univ _) h)

end Balls

/-- An explicitly indexed square character table. -/
structure Characters (H : Type) [AddCommGroup H] [Fintype H] where
  phase : H → H → ℂ
  norm : ∀ a x, ‖phase a x‖ = 1
  trivial : ∀ x, phase 0 x = 1
  add : ∀ a x y, phase a (x+y) = phase a x * phase a y
  neg : ∀ a x, phase a (-x) = conj (phase a x)
  cancel : ∀ x, x ≠ 0 → ∑ a, phase a x = 0

end ProperPlex.Transfer
