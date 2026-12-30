module

public import RainbowMatchings.Orders.Log
public import RainbowMatchings.Local.Recurrence

@[expose] public section

/-! The initial identities used in the expansion, including order zero. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Local

namespace Orders

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

theorem first_two (hn : 4 ≤ n) (h : Factorization s χ) : b s χ 0 = 1 ∧ b s χ 1 = 0 := by
  constructor
  · rw [← X_empty,X_zero,if_pos rfl]
  · have H := b_rec hn h 0
    simpa [Y_zero] using H

theorem log_first (hn : 4 ≤ n) (h : Factorization s χ) : logWeight s χ 1 = 0 := by
  obtain ⟨hb,h₁⟩ := first_two hn h
  have he := recovered (K:=0) (a:=fun _ => 0) hb (by omega)
    (fun j hj => by simp [Nat.eq_zero_of_le_zero hj,h₁]) 0 le_rfl
  simpa using he

theorem power_test (j k : ℕ) (u : ℝ) :
    (euler^[k]) (fun x => x^j) u = (j:ℝ)^k * u^j := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',funext ih,euler,((hasDerivAt_pow j u).const_mul _).deriv]
    cases j with
    | zero => simp [pow_succ]
    | succ j => simp only [Nat.succ_sub_one]; rw [pow_succ _ k,pow_succ u]; ring

theorem zeroth (w : ℕ → ℝ) :
    eulerValue 1 (profile 0 w) = Real.exp (w 2) := by
  simp [eulerValue,profile]

end Orders

end

end RainbowMatchings
