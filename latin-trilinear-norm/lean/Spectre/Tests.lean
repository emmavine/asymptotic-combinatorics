module

public import Spectre.Statement
public import Discrepancy.Tests

/-!
# Exact tests of the definitions, `n ≤ 3`
-/

@[expose] public section


namespace Spectre

open Finset
open Discrepancy (cyc)

/-- For `n = 1` the form vanishes. -/
example (F : Fin 1 → Equiv.Perm (Fin 1)) (x y z : Fin 1 → ℝ) : tri F x y z = 0 := by
  have h : F 0 0 = 0 := Subsingleton.elim _ _
  simp [tri, h]

/-- For the group of order 2 and the character `(1, -1)`: the form is `4 = √2 ‖x‖ ‖y‖ ‖z‖`. -/
example : tri (cyc 1) ![1, -1] ![1, -1] ![1, -1] = 4 := by
  have h : ∀ r c : Fin 2, cyc 1 r c = r + c := fun r c => rfl
  have e : tri (cyc 1) ![1, -1] ![1, -1] ![1, -1] = ∑ r : Fin 2, ∑ c : Fin 2,
      (![1, -1] : Fin 2 → ℝ) r * (![1, -1] : Fin 2 → ℝ) c * (![1, -1] : Fin 2 → ℝ) (r + c) -
      (∑ r : Fin 2, (![1, -1] : Fin 2 → ℝ) r) * (∑ r : Fin 2, (![1, -1] : Fin 2 → ℝ) r) *
        (∑ r : Fin 2, (![1, -1] : Fin 2 → ℝ) r) / 2 := by
    have k : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    unfold tri; simp only [h]; rw [k]
  have s2 : ∀ f : Fin 2 → ℝ, ∑ i, f i = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have a : (0 : Fin 2) + 0 = 0 := rfl
  have b : (0 : Fin 2) + 1 = 1 := rfl
  have c : (1 : Fin 2) + 0 = 1 := rfl
  have d : (1 : Fin 2) + 1 = 0 := rfl
  rw [e, s2, s2, s2, s2, a, b, c, d]
  have u : (![1, -1] : Fin 2 → ℝ) 0 = 1 := rfl
  have v : (![1, -1] : Fin 2 → ℝ) 1 = -1 := rfl
  rw [u, v]
  norm_num

example : norm2 ![(1 : ℝ), -1] ^ 2 = 2 := by
  unfold norm2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  norm_num [Fin.sum_univ_two]

/-- For the cyclic square of order 3: one entry `(0, 0, 0)`, and the mean is `1/3`. -/
example : tri (cyc 2) ![1, 0, 0] ![1, 0, 0] ![1, 0, 0] = 2 / 3 := by
  have h : ∀ r c : Fin 3, cyc 2 r c = r + c := fun r c => rfl
  have e : tri (cyc 2) ![1, 0, 0] ![1, 0, 0] ![1, 0, 0] = ∑ r : Fin 3, ∑ c : Fin 3,
      (![1, 0, 0] : Fin 3 → ℝ) r * (![1, 0, 0] : Fin 3 → ℝ) c * (![1, 0, 0] : Fin 3 → ℝ) (r + c) -
      (∑ r : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) r) * (∑ r : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) r) *
        (∑ r : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) r) / 3 := by
    unfold tri; simp only [h]; norm_num
  rw [e]
  norm_num [Fin.sum_univ_three, Fin.ext_iff, Fin.val_add]

/-- Constant vectors: the centring is exact. -/
example : tri (cyc 2) ![1, 1, 1] ![1, 1, 1] ![1, 1, 1] = 0 := by
  have h : ∀ r c : Fin 3, cyc 2 r c = r + c := fun r c => rfl
  have d : ∀ s : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) s = 1 := by intro s; fin_cases s <;> rfl
  simp only [tri, d]
  norm_num [Fin.sum_univ_three]

end Spectre
