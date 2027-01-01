module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

noncomputable section

variable {V E : Type}

abbrev Envelope (V E : Type) := (E → ℝ) × (V → ℝ) × ℝ

def embedding (L : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (y : E → ℝ) :
    Envelope V E →ₗ[ℝ] (E → ℝ) where
  toFun x := x.1 + L x.2.1 + x.2.2 • y
  map_add' x x' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' t x := by
    simp [smul_add, smul_smul]

def hidden (V E : Type) : Submodule ℝ (Envelope V E) :=
  LinearMap.ker (LinearMap.fst ℝ (E → ℝ) ((V → ℝ) × ℝ))

def functional (V E : Type) (K : ℝ) : (hidden V E) →ₗ[ℝ] ℝ where
  toFun x := x.val.2.2 * K
  map_add' x y := by simp [add_mul]
  map_smul' t x := by simp [mul_assoc]

def cost (D : Finset E) (L : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (y : E → ℝ)
    (x : Envelope V E) : ℝ :=
  ∑ e ∈ D, |embedding L y x e|

variable (D : Finset E) (L : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (y : E → ℝ)

theorem cost_smul (t : ℝ) (ht : 0 < t) (x : Envelope V E) :
    cost D L y (t • x) = t * cost D L y x := by
  simp [cost, map_smul, abs_mul, abs_of_pos ht, Finset.mul_sum]

theorem cost_add (x z : Envelope V E) :
    cost D L y (x + z) ≤ cost D L y x + cost D L y z := by
  simp only [cost, map_add,Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

theorem cost_neg (x : Envelope V E) : cost D L y (-x) = cost D L y x := by
  simp [cost]

theorem cost_zero {x : Envelope V E} (h : embedding L y x = 0) : cost D L y x = 0 := by
  simp [cost, h]

theorem bound_functional {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ b, K ≤ ∑ e ∈ D, |y e - L b e|) (x : hidden V E) :
    functional V E K x ≤ cost D L y x := by
  let t := x.val.2.2
  change t*K ≤ _
  by_cases ht : 0 < t
  · have h₀ : x.val.1 = 0 := x.property
    let b := -(t⁻¹ • x.val.2.1)
    refine (mul_le_mul_of_nonneg_left (hd b) ht.le).trans ?_
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun e _ => ?_)
    rw [← abs_of_pos ht, ← abs_mul]
    congr 1
    simp [b, embedding, h₀, sub_eq_add_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne']
    dsimp [t]
    ring
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) hK).trans
      (sum_nonneg fun _ _ => abs_nonneg _)

end

end ProperPlex.Transfer
