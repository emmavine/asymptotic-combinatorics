module

public import PermutationDecompositions.Local.Directed
public import Decomp.Host

@[expose] public section

/-! Both orientations and the normalized adjacency matrix. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp

namespace Local

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {H K : ℝ}

variable {U S T : Finset V} {R : V → V → Prop}

def rect (G : SimpleGraph V) (S T : Finset V) (f g : V → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then f x * g y else 0

theorem cover (h : Orientation G U K R) (hS : S ⊆ U) (hT : T ⊆ U) (f g : V → ℝ) :
    |rect G S T f g| ≤ form S T R f g + form T S R g f := by
  rw [form_eq,form_eq,sum_comm (s := T), ← sum_add_distrib]
  unfold rect
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  rw [← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro y hy
  by_cases ha : G.Adj x y
  · rw [if_pos ha,abs_mul]
    rcases h.covers x (hS hx) y (hT hy) ha with e|e
    · rw [if_pos e]
      exact le_add_of_nonneg_right (by split <;> positivity)
    rw [if_pos e,mul_comm |g y|]
    exact le_add_of_nonneg_left (by split <;> positivity)
  rw [if_neg ha,abs_zero]
  split_ifs <;> positivity

include M in
theorem rectangle (h : Orientation G U K R) (hS : S ⊆ U) (hT : T ⊆ U) (f g : V → ℝ) :
    (rect G S T f g)^2 ≤ 4 * K * (Fintype.card A : ℝ) *
      (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2 := by
  have h1 := directed M h S T f g
  have h2 := directed M h T S g f
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (cover h hS hT f g) 2
  rw [sq_abs] at h3
  apply h3.trans
  nlinarith only [h1,h2,sq_nonneg (form S T R f g - form T S R g f)]

theorem normalize (G : SimpleGraph V) (d : ℕ) (S T : Finset V) (f g : V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ T, walkMatrix G d x y * f x * g y = rect G S T f g / d := by
  simp only [rect,sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold walkMatrix
  split <;> ring

end Local

end

end PermutationDecompositions
