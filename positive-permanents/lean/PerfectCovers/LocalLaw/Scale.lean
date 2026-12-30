module

public import PerfectCovers.LocalLaw.Costs

@[expose] public section

/-! Choosing the local cutoff before the number of exceptional stars. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

variable {B : ℕ} {η : ℝ} {E : Finset (Coord n)} {r : ℂ} {z : Point n}

def budget (C : ℝ) := 32*C*amp C

def price (C : ℝ) := exp (budget C) * exp (budget C) * (2*budget C+3)

theorem budget_pos (hc : 1 ≤ C) : 0 < budget C := by
  have hp := amp_pos hc
  have ht := one_pos.trans_le hc
  unfold budget
  positivity

theorem price_pos (hc : 1 ≤ C) : 0 < price C := by
  have hp := budget_pos hc
  unfold price
  positivity

structure Scale (n B : ℕ) (C η : ℝ) : Prop where
  hn : 0 < n
  hc : 1 ≤ C
  hp : 0 < η
  hs : η ≤ 1
  scalar : 13*C^2/√n ≤ η/3
  step : 2*amp C/√n ≤ η/3
  stars : (B:ℝ)*(2*amp C/√n) ≤ η/3
  multiple : 2*(B:ℝ)^2/√n ≤ η/3

theorem thresholds (hc : 1 ≤ C) (hp : 0 < η) (hs : η ≤ 1) (B : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Scale n B C η := by
  let D := 13*C^2+2*amp C+B*(2*amp C)+2*(B:ℝ)^2
  obtain ⟨N,hN⟩ := exists_nat_ge ((D/(η/3))^2)
  refine ⟨max 1 N,by omega,?_⟩
  intro m hm
  have hn : 0 < m := by omega
  have hl : D/(η/3) ≤ √m :=
    le_sqrt_of_sq_le (hN.trans (by exact_mod_cast (show N ≤ m by omega)))
  have ht : D/√m ≤ η/3 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  have hh {x : ℝ} (hx : x ≤ D) := (div_le_div_of_nonneg_right hx (sqrt_nonneg m)).trans ht
  have ha := amp_pos hc
  have hb : 0 ≤ (B:ℝ)*(2*amp C) := by positivity
  unfold D at hh
  refine ⟨hn,hc,hp,hs,hh ?_,hh ?_,?_,hh ?_⟩
  · linarith [sq_nonneg (B:ℝ)]
  · linarith [sq_nonneg (B:ℝ),sq_nonneg C]
  · rw [← mul_div_assoc]
    exact hh (by linarith [sq_nonneg (B:ℝ),sq_nonneg C])
  · linarith [sq_nonneg C]

namespace Scale
variable (s : Scale n B C η)
include s

theorem scalar_small (h : Estimates L (frequency a χ) a r z C) : ‖r-1‖ ≤ η :=
  h.bound.trans ((div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (by exact_mod_cast s.hn : (0:ℝ) < n)) (inv_order s.hn).2).trans
    (s.scalar.trans (by linarith [s.hp])))

theorem star_errors (hL : IsLatin L) (hE : E.card ≤ B)
    (h : Estimates L (frequency a χ) a r z C) :
    ∑ w ∈ E, ‖z w - star L (frequency a χ) w‖ ≤ η/3 := by
  refine (sum_le_sum (fun w _ => small_error s.hn hL h w)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ha := amp_pos s.hc
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hE : (E.card:ℝ) ≤ B)
    (by positivity)).trans s.stars

theorem amp_bound : 13*C^2 ≤ C*amp C := by
  have ha := mul_le_mul_of_nonneg_right s.hc (amp_pos s.hc).le
  unfold amp at ha ⊢
  linarith [sq_nonneg C]

theorem cell_cost : C ≤ C*amp C := le_mul_of_one_le_right
  (le_trans zero_le_one s.hc) (amp_ge s.hc)

end Scale

end Local

end

end PerfectCovers
