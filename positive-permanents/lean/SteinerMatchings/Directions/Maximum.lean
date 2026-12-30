module

public import SteinerMatchings.Directions.Comparison

@[expose] public section

/-! Maximization on a compact projective cap. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}
variable {w : Table d n}

def cap (z : Vec (Fin n)) := {v | energy v = 1 ∧ 1/2 ≤ ‖herm z v‖}

theorem compact (z : Vec (Fin n)) : IsCompact (cap z) := by
  apply (isCompact_closedBall (0 : Vec (Fin n)) 1).of_isClosed_subset
  · have hc : Continuous (fun v => ‖herm z v‖) := by unfold herm; fun_prop
    have hu : Continuous (fun v : Vec (Fin n) => energy v) := by unfold energy; fun_prop
    exact (isClosed_eq hu continuous_const).inter (isClosed_le continuous_const hc)
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hh : ‖v i‖^2 ≤ energy v := single_le_sum (f := fun i => ‖v i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  exact hh.trans_eq hv.1

def Maximum (w : Table d n) (z v : Vec (Fin n)) : Prop :=
  ∀ y ∈ cap z, ‖Laws.form w y‖ ≤ value w v

theorem attained (w : Table d n) (hd : 0 < d) (hz : energy z = 1) :
    ∃ v ∈ cap z, Laws.form w v = (value w v : ℂ) ∧ Maximum w z v ∧
      ‖Laws.form w z‖ ≤ value w v := by
  have h₀ : z ∈ cap z := ⟨hz,by rw [herm_self,hz]; norm_num⟩
  have hc : Continuous (fun v => ‖Laws.form w v‖) := by unfold Laws.form evaluate; fun_prop
  obtain ⟨x,hx,hm⟩ := (compact z).exists_isMaxOn ⟨z,h₀⟩ hc.continuousOn
  obtain ⟨c,hc',he⟩ := rotate w hd x
  have hv : value w (c • x) = ‖Laws.form w x‖ := by rw [value,he,Complex.ofReal_re]
  refine ⟨c • x,⟨?_,?_⟩,by rw [he,hv],?_,?_⟩
  · rw [energy_smul,hc',hx.1,one_pow,mul_one]
  · rw [herm_right,norm_mul,hc',one_mul]
    exact hx.2
  · intro y hy
    exact (hm hy).trans_eq hv.symm
  · exact (hm h₀).trans_eq hv.symm

end Directions

end

end SteinerMatchings
