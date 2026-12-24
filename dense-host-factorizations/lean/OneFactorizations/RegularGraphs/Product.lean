module

public import OneFactorizations.Entropy.Evaluation

@[expose] public section

/-!
# The product of the expectations

The asymptotics of `P_d` uses the number of regular graphs of the middle degree `n` on `2n` vertices
(`MiddleDegree.tendsto_dlt`).
-/

namespace OneFactorizations.RegularGraphs

open Finset Filter OneFactorizations.Entropy
open scoped Classical Topology

noncomputable section

/-- The asymptotics of the product `P_d`, from the dense expansion and the number of regular graphs of the
middle degree in the form `dlt → 0`. -/
theorem productAsymptotic_of_dlt (hD : DenseExpansion) (hm : Tendsto dlt atTop (𝓝 0)) :
    ProductAsymptotic := by
  have h2 : Tendsto (fun n => stirR (2 * n)) atTop (𝓝 0) :=
    tendsto_stirR.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have h := ((((((tendsto_stirR.sub h2).add tendsto_logPart).add tendsto_C1term).add
    tendsto_C2term).sub hm).add (tendsto_Eterm hD))
  simp only [sub_zero, add_zero] at h
  have hlog : Tendsto (fun n => Real.log (Pz (2 * n) (dg n) / mainTerm n)) atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact (log_ratio hn).symm
  have he := (Real.continuous_exp.tendsto 0).comp hlog
  rw [Real.exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Real.exp_log (div_pos (Pz_pos hn le_rfl) (mainTerm_pos hn))

end

end OneFactorizations.RegularGraphs
