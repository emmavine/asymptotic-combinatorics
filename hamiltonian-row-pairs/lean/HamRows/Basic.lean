module

public import HamRows.Statement

/-!
# The limit law of theorem A is the case `m = n` of theorem B (a)
-/

@[expose] public section

namespace HamRows

open Filter Finset Intercalates ProbabilityTheory MeasureTheory
open scoped Topology

variable {n : ℕ}

theorem numHamFirst_self (F : Fin n → Equiv.Perm (Fin n)) : numHamFirst n F = numHam F := by
  classical
  unfold numHamFirst numHam
  refine congrArg card (filter_congr fun p _ => ?_)
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, p.2.2, h.2⟩⟩

theorem gaussian_scale {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (gaussianReal 0 (s ^ 2).toNNReal).real (Set.Iic x) = (gaussianReal 0 1).real (Set.Iic (x / s)) := by
  have e : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 (s ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (by rw [Real.coe_toNNReal _ (sq_nonneg s)]; rfl)
  rw [← e, map_measureReal_apply (measurable_const_mul s) measurableSet_Iic]
  congr 1
  ext y
  rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Iic, le_div_iff₀ hs, mul_comm]

theorem normal_of_rows (h : TheoremRowsNormal) : TheoremNormal := by
  intro x
  have e0 : 0 < Real.exp 1 / 2 := by positivity
  set s := √(Real.exp 1 / 2) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 e0
  have s2 : s ^ 2 = Real.exp 1 / 2 := Real.sq_sqrt e0.le
  have mu : ∀ n : ℕ, 0 < n → muRows n n = Real.exp 1 / 2 * n := fun n hn => by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold muRows; field_simp
  have lim : Tendsto (fun n : ℕ => muRows n n) atTop atTop := by
    refine (Tendsto.const_mul_atTop e0 tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (mu n hn).symm
  have main := h (fun n => n) (fun n => le_rfl) lim (x / s)
  rw [← gaussian_scale s0, s2] at main
  refine main.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  refine congrArg (prob n) (funext fun F => propext ?_)
  rw [numHamFirst_self, mu n hn, Real.sqrt_mul e0.le, ← hs, mul_comm s, ← div_div, div_le_div_iff_of_pos_right s0]

end HamRows
