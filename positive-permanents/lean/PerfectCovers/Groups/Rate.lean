module

public import PerfectCovers.Groups.Near
public import PerfectCovers.Upper.Factors

@[expose] public section

/-! The relative error for perfect covers obtained from the near-transversal estimate. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

theorem change_main {x F u E C t : ℝ} (hf : 0 ≤ F) (hc : 0 < C) (ht : 0 < t)
    (he : 1/2 ≤ E) (hl : E ≤ u) (hu : u ≤ 1) (hd : u ≤ E + 1/t)
    (hx : |x - F*u| ≤ C/t * (F*u)) :
    |x - F*E| ≤ 2*(C+1)/t * (F*E) := by
  have hh : |F*u - F*E| ≤ F * (1/t) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hf,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact mul_le_mul_of_nonneg_left (by linarith) hf
  calc
    _ ≤ |x - F*u| + |F*u - F*E| := abs_sub_le _ _ _
    _ ≤ C/t * F + F * (1/t) :=
      add_le_add (hx.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hf hu)
        (by positivity))) hh
    _ = (C+1)/t * F := by ring
    _ ≤ ((C+1)/t * F) * (2*E) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

theorem transfer_near : TransferNear := by
  intro n hn C hC x hx
  let E := Real.exp (-(1:ℝ)/2)
  let u := Real.exp (-(((n-1:ℕ):ℝ)^2)/(2*(n:ℝ)^2))
  have hp : (0:ℝ) < n := by positivity
  have he : 1/2 ≤ E := by unfold E; linarith [Real.add_one_le_exp (-(1:ℝ)/2)]
  have hu : u ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hl : E ≤ u := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (n-1))
      (Nat.cast_le.mpr (Nat.sub_le n 1)) 2
    unfold E u
    rw [Real.exp_le_exp,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hf : 0 ≤ latinFactor n (n-1) := (latinFactor_pos (by omega)).le
  have hm : (n:ℝ) * latinTop n = latinFactor n (n-1) * E := by
    rw [latinTop,Upper.latin_factor hn]
    unfold E
    ring
  have ht := change_main hf hC (Real.sqrt_pos.mpr hp) he hl hu (Upper.latin_exp hn) hx
  unfold RelativeEstimate
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = |(n:ℝ)*x - latinFactor n (n-1)*E| := by
      rw [← hm,← mul_sub,abs_mul,abs_of_pos hp]
    _ ≤ 2*(C+1)/Real.sqrt n * (latinFactor n (n-1)*E) := ht
    _ = _ := by rw [← hm]; ring

theorem sharp_of_rate (hr : AdmissibleEstimate) : AdmissibleSharp := by
  intro δ hδ
  obtain ⟨K,hK,N,hN,h⟩ := hr
  obtain ⟨M,hM⟩ := exists_nat_gt ((K/δ)^2)
  refine ⟨max N M,by omega,?_⟩
  intro n hn A hA
  have hp : 0 < n := by omega
  have hs := Real.sqrt_le_sqrt (hM.le.trans (Nat.cast_le.mpr (show M ≤ n by omega)))
  rw [Real.sqrt_sq (by positivity)] at hs
  have hu : K/Real.sqrt n ≤ δ := by
    exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀' hδ).mp hs)
  exact (h n (by omega) A hA).trans (mul_le_mul_of_nonneg_right hu
    (by unfold latinTop latinFactor NearTransversals.falling; positivity))

end

end PerfectCovers.Groups
