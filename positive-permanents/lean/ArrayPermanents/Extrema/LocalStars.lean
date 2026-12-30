module

public import ArrayPermanents.Extrema.LocalAverage

@[expose] public section

/-! The change at a prescribed letter, uniformly and in total variation. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

open Real

variable {i : Fin d} {p : Coord d n} {B : ℝ}

def localConstant (d : ℕ) (C : ℝ) :=
  d*(d*2^d*C + C + 2*C) + 4*(globalConstant d C + 2*C)

theorem star_term (h : Input w U (phase a χ) C) (hi : p.1 ≠ i)
    (hB : 1/(n:ℝ) ≤ B) (hB' : √(rate w a p / n) ≤ B) (R : Finset (Fin d)) (hR : R ⊆ univ.erase p.1) :
    ‖moment w (star p) (fun x => monomial (phase a χ) x * row (error U (phase a χ)) i x *
      factors (error U (phase a χ)) R x)‖ ≤ (d*2^d*C+C+2*C)*B := by
  let v := phase a χ
  let e := error U v
  let f := fun x => monomial v x * row e i x
  have hp : 0 ≤ C := by linarith [h.cap]
  have hb : 0 ≤ B := le_trans (by positivity) hB
  have hC : C / n ≤ C*B := by simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hB hp
  have hu (j : Fin d) (hj : j ∈ R) :
      ∑ x ∈ star p, toss w x * (‖f x‖ * ‖row e j x‖) ≤ C/n := by
    have ht (x : Cell d n) : ‖f x‖ = ‖row e i x‖ := by
      unfold f
      rw [norm_mul,monomial_flat (phase_flat a χ),one_mul]
    simp only [ht]
    exact (cs h.valid _ _ (h.star_square p hi)
      (h.star_square p (mem_erase.mp (hR hj)).1.symm)).trans_eq (Real.mul_self_sqrt (by positivity))
  have hs := mixed_sum h.valid f e h.error_sup R (by positivity) hu
  have hd : ∑ x ∈ star p, toss w x * (‖drift v x‖ * ‖row e i x‖) ≤ 2*C*B := by
    refine (cs h.valid _ _ (drift_l2 h.valid a χ (star p)) (h.star_square p hi)).trans ?_
    change √(4*rate w a p) * √(C/n) ≤ _
    rw [← sqrt_mul (by have := rate_nonneg h.valid a p; positivity),
      show 4*rate w a p * (C/n) = 4*C*(rate w a p/n) by ring,
      sqrt_mul (by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show √(4:ℝ) = 2 by norm_num]
    exact mul_le_mul (by linarith [sqrt_cap h.cap]) hB' (sqrt_nonneg _) (by positivity)
  have he := (weighted_drift h.valid (row e i) v (star p)).trans
    (add_le_add ((h.star_bias p hi).trans hC) hd)
  refine ((norm_le_norm_sub_add _ _).trans (add_le_add hs he)).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ (d:ℝ)*2^d)
  linarith

theorem projected_star (h : Input w U (phase a χ) C) (hc : cost w a ≤ C)
    (hB : 1/(n:ℝ) ≤ B) (hB' : √(rate w a p / n) ≤ B) :
    ‖ratio U (phase a χ) p - center w (phase a χ) p‖ ≤ localConstant d C * B := by
  let v := phase a χ
  let R := univ.erase p.1
  let r := main U v (level w U)
  let z := ratio U v p
  let D := center w v p
  let L : ℝ := d*2^d*C+C+2*C
  have hp : 0 ≤ C := by linarith [h.cap]
  have hb : 0 ≤ B := le_trans (by positivity) hB
  have he : ‖r*(1+z) - (1+D)‖ ≤ d*(L*B) := by
    have hh := signed_sum w (star p) (monomial v) (error U v) R
      (by unfold L; positivity : 0 ≤ L*B) (fun i hi T ht =>
        star_term h (mem_erase.mp hi).1.symm hB hB' T (ht.trans (erase_subset _ _)))
    unfold v R at hh
    rw [h.conditional,moment_drift,star_total (by have := h.degree; omega) h.peak.size h.valid,
      Complex.ofReal_one] at hh
    exact hh
  have hg : ‖r-1‖ ≤ (globalConstant d C + 2*C)*B := by
    refine (projected_bound h hc).trans ?_
    have hh : 0 ≤ globalConstant d C + 2*C := by unfold globalConstant spread; positivity
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hB hh
  have hz : z-D = (r*(1+z) - (1+D)) - (r-1)*(1+z) := by ring
  change ‖z-D‖ ≤ _
  rw [hz]
  have ht : ‖(r-1)*(1+z)‖ ≤ (globalConstant d C+2*C)*B*4 := by
    rw [norm_mul]
    exact mul_le_mul hg (h.ratio_le p) (norm_nonneg _) ((norm_nonneg _).trans hg)
  exact (norm_sub_le _ _).trans ((add_le_add he ht).trans_eq (by unfold localConstant L; ring))

theorem uniform_star (h : Input w U (phase a χ) C) (hc : cost w a ≤ C) (p : Coord d n) :
    ‖ratio U (phase a χ) p - center w (phase a χ) p‖ ≤ localConstant d C / √n := by
  rw [show localConstant d C / √n = localConstant d C * (1/√n) by ring]
  refine projected_star h hc (inv_sqrt h.peak.size 1 zero_le_one) ?_
  rw [← sqrt_one,← sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right
    (rate_le (by have := h.degree; omega) h.peak.size h.valid a p) (Nat.cast_nonneg _))

theorem summable_star (h : Input w U (phase a χ) C) (hc : cost w a ≤ C) (p : Coord d n) :
    ‖ratio U (phase a χ) p - center w (phase a χ) p‖ ≤
      localConstant d C * (rate w a p + 1/n) := by
  have hr := rate_nonneg h.valid a p
  refine projected_star h hc (le_add_of_nonneg_left hr) ?_
  rw [show rate w a p / n = rate w a p * (1/n) by ring]
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (rate w a p - 1/n)]⟩

end Local

end

end ArrayPermanents.Extrema
