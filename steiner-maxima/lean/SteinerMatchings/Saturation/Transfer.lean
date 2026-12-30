module

public import SteinerMatchings.Saturation.Power

@[expose] public section

/-! Removing the amplitudes without losing the inverse-order precision. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

theorem row_amplitude_lower (ha : ∀ z, 1 / 2 ≤ amplitude v z) (x : Word d n) :
    1 ≤ (2 : ℝ)^d * rowAmplitude v x := by
  have he (i : Fin d) : 1 ≤ 2 * amplitude v (x i) := by linarith [ha (x i)]
  have hh := prod_le_prod₀ (s := univ) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    (fun i _ => he i)
  simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, one_pow, rowAmplitude] using hh

theorem unweight {q : Table d n} (hq : DistinctLaw q) (ha : ∀ z, 1 / 2 ≤ amplitude v z) :
    (∑ x, q x * rowError v x) ≤ (2 : ℝ)^d * weighted q v := by
  rw [weighted, mul_sum]
  apply sum_le_sum
  intro x _
  have hx : 0 ≤ q x * rowError v x := mul_nonneg (hq.nonneg x) (sq_nonneg _)
  exact (le_mul_of_one_le_left hx (row_amplitude_lower ha x)).trans_eq (by ring)

theorem phase_cost (hm : Margin d η γ) {q : Table d n} (hq : DistinctLaw q)
    (hc : 1 / 2 ≤ distinctPart d n) (ha : ∀ z, 1 / 2 ≤ amplitude v z)
    (hl : loss q v ≤ 8 * d * γ) : (n : ℝ) * (∑ x, q x * rowError v x) ≤ η := by
  have hw : (n : ℝ) * weighted q v ≤ 4 * loss q v := by
    have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg n) (weighted_nonneg hq v))
    unfold loss
    linarith
  calc
    _ ≤ (n : ℝ) * ((2 : ℝ)^d * weighted q v) :=
      mul_le_mul_of_nonneg_left (unweight hq ha) (Nat.cast_nonneg _)
    _ = (2 : ℝ)^d * ((n : ℝ) * weighted q v) := by ring
    _ ≤ (2 : ℝ)^d * (4 * (8 * d * γ)) :=
      mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity)
    _ ≤ η := by linarith [hm.block]

theorem near_amplitude (hv : energy v = 1) (hm : Margin d η γ) (he : 0 < η)
    (hz : 1 - 2 * γ ≤ modulusProduct v) :
    (∀ x, ‖Directions.phase v x - Directions.scaled v x‖ ≤ η) ∧
    (∀ x, 1 / 2 ≤ amplitude v x) := by
  constructor
  · intro x
    rw [phase_distance, ← sq_le_sq₀ (abs_nonneg _) he.le, sq_abs]
    exact (point_deviation hv hm hz x).trans hm.point
  · intro x
    nlinarith [point_deviation hv hm hz x, hm.small]

theorem power_step (d : ℕ) : PowerStep d := by
  intro n k δ η γ ε E v hs hm he hδ hε hk hE hv hc
  have hq := Design.genuine hs.dim hs.dn hE
  have hb := base_nonneg hv
  have ht := pow_nonneg hb k
  have hl := loss_nonneg hq v
  have hp := power_budget hs hk hb hl hc.bound
  have hu := power_upper hs hm hδ ht hl hp
  have hz := modulus_nonneg v
  have hz' := modulus_le hv.unit
  have hu' := purity_le hs.order v
  constructor
  · rw [charge_norm hv]
    exact (product_upper ht hz hz' hu').trans (by linarith)
  · intro hr
    have ha := hr.trans (Complex.re_le_norm _)
    rw [charge_norm hv] at ha
    obtain ⟨hb', hZ, hU⟩ := factors_lower hm.pos.le ht (by linarith) hz hz'
      (purity_nonneg v) hu' ha
    obtain ⟨hp', hmin⟩ := near_amplitude hv.unit hm he hZ
    refine ⟨phase_unit v, hp', ?_, phase_cost hm hq hc.mass hmin (power_loss hs hm hδ hb' hl hp)⟩
    rw [← le_div_iff₀ hs.npos]
    exact le_trans (by linarith [hm.mean]) hU

end

end SteinerMatchings.Saturation
