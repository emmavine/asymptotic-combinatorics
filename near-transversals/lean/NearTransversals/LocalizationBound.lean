module

public import NearTransversals.Damping

@[expose] public section

/-!
# Uniform localization for powers of a cubic polynomial

The estimate includes a possible leftover linear factor. Only a
fixed gap is needed, with no restriction on the chosen finite type
except the cardinality bound in the final estimate.
-/

namespace NearTransversals.Prox

open Contour Real MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tensor ι}
    {H P L : Vec ι → ℂ} {m e : ℕ} {A C δ ρ η : ℝ}

theorem Gaps.sle (g : Gaps δ ρ η) : η^2 ≤ 1 :=
  pow_le_one₀ g.small.le g.unit

theorem Contractive.decay (h : Contractive T) (g : Gaps δ ρ η)
    (hm : 0 < m) (hr : ready ρ η m) (z : Vec ι) :
    let w := inCoords (endPoint T η (radius m))
    let p := displacement (field T η (radius m)) (writeVec z)
    ‖Complex.exp (-(∑ i, z i * conj (w z i))) * barJac (bar ∘ w) z‖ ≤
      (exp (-‖p‖^2-ρ*η^2*‖writeVec z‖^2) * exp (-(ρ*η^2*‖writeVec z‖^2))) *
        ((η^2)^Fintype.card ι * exp (-((1-3*ρ)*η^2)*energy z)) := by
  have hd := radius_pos hm
  have ha := strength_pos g.small hd
  have hs : 0 < η^2 := pow_pos g.small _
  have hb := (field_positive T g.small hd).density_weight
    (field_symmetric _ _ _) hs g.sle (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) ha.le)
      (h.trace ha.le) z
  let p := displacement (field T η (radius m)) (writeVec z)
  refine hb.trans ?_
  have he := g.exponent hm hr ‖p‖ ‖writeVec z‖
  rw [norm_write_sq] at he
  rw [mul_assoc, norm_write_sq, mul_left_comm _ ((η^2)^Fintype.card ι)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Located.dominated (h : Located T δ A C m e H P) (g : Gaps δ ρ η)
    (hm : 0 < m) (hr : ready ρ η m) (he : e ≤ 1)
    (hL : ∀ z, ‖L z‖ ≤ ‖writeVec z‖^e) (z : Vec ι) :
    ‖deformed (fun x => H x ^ m * L x) P (inCoords (endPoint T η (radius m))) z‖ ≤
      (C * (lowerMass A m * (1-δ/2)^m) * extraCost ρ η * (η^2)^Fintype.card ι) *
        exp (-((1-3*ρ)*η^2)*energy z) := by
  rw [deformed, mul_assoc _ (Complex.exp _), norm_mul, norm_mul, Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (h.ctrl.decay g hm hr z) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc _ ((η^2)^Fintype.card ι)]
  exact mul_le_mul_of_nonneg_right (h.factor g hm he hL (writeVec z)) (by positivity)

theorem Gaps.normalized_mass (g : Gaps δ ρ η) (hD : Fintype.card ι ≤ 4*m)
    (ha : 0 ≤ A) (hc : 0 ≤ C) :
    (C * (A * (1-δ/2)^m) * extraCost ρ η * (η^2)^Fintype.card ι) *
      (π / ((1-3*ρ)*η^2))^Fintype.card ι ≤
      (π^Fintype.card ι * A) * (C * extraCost ρ η * (1-δ/4)^m) := by
  have hs := g.small
  have hh := g.cost
  have hp := g.rate
  have hu : η^2 * (π / ((1-3*ρ)*η^2)) = π / (1-3*ρ) := by field_simp
  rw [mul_assoc _ ((η^2)^Fintype.card ι), ← mul_pow, hu, div_pow]
  calc
    _ = (π^Fintype.card ι * A) * (C * extraCost ρ η *
        ((1-δ/2)^m / (1-3*ρ)^Fintype.card ι)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (g.mass hD) (by positivity)) (by positivity)

/-- The analytic estimate before inserting the appropriate factorials. -/
theorem Located.integral (h : Located T δ A C m e H P) (g : Gaps δ ρ η)
    (hm : 0 < m) (hr : ready ρ η m) (he : e ≤ 1) (hD : Fintype.card ι ≤ 4*m)
    (pH : Contour.Poly H) (pL : Contour.Poly L) (pP : Contour.Poly P)
    (hL : ∀ z, ‖L z‖ ≤ ‖writeVec z‖^e) :
    ‖∫ z, original (fun x => H x ^ m * L x) P z‖ ≤
      (π^Fintype.card ι * lowerMass A m) * (C * extraCost ρ η * (1-δ/4)^m) := by
  have hp := g.rate
  have hs := pow_pos g.small 2
  have hd := radius_pos hm
  rw [(field_positive T g.small hd).integral (field_growth _ _ _) hs g.sle
    ((pH.pow m).mul pL) pP]
  refine (norm_integral_le_of_norm_le
    ((gaussian_integrable (ι := ι) (mul_pos hp hs)).const_mul _)
    (Filter.Eventually.of_forall (h.dominated g hm hr he hL))).trans ?_
  rw [integral_const_mul, gaussian_mass (mul_pos hp hs)]
  exact g.normalized_mass hD (lowerMass_nonneg A m) h.nonneg

/-- Both the tripartite and the one-space normalizations follow by
giving a lower bound for the factorial product. -/
theorem Located.normalized (h : Located T δ A C m e H P) (g : Gaps δ ρ η)
    (hm : 0 < m) (hr : ready ρ η m) (he : e ≤ 1) (hD : Fintype.card ι ≤ 4*m)
    (pH : Contour.Poly H) (pL : Contour.Poly L) (pP : Contour.Poly P)
    (hL : ∀ z, ‖L z‖ ≤ ‖writeVec z‖^e) {M : ℝ} (hM : 0 < M) (hb : lowerMass A m ≤ M) :
    ‖(∫ z, original (fun x => H x ^ m * L x) P z) / ((π:ℂ)^Fintype.card ι * (M:ℂ))‖ ≤
      C * extraCost ρ η * (1-δ/4)^m := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos, abs_of_pos hM,
    div_le_iff₀ (by positivity), mul_comm _ (π^_ * M)]
  have hc := h.nonneg
  have hh := g.cost
  have hd : 0 < 1-δ/4 := by linarith [g.le]
  exact (h.integral g hm hr he hD pH pL pP hL).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))

end

end NearTransversals.Prox
