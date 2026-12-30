module

public import SteinerMatchings.Localization.Product

@[expose] public section

/-! Deformation of the graph and uniform localization for bounded degrees. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real MeasureTheory

namespace Localization

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
  {Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β}
  {δ ρ η α a K C : ℝ} {d m e : ℕ} {F G P : Vec ι → ℂ}
variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {f : σ → Vec ι → ℂ}

theorem Control.decay (h : Control Q) (g : Scale δ ρ η α a K d m) (z : Vec ι) :
    let w := inCoords (deform (cubic Q a) (α^2))
    let p := displacement (cubic Q a) (writeVec z)
    ‖Complex.exp (-(∑ i, z i * conj (w z i))) * barJac (bar ∘ w) z‖ ≤
      exp (-‖p‖^2-ρ*α^2*‖writeVec z‖^2) *
        ((α^2)^Fintype.card ι * exp (-((1-3*ρ)*α^2)*energy z)) := by
  intro w p
  have ha := g.a_pos
  have hα := g.α_pos
  have hr := g.toGaps.rpos
  have hs : 0 < α^2 := by positivity
  have hb := (h.toPositiveSquare.positive ha.le).density_weight
    (h.toPositiveSquare.symmetric _) hs (pow_le_one₀ hα.le g.α_unit)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) ha.le) (h.trace ha.le) z
  refine hb.trans ?_
  have he : 6*a / (α^2)^2 = ρ * α^2 := by rw [g.curvature]; field_simp
  rw [he,norm_write_sq,mul_assoc,mul_left_comm _ ((α^2)^Fintype.card ι)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← exp_add,← exp_add,exp_le_exp]
  change -(α^2 - ρ*α^2)*energy z + -‖p‖^2 ≤ _
  linarith only [mul_nonneg (mul_nonneg hr.le hs.le) (energy_nonneg z)]

theorem Factors.dominated (hf : Factors Q d m δ K C G P deg f)
    (h : Control Q) (g : Scale δ ρ η α a K d m) (hc : 0 ≤ C) (z : Vec ι) :
    ‖deformed G P (inCoords (deform (cubic Q a) (α^2))) z‖ ≤
      (C * ((m.factorial : ℝ) * (1-δ/2)^m) * (α^2)^Fintype.card ι) *
        exp (-((1-3*ρ)*α^2)*energy z) := by
  rw [deformed, mul_assoc _ (Complex.exp _), norm_mul, norm_mul, Complex.norm_conj]
  refine (mul_le_mul_of_nonneg_left (h.decay g z) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc _ ((α^2)^Fintype.card ι)]
  exact mul_le_mul_of_nonneg_right (hf.pair h g hc (writeVec z)) (by positivity)

theorem mass (g : Scale δ ρ η α a K d m) (hc : 0 ≤ C) {N : ℕ} (hN : N ≤ 4*m) :
    (C * ((m.factorial : ℝ) * (1-δ/2)^m) * (α^2)^N) * (π / ((1-3*ρ)*α^2))^N ≤
      (π^N * (m.factorial:ℝ)) * (C * (1-δ/4)^m) := by
  have hs := g.α_pos
  have hp := g.toGaps.rate
  have hu : α^2 * (π / ((1-3*ρ)*α^2)) = π / (1-3*ρ) := by field_simp
  rw [mul_assoc _ ((α^2)^N), ← mul_pow, hu, div_pow]
  calc
    _ = (π^N * (m.factorial:ℝ)) * (C * ((1-δ/2)^m / (1-3*ρ)^N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.toGaps.mass hN) hc) (by positivity)

/-- Normalization by the total factorial. -/
def bracket (m : ℕ) (G P : Vec ι → ℂ) : ℂ :=
  (∫ z, original G P z) / ((π:ℂ)^Fintype.card ι * (m.factorial:ℂ))

theorem Factors.localized (hf : Factors Q d m δ K C G P deg f)
    (h : Control Q) (g : Scale δ ρ η α a K d m) (hc : 0 ≤ C)
    (hN : Fintype.card ι ≤ 4*m) (pG : Contour.Poly G) (pP : Contour.Poly P) :
    ‖bracket m G P‖ ≤ C * (1-δ/4)^m := by
  have hp := g.toGaps.rate
  have hs := pow_pos g.α_pos 2
  have hM : 0 < (m.factorial:ℝ) := by positivity
  rw [bracket,← Complex.ofReal_natCast,norm_div,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos pi_pos,abs_of_pos hM,div_le_iff₀ (by positivity),mul_comm _ (π^_ * _)]
  rw [(h.toPositiveSquare.positive g.a_pos.le).integral (cubic_growth _ _) hs
    (pow_le_one₀ g.α_pos.le g.α_unit) pG pP]
  refine (norm_integral_le_of_norm_le
    ((gaussian_integrable (ι := ι) (mul_pos hp hs)).const_mul _)
    (Filter.Eventually.of_forall (hf.dominated h g hc))).trans ?_
  rw [integral_const_mul, gaussian_mass (mul_pos hp hs)]
  exact mass g hc hN

/-- Uniform in the dimensions, the number of factors, and all their coefficients. -/
theorem localization (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ K) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ {ι β σ : Type} [Fintype ι] [Fintype β] [Fintype σ] [DecidableEq ι],
    ∀ {Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β} {C : ℝ} {G P : Vec ι → ℂ}
      {deg : σ → ℕ} {f : σ → Vec ι → ℂ},
    Factors Q d m δ K C G P deg f → Control Q → 0 ≤ C → Fintype.card ι ≤ 4*m →
    Contour.Poly G → Contour.Poly P → ‖bracket m G P‖ ≤ C * (1-δ/4)^m := by
  obtain ⟨M,hM⟩ := choose_scale hδ hδ' hd hk
  refine ⟨M,?_⟩
  intro m hm ι β σ _ _ _ _ Q C G P deg f hf h hc hN pG pP
  obtain ⟨ρ,η,α,a,g⟩ := hM m hm
  exact hf.localized h g hc hN pG pP

end Localization

end

end SteinerMatchings
