module

public import BlockLaws.Model.Scale
public import BlockLaws.Transform.Statement
public import BlockLaws.Model.Target
public import BlockLaws.Gaussian.Conclusion
public import BlockLaws.Transform.Inversion
public import BlockLaws.Transform.Average
public import BlockLaws.Tilt.Statement

@[expose] public section

namespace BlockLaws.Transform

open Finset

variable {n D i j k : ℕ}

noncomputable section

open Gaussian Model MeasureTheory

variable {ι : Type} [Fintype ι] {r : Colour k → ℝ} {M : Matrix ι ι ℝ}
  {F : Fin n → Colour k → ι → ℝ} {w t y : ι → ℝ}

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}
  {f : Ω → Fin n → Colour k → ι → ℝ} {E : Ω → Paint n k → Prop}

variable {η H b B : ℝ}

variable [DecidableEq ι]

/-- The factor used to absorb uniform bounds outside the ellipsoid. -/
def cost (ι : Type) [Fintype ι] (B : ℝ) : ℝ :=
  ((2 * Real.pi) * ((Fintype.card ι : ℝ) + 1) * B) ^ Fintype.card ι

def mainTerm (M : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ :=
  Real.exp (-q M w / 2) * Tilt.base M

theorem undo (M : Matrix ι ι ℝ) (w : ι → ℝ) {a P : ℝ}
    (h : |volumeFactor ι * Real.exp (q M w / 2) * P - normal M| ≤ a * normal M) :
    |P - mainTerm M w| ≤ a * mainTerm M w := by
  have hh : 0 < volumeFactor ι * Real.exp (q M w / 2) :=
    mul_pos (volumeFactor_pos ι) (Real.exp_pos _)
  have he : volumeFactor ι * Real.exp (q M w / 2) * mainTerm M w = normal M := by
    have hv := (volumeFactor_pos ι).ne'
    rw [mainTerm,neg_div,Real.exp_neg,Tilt.base]
    change volumeFactor ι * Real.exp (q M w / 2) *
      ((Real.exp (q M w / 2))⁻¹ * (normal M / volumeFactor ι)) = _
    have hex := (Real.exp_pos (q M w / 2)).ne'
    field_simp
  apply le_of_mul_le_mul_left _ hh
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh,mul_sub,he,mul_left_comm _ a,he]
  exact h

theorem relative (hm : M.PosDef) (ht : M.mulVec w = y)
    (h : ∀ a, p a ≠ 0 → ∀ Z, Detects (total (f a) Z - y) (E a Z))
    (hη : 0 ≤ η) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hc : {t | q M t ≤ H ^ 2} ⊆ cube ι)
    (hi : ∀ t, q M t ≤ H ^ 2 →
      ‖mixture M r p f w t - (Real.exp (-q M t / 2) : ℂ)‖ ≤ η * Real.exp (-q M t / 2))
    (ho : ∀ t ∈ cube ι, H ^ 2 < q M t → ‖mixture M r p f w t‖ ≤ b)
    (hB : 1 ≤ B) (hentry : ∀ i j, |M i j| ≤ B) :
    |avg p (fun a => mass (iid r) (E a)) - mainTerm M w| ≤
      (η + (2 : ℝ) ^ Fintype.card ι * Real.exp (-(H ^ 2) / 4) + b * cost ι B) *
        mainTerm M w := by
  apply undo
  have hi' := cube_error_relative hm (mix_continuous M r p f w)
    hη hb hH hc hi ho hB hentry
  rw [inverse_mixture ht h, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at hi'
  exact hi'

end
end BlockLaws.Transform
