module

public import BlockLaws.Model.Scale
public import BlockLaws.Transform.Statement
public import BlockLaws.Model.Target
public import BlockLaws.Gaussian.Conclusion
public import BlockLaws.Transform.Inversion
public import BlockLaws.Transform.Average
public import BlockLaws.Tilt.Statement
public import BlockLaws.Transform.Relative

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

variable {K e : ℝ}

def ExpansionAt (K : ℝ) : Prop :=
  ∀ {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {M : Matrix ι ι ℝ} {H e : ℝ},
    M.PosDef → IsLaw r → centred r F → 1 ≤ H → 0 ≤ e → K * e * H ^ 2 ≤ 1 →
    (∀ x, |ss r F x - q M x| ≤ e * q M x) →
    ∀ w t, q M w ≤ H ^ 2 → q M t ≤ H ^ 2 →
    (∀ z c, |w ⬝ᵥ F z c| ≤ e) → (∀ z c, |t ⬝ᵥ F z c| ≤ e) →
    ‖kernel M r F w t - (Real.exp (-q M t / 2) : ℂ)‖ ≤
      K * e * H ^ 2 * Real.exp (-q M t / 2)

theorem expand_parameters (h : Expansion) : ∃ K : ℝ, 1 ≤ K ∧ ExpansionAt K := h

/-- Finite hypotheses for the central approximation, shared by the margin
alone and by the joint experiment. -/
structure Window (M : Matrix ι ι ℝ) (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) (H e : ℝ) : Prop where
  centred_obs : centred r F
  variance : ∀ x, |ss r F x - q M x| ≤ e * q M x
  small : ∀ x, q M x ≤ H ^ 2 → ∀ z c, |x ⬝ᵥ F z c| ≤ e

structure Central (M : Matrix ι ι ℝ) (r : Colour k → ℝ) (p : Ω → ℝ)
    (f : Ω → Fin n → Colour k → ι → ℝ) (H e K b : ℝ) : Prop where
  pos : M.PosDef
  law : IsLaw r
  nonneg : ∀ a, 0 ≤ p a
  total_le : ∑ a, p a ≤ 1
  loss : 1 - ∑ a, p a ≤ b
  hH : 1 ≤ H
  he : 0 ≤ e
  he' : e ≤ 1 / 8
  hK : 1 ≤ K
  small_error : K * e * H ^ 2 ≤ 1
  inside : {t | q M t ≤ H ^ 2} ⊆ cube ι
  expand : ExpansionAt K
  condition : ∀ a, p a ≠ 0 → Window M r (f a) H e

namespace Central

variable (h : Central M r p f H e K b)
include h

theorem near (hw : q M w ≤ H ^ 2) (ht : q M t ≤ H ^ 2) :
    ‖mixture M r p f w t - (Real.exp (-q M t / 2) : ℂ)‖ ≤
      (K * e * H ^ 2 + b) * Real.exp (-q M t / 2) := by
  apply mix_near h.nonneg h.total_le h.loss (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (zero_le_one.trans h.hK) h.he) (sq_nonneg _))
  intro a ha
  have b' := h.condition a ha
  exact h.expand h.pos h.law b'.centred_obs h.hH h.he h.small_error
    b'.variance w t hw ht (b'.small w hw) (b'.small t ht)

theorem at_origin (hw : q M w ≤ H ^ 2) (a : Ω) (ha : p a ≠ 0) :
    ‖kernel M r (f a) w 0‖ ≤ 2 := by
  have b' := h.condition a ha
  have ht : q M 0 ≤ H ^ 2 := by simpa [Gaussian.q] using sq_nonneg H
  exact at_zero_le h.small_error (h.expand h.pos h.law b'.centred_obs h.hH h.he h.small_error
    b'.variance w 0 hw ht (b'.small w hw) (b'.small 0 ht))

theorem above (ht : H ^ 2 < q M t) (a : Ω) (ha : p a ≠ 0) :
    H ^ 2 / 2 ≤ ss r (f a) t := by
  have hv := (abs_le.mp ((h.condition a ha).variance t)).1
  have hq := (sq_nonneg H).trans ht.le
  linarith only [hv,ht,hq,mul_le_mul_of_nonneg_right h.he' hq]

theorem boundary {R : ℝ} (hR : R ≤ H^2) (hQ : q M w = R) (hy : R ≤ w ⬝ᵥ y)
    (ht : ∀ a, p a ≠ 0 → ∀ Z, E a Z → total (f a) Z = y) :
    avg p (fun a => mass (iid r) (E a)) ≤ 2 * Real.exp (-R / 2) :=
  mixture_boundary h.nonneg h.total_le h.law hQ hy ht (h.at_origin (hQ.le.trans hR))

theorem estimate (hw : q M w ≤ H ^ 2) (ht : M.mulVec w = y)
    (hd : ∀ a, p a ≠ 0 → ∀ Z, Detects (total (f a) Z - y) (E a Z))
    (hη : 0 ≤ η) (ho : ∀ t ∈ cube ι, H ^ 2 < q M t → ‖mixture M r p f w t‖ ≤ η)
    (hB : 1 ≤ B) (hentry : ∀ i j, |M i j| ≤ B) :
    |avg p (fun a => mass (iid r) (E a)) - mainTerm M w| ≤
      (K * e * H ^ 2 + b + (2 : ℝ) ^ Fintype.card ι * Real.exp (-(H ^ 2) / 4) + η * cost ι B) *
        mainTerm M w := by
  have hK := h.hK
  have he := h.he
  have hb : 0 ≤ b := (sub_nonneg.mpr h.total_le).trans h.loss
  exact relative h.pos ht hd (by positivity) hη (zero_le_one.trans h.hH)
    h.inside (fun _ => h.near hw) ho hB hentry

end Central

end
end BlockLaws.Transform
