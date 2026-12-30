module

public import NearTransversals.ProximalMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Euclidean coordinates and the Jacobian on the deformed graph. -/

namespace NearTransversals.Prox

open Contour Complex Function Finset MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

abbrev Space (ι : Type*) := EuclideanSpace ℂ ι

variable {ι : Type*} [Fintype ι]

def readVec : Space ι →L[ℝ] Vec ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).toContinuousLinearMap

def writeVec : Vec ι →L[ℝ] Space ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.toContinuousLinearMap

@[simp] theorem read_write (x : Vec ι) : readVec (writeVec x) = x := rfl
@[simp] theorem write_read (x : Space ι) : writeVec (readVec x) = x := rfl
@[simp] theorem readVec_apply (x : Space ι) (i : ι) : readVec x i = x i := rfl
@[simp] theorem writeVec_apply (x : Vec ι) (i : ι) : writeVec x i = x i := rfl

theorem norm_write_sq (x : Vec ι) : ‖writeVec x‖^2 = energy x :=
  EuclideanSpace.norm_sq_eq _

theorem inner_coord (x y : Space ι) :
    ⟪x,y⟫ = (∑ i, y i * conj (x i)).re := by
  simp [PiLp.inner_apply, Complex.inner, Complex.re_sum]

def inCoords (u : Space ι → Space ι) (x : Vec ι) : Vec ι := readVec (u (writeVec x))

variable {B : Space ι → Space ι}

theorem PositiveField.exponent (h : PositiveField B) (s : ℝ) (z : Vec ι) :
    s * energy z + ‖displacement B (writeVec z)‖^2 ≤
      (∑ i, z i * conj (inCoords (deform B s) z i)).re := by
  have hh := h.deform_coercive s (writeVec z)
  rw [norm_write_sq, real_inner_comm, inner_coord] at hh
  exact hh

theorem PositiveField.coercive (h : PositiveField B) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    Coercive (inCoords (deform B s)) :=
  ⟨s,hs,hs',fun z => (le_add_of_nonneg_right (sq_nonneg _)).trans (h.exponent s z)⟩

theorem bar_diff : Differentiable ℝ (bar (ι := ι)) := by
  apply differentiable_pi.mpr
  intro i
  exact conjCLE.toContinuousLinearMap.differentiable.comp (differentiable_apply i)

theorem inCoords_bar_deriv {u : Space ι → Space ι} (h : Differentiable ℝ u)
    (z v : Vec ι) :
    fderiv ℝ (bar ∘ inCoords u) z v =
      bar (readVec (fderiv ℝ u (writeVec z) (writeVec v))) := by
  classical
  have hd := readVec.hasFDerivAt.comp z ((h (writeVec z)).hasFDerivAt.comp z writeVec.hasFDerivAt)
  have he : DifferentiableAt ℝ (inCoords u) z := hd.differentiableAt
  rw [fderiv_comp z (bar_diff _) he, ContinuousLinearMap.comp_apply, bar_derivative]
  exact congrArg (fun L : Vec ι →L[ℝ] Vec ι => bar (L v)) hd.fderiv

variable [DecidableEq ι]

def axis (i : ι) (a : ℂ) : Space ι := writeVec (Pi.single i a)

@[simp] theorem norm_axis (i : ι) (a : ℂ) : ‖axis i a‖ = ‖a‖ :=
  PiLp.norm_single 2 (fun _ : ι => ℂ) i a

theorem axis_half (i : ι) (a : ℂ) : axis i (a/2) = (1/2 : ℝ) • axis i a := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).injective
  change readVec (axis i (a/2)) = readVec ((1/2 : ℝ) • axis i a)
  rw [map_smul]
  funext j
  by_cases hj : j = i
  · subst j
    simp [axis, Complex.real_smul]
    ring
  · simp [axis, Pi.single_apply, hj]

/-- The columns of the antiholomorphic Jacobian in ordinary coordinates. -/
def jacColumns (u : Space ι → Space ι) (z : Vec ι) : Columns ι :=
  fun i => along (Pi.single i (1/2), Pi.single i (I/2)) (bar ∘ inCoords u) z

theorem column_entry {u : Space ι → Space ι} (h : Differentiable ℝ u)
    (z : Vec ι) (i j : ι) :
    jacColumns u z i j =
      (conj (fderiv ℝ u (writeVec z) (axis i 1) j) +
      I * conj (fderiv ℝ u (writeVec z) (axis i I) j)) / 2 := by
  simp only [jacColumns, along, inCoords_bar_deriv h]
  change conj (fderiv ℝ u (writeVec z) (axis i (1/2)) j) +
    I * conj (fderiv ℝ u (writeVec z) (axis i (I/2)) j) = _
  rw [axis_half, axis_half, map_smul, map_smul]
  simp [PiLp.smul_apply, Complex.real_smul, ← Complex.ofReal_ofNat]
  ring

theorem average_sq (a b : ℂ) :
    ‖(conj a + I * conj b) / 2‖^2 ≤ (‖a‖^2 + ‖b‖^2) / 2 := by
  have h := norm_add_le (conj a) (I * conj b)
  rw [norm_mul, norm_I, one_mul, norm_conj, norm_conj] at h
  rw [norm_div, norm_ofNat]
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem column_energy {u : Space ι → Space ι} (h : Differentiable ℝ u)
    (z : Vec ι) (i : ι) :
    (∑ j, ‖jacColumns u z i j‖^2) ≤
    (‖fderiv ℝ u (writeVec z) (axis i 1)‖^2 +
      ‖fderiv ℝ u (writeVec z) (axis i I)‖^2)/2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← sum_add_distrib, Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [column_entry h]
  exact average_sq _ _

/-- An instance of the contour formula with the actual proximal map. -/
theorem PositiveField.integral (h : PositiveField B)
    (h₂ : LinearGrowth (fderiv ℝ (fderiv ℝ B))) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    {G P : Vec ι → ℂ} (hG : Contour.Poly G) (hP : Contour.Poly P) :
    (∫ z, original G P z) = ∫ z, deformed G P (inCoords (deform B s)) z :=
  deformation_of_growth hG hP (h.deform_growth h₂ s) writeVec readVec (h.coercive hs hs')

end

end NearTransversals.Prox
