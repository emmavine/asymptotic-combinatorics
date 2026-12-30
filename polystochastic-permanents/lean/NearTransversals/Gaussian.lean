module

public import NearTransversals.Integration
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Gaussian bounds on a finite product of complex planes

The norm on a function type in Lean is the supremum norm. The exponent
here always uses the sum of the squares of all coordinates instead.
-/

namespace NearTransversals.Contour

open Finset MeasureTheory GaussianFourier
open scoped Real

noncomputable section

variable {ι : Type*} [Fintype ι]

def energy (z : Vec ι) : ℝ := ∑ i, ‖z i‖ ^ 2

theorem energy_nonneg (z : Vec ι) : 0 ≤ energy z :=
  sum_nonneg fun i _ => sq_nonneg _

theorem coord_sq_le (z : Vec ι) (i : ι) : ‖z i‖ ^ 2 ≤ energy z :=
  single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

theorem norm_le_energy (z : Vec ι) : ‖z‖ ≤ 1 + energy z := by
  refine (pi_norm_le_iff_of_nonneg (by linarith [energy_nonneg z])).mpr ?_
  intro i
  nlinarith [coord_sq_le z i, sq_nonneg (‖z i‖ - 1)]

theorem gaussian_one_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) := by
  have hh := integrable_cexp_neg_mul_sq_norm_add (show 0 < (a : ℂ).re from ha)
    0 (0 : ℂ)
  simpa [Complex.norm_exp, sq] using hh.norm

theorem gaussian_one_mass {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2)) = π / a := by
  rw [integral_rexp_neg_mul_sq_norm ha, Complex.finrank_real_complex]
  norm_num

theorem gaussian_product (a : ℝ) (z : Vec ι) :
    Real.exp (-a * energy z) = ∏ i, Real.exp (-a * ‖z i‖ ^ 2) := by
  rw [energy, mul_sum, Real.exp_sum]

theorem gaussian_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Vec ι => Real.exp (-a * energy z)) := by
  simp_rw [gaussian_product]
  exact Integrable.fintype_prod (μ := fun _ : ι => volume)
    (f := fun _ : ι => fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) (fun _ => gaussian_one_integrable ha)

theorem gaussian_mass {a : ℝ} (ha : 0 < a) :
    (∫ z : Vec ι, Real.exp (-a * energy z)) = (π / a) ^ Fintype.card ι := by
  simp_rw [gaussian_product]
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)),
    gaussian_one_mass ha]

/-- On the closed time strip the function grows more slowly than any
positive Gaussian exponential, up to a constant that may depend on the dimension. -/
def Slow (f : Domain ι → ℂ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Domain ι, x.1 ∈ Set.Icc (0 : ℝ) 1 →
    ‖f x‖ ≤ C * Real.exp (a * energy x.2)

variable {f g : Domain ι → ℂ}

theorem Slow.of_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Domain ι, x.1 ∈ Set.Icc (0 : ℝ) 1 → ‖f x‖ ≤ C) : Slow f := by
  intro a ha
  refine ⟨C, hC, fun x hx => (h x hx).trans ?_⟩
  exact le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg ha.le (energy_nonneg _)))

theorem Slow.const (c : ℂ) : Slow (fun _ : Domain ι => c) :=
  .of_bound (norm_nonneg c) fun _ _ => le_rfl

theorem Slow.of_linear_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Domain ι, x.1 ∈ Set.Icc (0 : ℝ) 1 → ‖f x‖ ≤ C * (1 + energy x.2)) :
    Slow f := by
  intro a ha
  refine ⟨C * (1 + 1/a), by positivity, fun x hx => ?_⟩
  apply (h x hx).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have he : 0 ≤ energy x.2 := energy_nonneg _
  have h₀ : 1 ≤ Real.exp (a * energy x.2) := Real.one_le_exp (mul_nonneg ha.le he)
  have h₁ : energy x.2 ≤ (1/a) * Real.exp (a * energy x.2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a * energy x.2)]
  rw [add_mul, one_mul]
  exact add_le_add h₀ h₁

theorem Slow.coord (i : ι) : Slow (fun x : Domain ι => x.2 i) := by
  refine Slow.of_linear_bound (C := 1) zero_le_one fun x _ => ?_
  simpa using (norm_le_pi_norm x.2 i).trans (norm_le_energy x.2)

theorem Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun x => f x + g x) := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf a ha
  obtain ⟨D,hD,k⟩ := hg a ha
  refine ⟨C+D, add_nonneg hC hD, fun x hx => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h x hx) (k x hx))

theorem Slow.mul (hf : Slow f) (hg : Slow g) : Slow (fun x => f x * g x) := by
  intro a ha
  obtain ⟨C,hC,h⟩ := hf (a/2) (half_pos ha)
  obtain ⟨D,hD,k⟩ := hg (a/2) (half_pos ha)
  refine ⟨C*D, mul_nonneg hC hD, fun x hx => ?_⟩
  rw [norm_mul]
  apply (mul_le_mul (h x hx) (k x hx) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul, add_halves]

theorem Slow.neg (hf : Slow f) : Slow (fun x => -f x) := by
  simpa using (Slow.const (-1)).mul hf

theorem Slow.sum {κ : Type*} (s : Finset κ) {f : κ → Domain ι → ℂ}
    (h : ∀ i ∈ s, Slow (f i)) : Slow (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Slow.const (ι := ι) 0)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Slow.prod {κ : Type*} (s : Finset κ) {f : κ → Domain ι → ℂ}
    (h : ∀ i ∈ s, Slow (f i)) : Slow (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Slow.const (ι := ι) 1)
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Uniform coercivity of the phase on the closed strip. -/
def Decays (g : Domain ι → ℂ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x : Domain ι, x.1 ∈ Set.Icc (0 : ℝ) 1 →
    (g x).re ≤ -a * energy x.2

theorem Slow.gaussian_bound (hf : Slow f) (hg : Decays g) :
    ∃ a C : ℝ, 0 < a ∧ ∀ x : Domain ι, x.1 ∈ Set.Icc (0 : ℝ) 1 →
      ‖f x * Complex.exp (g x)‖ ≤ C * Real.exp (-a * energy x.2) := by
  obtain ⟨a,ha,h⟩ := hg
  obtain ⟨C,hC,k⟩ := hf (a/2) (half_pos ha)
  refine ⟨a/2, C, half_pos ha, fun x hx => ?_⟩
  rw [norm_mul, Complex.norm_exp]
  apply (mul_le_mul (k x hx) (Real.exp_le_exp.mpr (h x hx))
    (Real.exp_pos _).le (by positivity)).trans
  rw [mul_assoc, ← Real.exp_add, show a/2 * energy x.2 + -a * energy x.2 =
    -(a/2) * energy x.2 by ring]

theorem Slow.integrable_slice (hf : Slow f) (hg : Decays g)
    (hc : Continuous (fun x => f x * Complex.exp (g x))) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun z => f (t,z) * Complex.exp (g (t,z))) := by
  obtain ⟨a,C,ha,h⟩ := hf.gaussian_bound hg
  refine ((gaussian_integrable (ι := ι) ha).const_mul C).mono' ?_ ?_
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => h (t,z) ht

theorem Slow.integrable_strip (hf : Slow f) (hg : Decays g)
    (hc : Continuous (fun x => f x * Complex.exp (g x))) :
    Integrable (fun x => f x * Complex.exp (g x)) (strip ι) := by
  obtain ⟨a,C,ha,h⟩ := hf.gaussian_bound hg
  have hi := ((gaussian_integrable (ι := ι) ha).const_mul C).comp_snd
    (volume.restrict (Set.Ioc (0 : ℝ) 1))
  apply hi.mono' hc.aestronglyMeasurable
  have hset : ∀ᵐ x ∂strip ι, x.1 ∈ Set.Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hset] with x hx using h x (Set.Ioc_subset_Icc_self hx)

end

end NearTransversals.Contour
