module

public import NearTransversals.SinglePair
public import NearTransversals.SingleGeometry

@[expose] public section

/-! Volume-preserving rotations of the single perpendicular space. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open MeasureTheory

variable {n : ℕ} {u : Point n}

def spin (u : Point n) (c : ℂ) (z : Plane n) :=
  block (turn u (fun _ => c) (repeatPoint z)) 0

theorem Uniform.turn (h : Uniform u) (c : ℂ) (z : Plane n) :
    Uniform (NearTransversals.turn u (fun _ => c) (repeatPoint z)) := by
  intro i j x
  simp only [NearTransversals.turn,perp,Pi.sub_apply,parallelPart,block,repeatPoint,h i j x,
    h.overlap_eq (uniform_repeat z) i j]

theorem repeat_spin (h : Uniform u) (c : ℂ) (z : Plane n) :
    repeatPoint (spin u c z) = turn u (fun _ => c) (repeatPoint z) :=
  (h.turn c z).rep 0

def spinLinear (u : Point n) (c : ℂ) : Module.End ℂ (Plane n) where
  toFun := spin u c
  map_add' x y := by
    have hh := map_add (turnLinear u (fun _ => c)) (repeatPoint x) (repeatPoint y)
    exact congrArg (fun z => block z 0) hh
  map_smul' t x := by
    have hh := map_smul (turnLinear u (fun _ => c)) t (repeatPoint x)
    exact congrArg (fun z => block z 0) hh

theorem spin_pow (hu : UnitBlocks u) (h : Uniform u) (c : ℂ) (z : Plane n) (r : ℕ) :
    (((spinLinear u c).restrictScalars ℝ)^r) z = spin u (c^r) z := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero,spin,show (fun _ : Fin 3 => (1:ℂ)) = 1 by rfl,turn_one]
    rfl
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ']
    change spin u c (spin u (c^r) z) = _
    rw [spin,repeat_spin h,hu.turn_mul]
    rfl

theorem spin_energy (hu : UnitBlocks u) {c : ℂ} (hc : ‖c‖ = 1) (z : Plane n) :
    energy (spin u c z) = energy z := by
  have hh := energy_orth_scaled (hu.orth (repeatPoint z) 0) c 1
  rw [one_smul,hc,norm_one,one_pow,one_mul,one_mul,← energy_orth (hu.orth (repeatPoint z) 0),
    perp_add] at hh
  exact hh

theorem spin_integral (hu : UnitBlocks u) (h : Uniform u) {c : ℂ} {r : ℕ} (hr : r ≠ 0)
    (hc : c^r = 1) (f : Plane n → ℂ) (hf : Integrable f) :
    (∫ z, f z) = ∫ z, f (spin u c z) := by
  have he : Measure.map (spin u c) volume = volume := by
    refine finite_order_volume volume (T := (spinLinear u c).restrictScalars ℝ) hr ?_
    apply LinearMap.ext
    intro z
    rw [spin_pow hu h,hc,spin,show (fun _ : Fin 3 => (1:ℂ)) = 1 by rfl,turn_one]
    rfl
  have hm : AEMeasurable (spin u c) volume :=
    (spinLinear u c).continuous_of_finiteDimensional.aemeasurable
  have ht := integral_map hm (f := f) (by rw [he]; exact hf.aestronglyMeasurable)
  rwa [he] at ht

end

end NearTransversals.OneBlock
