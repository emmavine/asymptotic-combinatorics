module

public import NearTransversals.TestProjection

@[expose] public section

/-! A finite-order rotation of the perpendicular space in each block. -/

namespace NearTransversals

open MeasureTheory Contour Prox Finset
open scoped ComplexConjugate

noncomputable section

theorem finite_order_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {T : Module.End ℝ E} {r : ℕ} (hr : r ≠ 0) (ht : T^r = 1) :
    Measure.map T μ = μ := by
  have he : LinearMap.det T ^ r = 1 := by rw [← map_pow, ht, map_one]
  have hd : |LinearMap.det T| = 1 := by
    apply (pow_left_inj₀ (abs_nonneg _) zero_le_one hr).mp
    rw [← abs_pow,he,abs_one,one_pow]
  have hn : LinearMap.det T ≠ 0 := by
    intro e
    rw [e,abs_zero] at hd
    exact zero_ne_one hd
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hn,abs_inv,hd,inv_one,
    ENNReal.ofReal_one,one_smul]

variable {n : ℕ} {u : Point n}

def turn (u : Point n) (c : Fin 3 → ℂ) (z : Point n) : Point n :=
  fun p => c p.1 * perp u z p.1 p.2 + parallelPart u z p.1 p.2

theorem turn_block (u : Point n) (c : Fin 3 → ℂ) (z : Point n) (i : Fin 3) :
    block (turn u c z) i = c i • perp u z i + parallelPart u z i := rfl

theorem turn_one (u z : Point n) : turn u 1 z = z := by
  funext p
  simp [turn,perp,block]

theorem UnitBlocks.turn_overlap (hu : UnitBlocks u) (c : Fin 3 → ℂ) (z : Point n) (i : Fin 3) :
    overlap u (turn u c z) i = overlap u z i := by
  have he : energy (block u i) = 1 := hu i
  change herm (block u i) (block (turn u c z) i) = herm (block u i) (block z i)
  rw [turn_block, herm_add, herm_right, perp, herm_sub, parallel_eq, herm_right,
    herm_self,he,Complex.ofReal_one,mul_one]
  change c i * (overlap u z i - overlap u z i) + overlap u z i = overlap u z i
  ring

theorem UnitBlocks.turn_parallel (hu : UnitBlocks u) (c : Fin 3 → ℂ) (z : Point n) (i : Fin 3) :
    parallelPart u (turn u c z) i = parallelPart u z i := by
  rw [parallel_eq,hu.turn_overlap,← parallel_eq]

theorem UnitBlocks.turn_perp (hu : UnitBlocks u) (c : Fin 3 → ℂ) (z : Point n) (i : Fin 3) :
    perp u (turn u c z) i = c i • perp u z i := by
  rw [perp,turn_block,hu.turn_parallel,add_sub_cancel_right]

theorem UnitBlocks.turn_mul (hu : UnitBlocks u) (c d : Fin 3 → ℂ) (z : Point n) :
    turn u c (turn u d z) = turn u (c*d) z := by
  funext p
  simp only [turn,hu.turn_perp,hu.turn_parallel,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mul_assoc]

theorem UnitBlocks.turn_energy (hu : UnitBlocks u) {c : Fin 3 → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (z : Point n) : energy (turn u c z) = energy z := by
  have he (v : Point n) : energy v = ∑ i, energy (block v i) := by
    rw [energy,Fintype.sum_prod_type]
    rfl
  rw [he,he]
  refine sum_congr rfl fun i _ => ?_
  have hh := energy_orth_scaled (hu.orth z i) (c i) 1
  rw [one_smul,hc,norm_one,one_pow,one_mul,one_mul,← energy_orth (hu.orth z i),perp_add] at hh
  rw [turn_block,hh]

def turnLinear (u : Point n) (c : Fin 3 → ℂ) : Module.End ℂ (Point n) where
  toFun := turn u c
  map_add' x y := by
    funext p
    have he (i : Fin 3) : overlap u (x+y) i = overlap u x i + overlap u y i := by
      simp only [overlap,Pi.add_apply,mul_add,sum_add_distrib]
    simp only [turn,perp,block,Pi.add_apply,Pi.sub_apply,parallelPart,he]
    ring
  map_smul' t x := by
    funext p
    have he (i : Fin 3) : overlap u (t • x) i = t * overlap u x i :=
      herm_right t (block u i) (block x i)
    simp only [turn,perp,block,Pi.smul_apply,Pi.sub_apply,parallelPart,he,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem UnitBlocks.turn_pow (hu : UnitBlocks u) (c : Fin 3 → ℂ) (z : Point n) (r : ℕ) :
    (((turnLinear u c).restrictScalars ℝ)^r) z = turn u (c^r) z := by
  induction r with
  | zero => rw [pow_zero,pow_zero,turn_one]; rfl
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ']
    exact hu.turn_mul _ _ _

theorem UnitBlocks.turn_volume (hu : UnitBlocks u) {r : ℕ} (hr : r ≠ 0)
    {c : Fin 3 → ℂ} (hc : c^r = 1) :
    Measure.map (turn u c) volume = volume := by
  refine finite_order_volume volume (T := (turnLinear u c).restrictScalars ℝ) hr ?_
  apply LinearMap.ext
  intro z
  rw [hu.turn_pow,hc,turn_one]
  rfl

end

end NearTransversals
