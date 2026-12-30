module

public import NearTransversals.PhaseChange

@[expose] public section

/-! Distinct perpendicular degrees are exactly orthogonal for the Gaussian pairing. -/

namespace NearTransversals

open MeasureTheory Contour Finset
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {u : Point n} {G P : Point n → ℂ}

def character3 (d : Fin 3 → ℕ) (c : Fin 3 → ℂ) := ∏ i, c i ^ d i

def HasDegree (u : Point n) (d : Fin 3 → ℕ) (G : Point n → ℂ) :=
  ∀ c z, G (turn u c z) = character3 d c * G z

theorem turn_integral (hu : UnitBlocks u) {c : Fin 3 → ℂ} {r : ℕ} (hr : r ≠ 0)
    (hc : c^r = 1) (f : Point n → ℂ) (hf : Integrable f) :
    (∫ z, f z) = ∫ z, f (turn u c z) := by
  have he := hu.turn_volume hr hc
  have hm : AEMeasurable (turn u c) volume :=
    (turnLinear u c).continuous_of_finiteDimensional.aemeasurable
  have ht := integral_map hm (f := f) (by rw [he]; exact hf.aestronglyMeasurable)
  rwa [he] at ht

theorem complex_energy {ι : Type*} [Fintype ι] (z : Vec ι) :
    ∑ i, z i * conj (z i) = (energy z:ℂ) := by
  simp only [energy,Complex.mul_conj',Complex.ofReal_sum,Complex.ofReal_pow]

variable {d e : Fin 3 → ℕ}

theorem phase_pairing (hu : UnitBlocks u) (hg : Contour.Poly G) (hp : Contour.Poly P)
    (hd : HasDegree u d G) (he : HasDegree u e P) {c : Fin 3 → ℂ} {r : ℕ} (hr : r ≠ 0)
    (hc : c^r = 1) (hn : ∀ i, ‖c i‖ = 1) :
    pairing G P = character3 d c * conj (character3 e c) * pairing G P := by
  have ht := turn_integral hu hr hc _ (original_integrable hg hp)
  have heq : (fun z => original G P (turn u c z)) =
      fun z => character3 d c * conj (character3 e c) * original G P z := by
    funext z
    simp only [original,hd c z,he c z,map_mul,complex_energy,hu.turn_energy hn]
    ring
  rw [heq,integral_const_mul] at ht
  change (∫ z, original G P z) / _ = _ * ((∫ z, original G P z) / _)
  conv_lhs => rw [ht, mul_div_assoc]

theorem phase_orthogonal (hu : UnitBlocks u) (hg : Contour.Poly G) (hp : Contour.Poly P)
    (hd : HasDegree u d G) (he : HasDegree u e P) (hne : d ≠ e) :
    pairing G P = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let r := max (d i) (e i) + 1
  have hr : r ≠ 0 := Nat.succ_ne_zero _
  let ω := Complex.exp (2 * Real.pi * Complex.I / r)
  have hw : IsPrimitiveRoot ω r := Complex.isPrimitiveRoot_exp r hr
  let c : Fin 3 → ℂ := fun j => if j = i then ω else 1
  have hc : c^r = 1 := by
    funext j
    rw [Pi.pow_apply,Pi.one_apply]
    by_cases hj : j = i <;> simp [c,hj,hw.pow_eq_one]
  have hn (j) : ‖c j‖ = 1 := by
    by_cases hj : j = i <;> simp [c,hj,hw.norm'_eq_one hr]
  have hc' (v : Fin 3 → ℕ) : character3 v c = ω^(v i) := by
    rw [character3,prod_eq_single i]
    · simp [c]
    · intro j _ hj
      simp [c,hj]
    · simp
  have hh := phase_pairing hu hg hp hd he hr hc hn
  rw [hc',hc'] at hh
  by_contra hp'
  have ht := mul_right_cancel₀ hp' ((one_mul _).trans hh)
  have hx : ω^(d i) = ω^(e i) := by
    have hu' := congrArg (· * ω^(e i)) ht
    simpa only [one_mul,mul_assoc,Complex.conj_mul',norm_pow,hw.norm'_eq_one hr,
      one_pow,Complex.ofReal_one,mul_one] using hu'.symm
  exact hi (hw.pow_inj (Nat.lt_succ_of_le (le_max_left _ _))
    (Nat.lt_succ_of_le (le_max_right _ _)) hx)

end

end NearTransversals
