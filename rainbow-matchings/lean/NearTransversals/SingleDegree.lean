module

public import NearTransversals.SingleSpin

@[expose] public section

/-! The orthogonal degree is the total number of active places in the common alphabet. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open MeasureTheory

variable {n d e : ℕ} {u : Point n} {G P : Plane n → ℂ}

def Degree (u : Point n) (d : ℕ) (G : Plane n → ℂ) :=
  ∀ c z, G (spin u c z) = c^d * G z

theorem degree_component (hu : UnitBlocks u) (h : Uniform u) (S : Finset (Fin n)) :
    Degree u S.card (component u S) := by
  intro c z
  rw [component,component,repeat_spin h,hu.turn_perp,hu.turn_parallel]
  simpa only [one_smul,one_pow,mul_one] using
    selection_scale (perp u (repeatPoint z) 0) (parallelPart u (repeatPoint z) 0) S c 1

theorem degree_phase (hu : UnitBlocks u) (h : Uniform u)
    (hg : Contour.Poly G) (hp : Contour.Poly P) (hd : Degree u d G) (he : Degree u e P)
    {c : ℂ} {r : ℕ} (hr : r ≠ 0) (hc : c^r = 1) (hn : ‖c‖ = 1) :
    pair G P = c^d * conj (c^e) * pair G P := by
  have ht := spin_integral hu h hr hc _ (original_integrable hg hp)
  have heq : (fun z => original G P (spin u c z)) =
      fun z => c^d * conj (c^e) * original G P z := by
    funext z
    simp only [original,hd c z,he c z,map_mul,complex_energy,spin_energy hu hn]
    ring
  rw [heq,integral_const_mul] at ht
  change (∫ z, original G P z) / _ = _ * ((∫ z, original G P z) / _)
  conv_lhs => rw [ht, mul_div_assoc]

theorem degree_orthogonal (hu : UnitBlocks u) (h : Uniform u) (hg : Contour.Poly G)
    (hp : Contour.Poly P) (hd : Degree u d G) (he : Degree u e P) (hne : d ≠ e) :
    pair G P = 0 := by
  let r := max d e + 1
  have hr : r ≠ 0 := Nat.succ_ne_zero _
  let ω := Complex.exp (2 * Real.pi * Complex.I / r)
  have hw : IsPrimitiveRoot ω r := Complex.isPrimitiveRoot_exp r hr
  have hh := degree_phase hu h hg hp hd he hr hw.pow_eq_one (hw.norm'_eq_one hr)
  by_contra hp'
  have ht := mul_right_cancel₀ hp' ((one_mul _).trans hh)
  have hx : ω^d = ω^e := by
    have hu' := congrArg (· * ω^e) ht
    simpa only [one_mul,mul_assoc,Complex.conj_mul',norm_pow,hw.norm'_eq_one hr,
      one_pow,Complex.ofReal_one,mul_one] using hu'.symm
  exact hne (hw.pow_inj (Nat.lt_succ_of_le (le_max_left _ _))
    (Nat.lt_succ_of_le (le_max_right _ _)) hx)

theorem read_degree (α : ℝ) (hu : UnitBlocks u) (h : Uniform u) (hg : Contour.Poly G)
    (hd : Degree u d G) :
    pair G (projected α u) = if d ≤ ⌊α*n⌋₊ then reading G else 0 := by
  have hi (p : Prop) [Decidable p] (f : Finset (Fin n) → ℂ) :
      (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := by by_cases h : p <;> simp [h]
  change pair G _ = if d ≤ ⌊α*n⌋₊ then pair G blockTest else 0
  rw [projected_components,components u,pair_sum_right _ _ hg (fun i _ => component_poly _ _),
    pair_sum_right _ _ hg (fun i _ => component_poly _ _),sum_filter,hi]
  refine sum_congr rfl fun S _ => ?_
  by_cases hh : d = S.card
  · rw [hh]
  · rw [degree_orthogonal hu h hg (component_poly _ _) hd (degree_component hu h S) hh]
    simp

end

end NearTransversals.OneBlock
