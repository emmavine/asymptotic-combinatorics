module

public import NearTransversals.RootFilter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import NearTransversals.TestProjection
public import NearTransversals.Rescale

@[expose] public section

/-! Recovering any prescribed number of free positions by a finite sum. -/

namespace NearTransversals

open Contour Finset Prox MeasureTheory

noncomputable section

variable {n : ℕ} {P : Point n → ℂ}

theorem pairing_sum {ι : Type*} (s : Finset ι) (G : ι → Point n → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Contour.Poly (G i)) (hp : Contour.Poly P) :
    pairing (fun x => ∑ i ∈ s, a i * G i x) P =
      ∑ i ∈ s, a i * pairing (G i) P := by
  let d := (Real.pi : ℂ)^Fintype.card (Coord n) * (n.factorial:ℂ)^3
  have he : original (fun x => ∑ i ∈ s, a i * G i x) P =
      fun x => ∑ i ∈ s, a i * original (G i) P x := by
    funext x
    simp only [original, sum_mul, mul_assoc]
  change (∫ x, original (fun x => ∑ i ∈ s, a i * G i x) P x) / d =
    ∑ i ∈ s, a i * ((∫ x, original (G i) P x) / d)
  rw [he, integral_finsetSum s (f := fun i x => a i * original (G i) P x)
    (fun i hi => (original_integrable (hG i hi) hp).const_mul _), sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul, mul_div_assoc]

theorem pairing_scale (G P : Point n → ℂ) (c : ℂ) :
    pairing (fun x => c * G x) P = c * pairing G P := by
  simp only [pairing, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

end

end NearTransversals
