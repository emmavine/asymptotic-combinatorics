module

public import NearTransversals.SinglePoly

@[expose] public section

/-! Linearity and the exact decomposition of the one-block pairing. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open MeasureTheory
variable {n : ℕ} {G P : Plane n → ℂ}

theorem pair_sum {ι : Type*} (s : Finset ι) (G : ι → Plane n → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Contour.Poly (G i)) (hp : Contour.Poly P) :
    pair (fun x => ∑ i ∈ s, a i * G i x) P =
      ∑ i ∈ s, a i * pair (G i) P := by
  let d := (Real.pi : ℂ)^n * n.factorial
  have he : original (fun x => ∑ i ∈ s, a i * G i x) P =
      fun x => ∑ i ∈ s, a i * original (G i) P x := by
    funext x
    simp only [original, sum_mul, mul_assoc]
  change (∫ x, original (fun x => ∑ i ∈ s, a i * G i x) P x) / d =
    ∑ i ∈ s, a i * ((∫ x, original (G i) P x) / d)
  rw [he, integral_finsetSum s (f := fun i x => a i * original (G i) P x)
    (fun i hi => (original_integrable (hG i hi) hp).const_mul _), sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul, mul_div_assoc]

theorem pair_scale (G P : Plane n → ℂ) (c : ℂ) :
    pair (fun x => c * G x) P = c * pair G P := by
  simp only [pair, original, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

theorem pair_sum_right {ι : Type*} (s : Finset ι) (P : ι → Plane n → ℂ)
    (hg : Contour.Poly G) (hp : ∀ i ∈ s, Contour.Poly (P i)) :
    pair G (fun z => ∑ i ∈ s, P i z) = ∑ i ∈ s, pair G (P i) := by
  let d := (Real.pi : ℂ)^n * n.factorial
  have he : original G (fun z => ∑ i ∈ s, P i z) = fun z => ∑ i ∈ s, original G (P i) z := by
    funext z
    simp only [original,map_sum,mul_sum,sum_mul]
  change (∫ z, original G (fun z => ∑ i ∈ s, P i z) z) / d =
    ∑ i ∈ s, (∫ z, original G (P i) z) / d
  rw [he, integral_finsetSum s (f := fun i => original G (P i))
    (fun i hi => original_integrable hg (hp i hi)), sum_div]

theorem pair_sectors (w : Array3 n) (k : ℕ) (α : ℝ) (A : Finset (Point n)) :
    pair (partialPower w k) blockTest = pair (partialPower w k) (rest α A) +
      contribution w k α (center n) + ∑ u ∈ A, contribution w k α u := by
  let G := partialPower w k
  have hp : Contour.Poly G := power_poly w k
  have hi (u : Point n) := original_integrable hp (projected_poly α u)
  have he : original G blockTest = fun z =>
      original G (rest α A) z + original G (projected α (center n)) z +
      ∑ u ∈ A, original G (projected α u) z := by
    funext z
    simp only [original, rest, map_sub, map_sum, mul_sub, sub_mul, mul_sum, sum_mul]
    ring
  let d := (Real.pi : ℂ) ^ n * (n.factorial : ℂ)
  change (∫ z, original G blockTest z) / d = (∫ z, original G (rest α A) z) / d +
    (∫ z, original G (projected α (center n)) z) / d + ∑ u ∈ A, (∫ z, original G (projected α u) z) / d
  have h₀ := original_integrable hp (rest_poly α A)
  have h₁ := hi (center n)
  have h₂ : Integrable (fun z => ∑ u ∈ A, original G (projected α u) z) :=
    integrable_finsetSum A (f := fun u => original G (projected α u)) (fun u _ => hi u)
  have ha : Integrable (fun z => original G (rest α A) z + original G (projected α (center n)) z) :=
    h₀.add h₁
  rw [he, integral_add ha h₂, integral_add h₀ h₁,
    integral_finsetSum A (f := fun u => original G (projected α u)) (fun u _ => hi u),
    add_div, add_div, sum_div]

end

end NearTransversals.OneBlock
