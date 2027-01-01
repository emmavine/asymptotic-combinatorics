module

public import SpectralFactors.Spread.Global

@[expose] public section

/-! Replacing probabilities by prescribed marginal laws. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget

namespace Spread

variable {X J : Type} {P : FinProd} {s : Finset X} {d : ℕ}
variable {F N U u t r : ℝ} {L : X → Finset P.ι} {f : X → P.Outcome → ℝ}

/-- A deterministic target can be substituted term by term. -/
lemma target (hd : 1 ≤ d) (z : Data P s L f F N U) (hu : 0 < u)
    (hv : 8*clock d N*U^2*F*N ≤ u^2) (p : X → ℝ)
    {v : ℝ} (hv0 : 0 ≤ v) (he : ∀ a ∈ s, |P.expect (f a) - p a| ≤ v) :
    Guard P d 1 (fun ω => |(∑ a ∈ s, f a ω) - ∑ a ∈ s, p a| ≤ u+v*N) := by
  apply (aggregate hd z hu hv).imp
  intro ω h
  exact transfer h ((sum_error s (fun a => P.expect (f a)) p he).trans
    (mul_le_mul_of_nonneg_left z.size hv0))

lemma targets (hd : 1 ≤ d) (A : Finset J) (S : J → Finset X)
    (loc : J → X → Finset P.ι) (g : J → X → P.Outcome → ℝ)
    (z : ∀ j ∈ A, Data P (S j) (loc j) (g j) F N U) (hn : N ≤ d)
    (hu : 0 < u) (hv : 8*time d*U^2*F*N ≤ u^2)
    (hc : ∀ i, ((A.filter (fun j => i ∈ (S j).biUnion (loc j))).card : ℝ) ≤ base d^10)
    (p : J → X → ℝ) {v : ℝ} (hv0 : 0 ≤ v)
    (he : ∀ j ∈ A, ∀ a ∈ S j, |P.expect (g j a) - p j a| ≤ v) :
    Guard P d 1 (fun ω => ∀ j ∈ A,
      |(∑ a ∈ S j, g j a ω) - ∑ a ∈ S j, p j a| ≤ u+v*N) := by
  apply (family hd A S loc g z hn hu hv hc).imp
  intro ω h j hj
  exact transfer (h j hj) ((sum_error _ (fun a => P.expect (g j a)) _ (he j hj)).trans
    (mul_le_mul_of_nonneg_left (z j hj).size hv0))

lemma pure_guard {P : FinProd} {g : P.Outcome → Prop} (d : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ ω, g ω) : Guard P d z g :=
  Cert.pure (fun _ => mul_nonneg hz (fee_pos _).le) h

end Spread

end

end SpectralFactors
