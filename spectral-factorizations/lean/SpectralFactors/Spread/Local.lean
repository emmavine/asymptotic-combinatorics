module

public import SpectralFactors.Spread.Variance

@[expose] public section

/-! Uniform concentration for local families of tests. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget

namespace Spread

variable {X J : Type} {P : FinProd} {s : Finset X} {d : ℕ}
variable {F N U u t r : ℝ} {L : X → Finset P.ι} {f : X → P.Outcome → ℝ}

lemma pay_support {n : ℕ} (hd : 1 ≤ d) (hn : (n:ℝ) ≤ base d ^ 2) :
    2*Budget.rate d*n ≤ time d :=
  (mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) (rate_pos _).le)).trans
    ((pay hd).trans (time_ge hd))

lemma small_support (z : Data P s L f F N U) (hn : N ≤ d) :
    ((s.biUnion L).card : ℝ) ≤ base d ^ 2 := by
  refine z.support.trans ?_
  unfold base
  nlinarith [sq_nonneg ((d:ℝ)-1)]

lemma local_cert (hd : 1 ≤ d) (z : Data P s L f F N U) (hn : N ≤ d)
    (hu : 0 < u) (hv : 8*time d*U^2*F*N ≤ u^2) :
    Cert P (Budget.rate d) (fun i => if i ∈ s.biUnion L then exp (-time d) else 0)
      (fun ω => |(∑ a ∈ s, f a ω) - ∑ a ∈ s, P.expect (f a)| ≤ u) :=
  z.cert hu (time_ge hd) (pay_support hd (small_support z hn)) hv

lemma family (hd : 1 ≤ d) (A : Finset J) (S : J → Finset X)
    (loc : J → X → Finset P.ι) (g : J → X → P.Outcome → ℝ)
    (z : ∀ j ∈ A, Data P (S j) (loc j) (g j) F N U) (hn : N ≤ d)
    (hu : 0 < u) (hv : 8*time d*U^2*F*N ≤ u^2)
    (hc : ∀ i, ((A.filter (fun j => i ∈ (S j).biUnion (loc j))).card : ℝ) ≤ base d^10) :
    Guard P d 1 (fun ω => ∀ j ∈ A,
      |(∑ a ∈ S j, g j a ω) - ∑ a ∈ S j, P.expect (g j a)| ≤ u) := by
  exact Guard.local_family hd A (fun j => (S j).biUnion (loc j)) _ le_rfl
    (fun j hj => local_cert hd (z j hj) hn hu hv) hc

lemma charge (hd : 1 ≤ d) {n : ℕ} (hn : n ≤ 4 * (d*d)) : (n:ℝ) ≤ base d^10 := by
  have hb : 4 ≤ base d ^ 2 := (show (4:ℝ) ≤ 2^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (base_two hd) _)
  have hc : (n:ℝ) ≤ 4 * ((d:ℝ)*d) := by exact_mod_cast hn
  refine hc.trans ?_
  rw [← sq]
  have hz := le_base d
  calc
    _ ≤ base d ^ 2 * base d ^ 2 := by gcongr
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (base_one d) (by decide)

end Spread

end

end SpectralFactors
