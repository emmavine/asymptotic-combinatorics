module

public import SpectralFactors.Tests.Family

@[expose] public section

/-! Summing tests of all ranks without a bound on the number of coordinates. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

variable {P : FinProd} {r : ℝ}

namespace Cert

lemma ranks_cost (B t : ℝ) (m : ℕ) {b : ℝ}
    (hB : 0 ≤ B) (hsmall : B * exp (-t) ≤ 1 / 2)
    (hb : 2 * (B * exp (-t)) ≤ b) :
    (∑ j ∈ Ico 1 m, B ^ j * exp (-(t * j))) ≤ b := by
  have he (j : ℕ) : B ^ j * exp (-(t * j)) = (B * exp (-t)) ^ j := by
    rw [mul_pow,← exp_nat_mul]
    ring_nf
  simp_rw [he]
  have hx : 0 ≤ B * exp (-t) := mul_nonneg hB (exp_pos _).le
  have hlt : B * exp (-t) < 1 := by linarith
  apply (geom_sum_Ico_le_of_lt_one hx hlt).trans
  rw [pow_one]
  refine le_trans ?_ hb
  rw [div_le_iff₀ (by linarith : 0 < 1 - B * exp (-t))]
  nlinarith [mul_le_mul_of_nonneg_left hsmall hx]

theorem ranked {I : Type} (m : ℕ) (A : ℕ → Finset I) (L : I → Finset P.ι)
    (g : I → P.Outcome → Prop) {B t b : ℝ}
    (hB : 0 ≤ B) (hsmall : B * exp (-t) ≤ 1 / 2)
    (hb : 2 * (B * exp (-t)) ≤ b)
    (hc : ∀ j ∈ Ico 1 m, ∀ i, (((A j).filter (fun a => i ∈ L a)).card : ℝ) ≤ B ^ j)
    (h : ∀ j ∈ Ico 1 m, ∀ a ∈ A j,
      Cert P r (fun i => if i ∈ L a then exp (-(t * j)) else 0) (g a)) :
    Cert P r (fun _ => b) (fun ω => ∀ j ∈ Ico 1 m, ∀ a ∈ A j, g a ω) := by
  have hu (j : ℕ) (hj : j ∈ Ico 1 m) :=
    indexed (A j) L (exp (-(t*j))) (B ^ j) g (h j hj) (exp_pos _).le (hc j hj)
  exact (family (Ico 1 m) (fun j _ => B^j * exp (-(t*j)))
    (fun j ω => ∀ a ∈ A j, g a ω) hu).mono fun _ => ranks_cost B t m hB hsmall hb

theorem all {I : Type} (s : Finset I) (a : ℝ) (g : I → P.Outcome → Prop)
    (h : ∀ j ∈ s, Cert P r (fun _ => a) (g j)) :
    Cert P r (fun _ => s.card * a) (fun ω => ∀ j ∈ s, g j ω) := by
  exact (family s (fun _ _ => a) g h).mono fun _ => by simp

theorem lift {S : Finset P.ι} {a : ℝ} {g : P.Outcome → Prop} (ha : 0 ≤ a)
    (h : Cert P r (fun i => if i ∈ S then a else 0) g) :
    Cert P r (fun _ => a) g :=
  h.mono fun _ => by split <;> first | exact ha | exact le_rfl

end Cert

end

end SpectralFactors
