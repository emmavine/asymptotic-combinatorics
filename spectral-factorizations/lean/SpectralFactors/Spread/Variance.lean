module

public import SpectralFactors.Bonds.Degrees

@[expose] public section

/-! Support, influence and variance for sums of local observables. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget

namespace Spread

variable {X J : Type} {P : FinProd} {s : Finset X} {d : ℕ}
variable {F N U u t r : ℝ} {L : X → Finset P.ι} {f : X → P.Outcome → ℝ}

/-- A list of terms, each with a small support and bounded oscillation. -/
structure Data (P : FinProd) (s : Finset X) (L : X → Finset P.ι) (f : X → P.Outcome → ℝ)
    (F N U : ℝ) : Prop where
  size : (s.card : ℝ) ≤ N
  arity : ∀ a ∈ s, (L a).card ≤ 4
  freq : ∀ c, Blocks.freq s L c ≤ F
  dep : ∀ a ∈ s, P.DependsOn (f a) (L a)
  osc : ∀ a ∈ s, ∀ ω ω', |f a ω - f a ω'| ≤ U
  pos : 0 ≤ F

lemma Data.support (z : Data P s L f F N U) : ((s.biUnion L).card : ℝ) ≤ 4*N := by
  have hh : ((s.biUnion L).card : ℝ) ≤ ∑ a ∈ s, ((L a).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  rw [← Blocks.total] at hh
  exact hh.trans ((Blocks.total_le s L (m:=4)
    (fun a ha => by exact_mod_cast z.arity a ha)).trans
    (mul_le_mul_of_nonneg_left z.size (by norm_num)))

lemma Data.variance (z : Data P s L f F N U) :
    (∑ c, (U * Blocks.freq s L c)^2) ≤ 4*U^2*F*N := by
  have hu (c : P.ι) (_ : c ∈ univ) :
      (U*Blocks.freq s L c)^2 ≤ U^2*F*Blocks.freq s L c := by
    rw [mul_pow,sq (Blocks.freq _ _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (z.freq c) (Blocks.freq_nonneg _ _ _)) (sq_nonneg _)
  have ht := Blocks.total_le s L (m:=4) (fun a ha => by exact_mod_cast z.arity a ha)
  have hf := ht.trans (mul_le_mul_of_nonneg_left z.size (by norm_num))
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  have hF := z.pos
  exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ U^2*F by positivity)).trans_eq (by ring)

lemma Data.cert (z : Data P s L f F N U) (hu : 0 < u) (ht : 1 ≤ t)
    (hp : 2*r*(s.biUnion L).card ≤ t) (hv : 8*t*U^2*F*N ≤ u^2) :
    Cert P r (fun i => if i ∈ s.biUnion L then exp (-t) else 0)
      (fun ω => |(∑ a ∈ s, f a ω) - ∑ a ∈ s, P.expect (f a)| ≤ u) := by
  rw [← Average.sum]
  refine Cert.bounded (Blocks.depends s L f z.dep) (Blocks.diff s L f z.dep z.osc) hu ht hp ?_
  linarith only [hv,mul_le_mul_of_nonneg_left z.variance (show 0 ≤ 2*t by linarith)]

lemma osc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ U) (hb : 0 ≤ b ∧ b ≤ U) : |a-b| ≤ U := by
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

end Spread

end

end SpectralFactors
