module

public import SpectralFactors.Spread.Local

@[expose] public section

/-! Concentration around a sum of expectations on arbitrary sets. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget

namespace Spread

variable {X J : Type} {P : FinProd} {s : Finset X} {d : ℕ}
variable {F N U u t r : ℝ} {L : X → Finset P.ι} {f : X → P.Outcome → ℝ}

/-- The extra term in the exponent pays for supports of unbounded size. -/
def clock (d : ℕ) (N : ℝ) := time d + 4*N / base d^10

theorem aggregate (hd : 1 ≤ d) (z : Data P s L f F N U) (hu : 0 < u)
    (hv : 8*clock d N*U^2*F*N ≤ u^2) :
    Guard P d 1 (fun ω => |(∑ a ∈ s, f a ω) - ∑ a ∈ s, P.expect (f a)| ≤ u) := by
  have hn := (Nat.cast_nonneg _).trans z.size
  have hb := base_pos d
  have ht : time d ≤ clock d N := le_add_of_nonneg_right (by positivity)
  have he : 2*Budget.rate d*(s.biUnion L).card ≤ clock d N := by
    refine (global_pay hd _).trans ?_
    unfold clock
    gcongr
    exact z.support
  exact Guard.single hd ht (z.cert hu ((time_ge hd).trans ht) he hv)

/-- A sufficient pair of variance checks. The second check handles large sets. -/
lemma split_clock {a : ℝ} (hn : 0 ≤ N) (ha : 0 ≤ a)
    (h₁ : 16*time d*U^2*F ≤ a^2*N)
    (h₂ : 64*U^2*F ≤ a^2*base d^10) :
    8*clock d N*U^2*F*N ≤ (a*N)^2 := by
  have hb := base_pos d
  have h₃ : 64*U^2*F/base d^10 ≤ a^2 := (div_le_iff₀ (by positivity)).2 h₂
  unfold clock
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₁ hn,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg N)]

lemma transfer {a b c v : ℝ} (h : |a-b| ≤ u) (h' : |b-c| ≤ v) :
    |a-c| ≤ u+v := by
  rw [← sub_add_sub_cancel a b c]
  exact (abs_add_le _ _).trans (add_le_add h h')

lemma sum_error (s : Finset X) (p q : X → ℝ)
    (he : ∀ a ∈ s, |p a - q a| ≤ U) :
    |(∑ a ∈ s, p a) - ∑ a ∈ s, q a| ≤ U*s.card := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum he).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm]))

end Spread

end

end SpectralFactors
