module

public import PositivePermanents.Bounded.Induction

@[expose] public section

/-! Uniform two-sided bounds at the original normalization. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema

namespace Bounded

variable {d n Q : ℕ} {w : Weights d n} {A S : Finset (Point d n)} {F K M t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

theorem real_upper (hA : Family w F A) (hq : (keep w A K).card ≤ Q) :
    realSum w A K ≤ Q := by
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun u hu => hA.mass _ (mem_filter.mp hu).1).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr hq

theorem bounded (hd : 3 ≤ d) (ha : Accurate d) (hf : Few d)
    (hp : Blocks.LawPositive d) : Bounded d := by
  obtain ⟨F,hF,ha⟩ := ha
  intro α D Q hα hD hDQ
  obtain ⟨t,ht,ht'⟩ := hf α D F Q hα hD hF hDQ
  obtain ⟨c,hc,N,hN,hc'⟩ := positive_sum hd hp Q hF ht
  refine ⟨c/4,by positivity,?_⟩
  intro ε he
  obtain ⟨L,_,h⟩ := ha t ht Q (min ε (c/4)) (by positivity)
  refine ⟨N+L,by omega,?_⟩
  intro n hn w hw hv
  obtain ⟨A,hA,h⟩ := h n (by omega) w hw
  have hn' : 0 < n := by omega
  have hq := ht' n hn' w hw hv A hA
  have hu := (Complex.abs_re_le_norm _).trans (h hq)
  rw [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hu
  change |normalized w n - multiplier w * realSum w A (n*t)| ≤ _ at hu
  obtain ⟨hm,hm'⟩ := multiplier_range hw (by omega) hn'
  have hm₀ : 0 ≤ multiplier w := by linarith
  constructor
  · have hh := (mul_le_mul_of_nonneg_left (real_upper hA hq) hm₀).trans
      (mul_le_of_le_one_left (by positivity) hm')
    linarith [(abs_le.mp (hu.trans (min_le_left _ _))).2]
  · intro hs
    have hh := mul_le_mul hm (hc' n (by omega) w hw hs A hA hq) hc.le hm₀
    linarith [(abs_le.mp (hu.trans (min_le_right _ _))).1]

end Bounded

end

end PositivePermanents
