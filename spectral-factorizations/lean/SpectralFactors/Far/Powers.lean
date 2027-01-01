module

public import SpectralFactors.Far.Statement

@[expose] public section

/-! Power inequalities shared by all three restrictions. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

namespace Scale

variable {d : ℕ} {x v Q p : ℝ} {i j l g e n : ℕ}
    (b : Scale d x v)

include b

lemma pos : 0 < x := by linarith only [b.large]

lemma one : 1 ≤ x := by linarith only [b.large]

lemma mono (h : i ≤ j) : x^i ≤ x^j := pow_le_pow_right₀ b.one h

lemma grow (h : 0 < i) : 100000 ≤ x^i := b.large.trans (le_self_pow₀ b.one h.ne')

lemma step {c : ℝ} (hc : c ≤ 100000) (h : i < j) : c*x^i ≤ x^j := by
  calc
    _ ≤ x*x^i := mul_le_mul_of_nonneg_right (hc.trans b.large) (pow_nonneg b.pos.le _)
    _ = x^(i+1) := (pow_succ' _ _).symm
    _ ≤ x^j := b.mono h

lemma d_large : 100000 ≤ (d:ℝ) := (b.grow (by decide : 0 < 20000)).trans b.degree

lemma d_pos : 0 < d := by
  exact_mod_cast (show (0:ℝ) < d by linarith only [b.d_large])

lemma d_four : 4 ≤ d := by
  exact_mod_cast (show (4:ℝ) ≤ d by linarith only [b.d_large])

lemma x_le_d : x ≤ d :=
  (le_self_pow₀ b.one (by decide : 20000 ≠ 0)).trans b.degree

lemma variance (hQ : x^n ≤ Q) (he : e*2+1 < n) :
    48*Budget.time d*Q ≤ (Q/x^e)^2 := by
  have hx := b.pos
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hh := (b.step (by norm_num : (48:ℝ) ≤ 100000) he).trans hQ
  rw [pow_succ',pow_mul] at hh
  calc
    _ ≤ 48*x*Q := by gcongr; exact b.clock
    _ ≤ _ := by
      rw [div_pow,le_div_iff₀ (by positivity)]
      convert mul_le_mul_of_nonneg_right hh hq.le using 1 <;> ring

lemma small (hQ : 0 ≤ Q) (he : 0 < e) : Q/x^e ≤ Q/2 := by
  have hx : 2 ≤ x^e := by linarith only [b.grow he]
  exact div_le_div_of_nonneg_left hQ (by norm_num) hx

lemma ratio (hQ : x^n ≤ Q) (hi : i < n) {c : ℝ} (hc : c ≤ 100000) :
    c ≤ Q/x^i := by
  rw [le_div_iff₀ (pow_pos b.pos _)]
  exact (b.step hc hi).trans hQ

lemma rules (hL : 0 < l) (hg : 0 < g) (he : 0 < e) (hcap : 2*Q ≤ d)
    (hQ : x^(l*30) ≤ Q) (hgap : g < l*30) (herr : e*2+1 < l*30)
    (hp : 0 < p) (hp' : p ≤ 1) (hw : 128*x^g ≤ x^l*p) :
    Bisect.Rules d (x^l) Q (Q/x^g) (Q/x^e) p := by
  have hx := b.pos
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  refine ⟨b.d_four,by linarith only [b.grow hL],
    b.clock.trans (le_self_pow₀ b.one hL.ne'),by rwa [← pow_mul],hcap,
    b.small hq.le hg,b.ratio hQ hgap (by norm_num),hp,hp',?_,by positivity,
    b.small hq.le he,?_⟩
  · rw [← mul_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ = 128*x^g*Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw hq.le
  have ht := Budget.time_ge b.d_pos
  exact (mul_le_mul_of_nonneg_right (by linarith only [ht] :
    16*Budget.time d ≤ 48*Budget.time d) hq.le).trans (b.variance hQ herr)

lemma half_rules (hg : 0 < g) (he : 0 < e) (hcap : 2*Q ≤ d)
    (hQ : x^300 ≤ Q) (hgap : g < 10) (herr : e*2+1 < 300) :
    Bisect.Rules d (x^10) Q (Q/x^g) (Q/x^e) (1/2) := by
  apply b.rules (by decide) hg he hcap hQ (by omega) herr (by norm_num) (by norm_num)
  linarith only [b.step (by norm_num : (256:ℝ) ≤ 100000) hgap]

end Scale
end

end SpectralFactors.Far
