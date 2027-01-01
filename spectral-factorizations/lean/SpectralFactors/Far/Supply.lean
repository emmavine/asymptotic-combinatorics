module

public import SpectralFactors.Far.Restart

@[expose] public section

/-! Power bounds for the second thinning and the final bisection. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

namespace Scale

variable {d D s : ℕ} {x v Q t : ℝ} (b : Scale d x v)
include b

lemma supply_size (hs : (d:ℝ) ≤ 2*s*x^2) (hs' : s ≤ d)
    (hQ : Q = x^500*s/(4*d)) : x^497 ≤ Q ∧ 2*Q ≤ d := by
  have hx := b.pos
  have hd : (0:ℝ) < d := by exact_mod_cast b.d_pos
  constructor
  · rw [hQ,le_div_iff₀ (by positivity)]
    have hh := b.step (by norm_num : (8:ℝ) ≤ 100000) (by decide : 499 < 500)
    linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ x^497),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg s)]
  have he : Q ≤ x^500 := by
    rw [hQ,div_le_iff₀ (by positivity)]
    have hu : (s:ℝ) ≤ d := by exact_mod_cast hs'
    exact mul_le_mul_of_nonneg_left (by linarith only [hd,hu]) (by positivity)
  have hh := (b.step (by norm_num : (2:ℝ) ≤ 100000) (by decide : 500 < 20000)).trans b.degree
  linarith only [he,hh]

lemma supply_draw (hQ : x^497 ≤ Q) (ht : 0 < t)
    (hw : t*((1/x^500)*(s/x^4)/128) = Q/x^4/128) :
    Reserve.Draw d t ((1/x^500)*(s/x^4)/128) Q (Q/x^8) := by
  have hx := b.pos
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  refine ⟨b.d_pos,ht,hq,by positivity,?_,?_,b.variance hQ (by decide)⟩
  · linarith only [b.small hq.le (by decide : 0 < 8),hq]
  rw [hw]
  have hh := (b.step (by norm_num : (12288:ℝ) ≤ 100000) (by decide : 5 < 497)).trans hQ
  apply (mul_le_mul_of_nonneg_left b.clock (by norm_num : (0:ℝ) ≤ 96)).trans
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [hh]

lemma allocation (hD : D ≤ d) (hs : (d:ℝ) ≤ 2*s*x^2) (hs' : s ≤ d)
    (ht : t = x^1000/(4*d)) (hQ : Q = x^500*s/(4*d)) :
    Allocate.Setup d D s (1/x^500) (s/x^4) (s/x^508) t Q (Q/x^5)
      (Q/x^8) (Q/x^7) (x^10) := by
  have hx := b.pos
  have hd : (0:ℝ) < d := by exact_mod_cast b.d_pos
  obtain ⟨hq,hcap⟩ := b.supply_size hs hs' hQ
  have hp : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have ht' : 0 < t := by rw [ht]; positivity
  have hw : t*((1/x^500)*(s/x^4)/128) = Q/x^4/128 := by rw [ht,hQ]; field_simp
  have hhalf := b.half_rules (g:=5) (e:=7) (by decide) (by decide) hcap
    ((b.mono (by decide : 300 ≤ 497)).trans hq) (by decide) (by decide)
  refine ⟨hD,hs',by positivity,?_,b.supply_draw hq ht' hw,?_,?_,?_,hhalf,?_⟩
  · rw [ht]
    exact le_of_eq (by field_simp)
  · rw [ht,hQ]
    field_simp
  · have he : t*(2*(s/x^508)) = 2*(Q/x^8) := by rw [ht,hQ]; field_simp
    rw [he,show 2*(Q/x^8)+Q/x^8 = 3*Q/x^8 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := b.step (by norm_num : (3:ℝ) ≤ 100000) (by decide : 7 < 8)
    linarith only [mul_le_mul_of_nonneg_right hh hp.le]
  · rw [hw]
    field_simp
    linarith only [b.large]
  have he := b.ratio hq (by decide : 7 < 497) (by norm_num : (1:ℝ) ≤ 100000)
  have hh : 2*(Q/x^7) ≤ Q/x^5/256 := by
    field_simp
    linarith only [b.grow (by decide : 0 < 2)]
  linarith only [he,hh]

lemma supply_plan (hd : D+s=d) (hs : (d:ℝ) ≤ 2*s*x^2) (hcap : 2*(s:ℝ) ≤ d) :
    ∃ ε L t Q h δ η M : ℝ, Repair.Setup d D s (v*d) (s/x^4) (1/x^500) ε L t Q h δ η M
      (s/x^4/2) := by
  let t := x^1000/(4*d)
  let Q := x^500*s/(4*d)
  exact ⟨s/x^508,x^510,t,Q,Q/x^5,Q/x^8,Q/x^7,x^10,hd,b.restart (by omega) hs hcap,
    b.allocation (by omega) hs (by omega) rfl rfl,b.remaining hs⟩

end Scale
end

end SpectralFactors.Far
