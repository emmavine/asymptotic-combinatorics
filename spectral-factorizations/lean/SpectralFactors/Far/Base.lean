module

public import SpectralFactors.Far.Powers

@[expose] public section

/-! The initial thinning and the integer reserve degree. -/

namespace SpectralFactors.Far

open Finset Real
open scoped Classical

noncomputable section

namespace Scale

variable {d s : ℕ} {x v Q : ℝ} (b : Scale d x v)
include b

lemma target : x^19998 ≤ (d:ℝ)/x^2 := by
  rw [le_div_iff₀ (pow_pos b.pos _),← pow_add]
  exact b.degree

lemma target_cap : 2*((d:ℝ)/x^2) ≤ d := by
  have hh := b.small (Nat.cast_nonneg d) (by decide : 0 < 2)
  linarith

lemma round (hQ : x^19998 ≤ Q) :
    ∃ s : ℕ, Q/2 ≤ s ∧ (s:ℝ) ≤ Q ∧ |Q-s-(1/x^4)*Q/2| ≤ Q/x^10 := by
  have hx := b.pos
  have hq : (4:ℝ) ≤ Q := by linarith only [hQ,b.grow (by decide : 0 < 19998)]
  have he := b.ratio hQ (by decide : 10 < 19998) (by norm_num : (1:ℝ) ≤ 100000)
  have hz : (1:ℝ)/x^4 ≤ 1/2 := b.small (by norm_num) (by decide)
  have hz' : 0 ≤ (1/x^4)*Q := mul_nonneg (by positivity) (by linarith)
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ Q by linarith)
  let y := Q-(1/x^4)*Q/2
  have hy : 0 ≤ y := by unfold y; linarith
  have hl := Nat.floor_le hy
  have hu := Nat.lt_floor_add_one y
  refine ⟨⌊y⌋₊,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> unfold y at * <;> linarith

lemma thinning (hQ : Q = (d:ℝ)/x^2) :
    Reserve.Draw d (1/x^2) ((1/x)^2*d/8) Q (Q/x^10) := by
  have hx := b.pos
  have hq : x^19998 ≤ Q := by rw [hQ]; exact b.target
  have hp : 0 < Q := lt_of_lt_of_le (by positivity) hq
  refine ⟨b.d_pos,by positivity,hp,by positivity,?_,?_,b.variance hq (by decide)⟩
  · linarith only [b.small hp.le (by decide : 0 < 10),hp]
  have he : (1/x^2)*((1/x)^2*d/8) = (Q/x^2)/8 := by rw [hQ]; field_simp
  rw [he]
  have hh := (b.step (by norm_num : (768:ℝ) ≤ 100000)
    (by decide : 3 < 19998)).trans hq
  apply (mul_le_mul_of_nonneg_left b.clock (by norm_num : (0:ℝ) ≤ 96)).trans
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [hh]

lemma adjustment (hQ : x^19998 ≤ Q) (hr : |Q-s-(1/x^4)*Q/2| ≤ Q/x^10) :
    Reserve.Adjustment Q (Q/x^3) (Q/x^10) (1/x^4) s := by
  have hx := b.pos
  have hq : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  refine ⟨by positivity,b.small (by norm_num) (by decide),hr,?_,?_⟩
  · field_simp
    linarith only [b.grow (by decide : 0 < 3)]
  have h₁ : 2*(Q/x^10) ≤ Q/x^3/4 := by
    field_simp
    linarith only [b.grow (by decide : 0 < 7)]
  have h₂ : (1/x^4)*Q/2 ≤ Q/x^3/4 := by
    field_simp
    linarith only [b.large]
  linarith only [h₁,h₂,(abs_le.mp hr).2]

lemma base_plan (hQ : Q = (d:ℝ)/x^2) (hs : (s:ℝ) ≤ Q)
    (hr : |Q-s-(1/x^4)*Q/2| ≤ Q/x^10) :
    ∃ θ L Q' a ε z : ℝ,
      Reserve.Setup d s (1/x) θ L Q' a ε z ∧ (s:ℝ)/x^4 ≤ a/2 := by
  have hx := b.pos
  have hq : x^19998 ≤ Q := by rw [hQ]; exact b.target
  have hp : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have cap : 2*Q ≤ d := by rw [hQ]; exact b.target_cap
  have hhalf := b.half_rules (g:=3) (e:=10) (by decide) (by decide) cap
    ((b.mono (by decide : 300 ≤ 19998)).trans hq) (by decide) (by decide)
  refine ⟨1/x^2,x^10,Q,Q/x^3,Q/x^10,1/x^4,
    ⟨by positivity,(div_le_one b.pos).mpr b.one,
      b.thinning hQ,?_,?_,?_,hhalf,b.adjustment hq hr⟩,?_⟩
  · exact (b.small (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 2)).trans (by norm_num)
  · rw [hQ]; ring
  · have he : (1/x^2)*((1/x)^2*d/8)/2 = (Q/x^2)/16 := by rw [hQ]; field_simp; ring
    rw [he]
    field_simp
    linarith only [b.large]
  apply (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ x^4)).trans
  field_simp
  linarith only [b.large]

end Scale
end

end SpectralFactors.Far
