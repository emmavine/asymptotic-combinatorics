module

public import ProperPlex.Translation.Sum

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

namespace Shift

variable (s : Shift B ε h u a)

theorem test_zero (hs : StepSize J ε h u) : s.Test 1 0 0 := by
  have he := hs.pos
  have hh := hs.hpos
  constructor
  · decide
  · simp
  · simp
  · simp
  · intro ω _
    simp only [Jet,Pi.one_apply,Pi.zero_apply,ofReal_one,ofReal_zero,sub_self,mul_zero,
      sub_zero,norm_zero]
    positivity

theorem test_one (hs : StepSize J ε h u) (hb : Bounds B L u v) (b : J) :
    s.Test (B.X b) (fun _ => B.σ a b) 1 := by
  refine ⟨by decide,fun ω hω => ?_,s.near b,fun ω _ => ?_,fun ω hω => ?_⟩
  · simpa only [pow_one] using hb.xs b _ hω
  · have hh := (hb.entry' a b).trans (pow_le_one₀ hb.small hb.scale)
    linarith
  · exact (s.close b _ hω).mono hs.pos.le (by linarith only [hs.hpos])

theorem test_two (hs : StepSize J ε h u) (hb : Bounds B L u v) :
    s.Test (B.X a ^ 2) ((2 * B.σ a a) • B.X a) 2 := by
  refine ⟨by decide,fun ω hω => ?_,fun ω hω => ?_,fun ω hω => ?_,fun ω hω => ?_⟩
  · rw [Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb.xs _ _ hω) _
  · rw [Pi.pow_apply,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (s.near a _ hω)
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    have hh := (hb.entry' a a).trans (pow_le_one₀ hb.small hb.scale)
    have hx := (hb.xs a _ hω).trans hb.scale
    apply (mul_le_of_le_one_right (by positivity) hx).trans
    linarith
  · simp only [Pi.pow_apply, Pi.smul_apply,smul_eq_mul]
    exact (hs.square (s.close a _ hω) ((hb.xs _ _ hω).trans hb.scale)
      ((hb.entry' _ _).trans (pow_le_one₀ hb.small hb.scale))).mono
        hs.pos.le (by linarith only [hs.hpos])

theorem test_three (hs : StepSize J ε h u) (hb : Bounds B L u v) (b : J) :
    s.Test (B.X a * B.X b ^ 2)
      (B.σ a a • B.X b ^ 2 + (2 * B.σ a b) • (B.X a * B.X b)) 3 := by
  have hc (i l) := (hb.entry' i l).trans (pow_le_one₀ hb.small hb.scale)
  refine ⟨by decide,fun ω hω => ?_,fun ω hω => ?_,fun ω hω => ?_,fun ω hω => ?_⟩
  · rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow,show u^3 = u * u^2 by ring]
    have hu := hb.small
    gcongr <;> exact hb.xs _ _ hω
  · rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (by positivity) (s.near _ _ hω)).trans
      (pow_le_one₀ (abs_nonneg _) (s.near _ _ hω))
  · simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    have hx (i) := (hb.xs i _ hω).trans hb.scale
    rw [show (3 : ℝ) = 1*1^2 + 2*1*(1*1) by norm_num]
    gcongr <;> first | exact hc _ _ | exact hx _
  · simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]
    exact hs.mixed (s.close a _ hω) (s.close b _ hω)
      ((hb.xs _ _ hω).trans hb.scale) (hc _ _) ((hb.xs _ _ hω).trans hb.scale) (hc _ _)

end Shift

theorem Steps.relations [DecidableEq Ω] (hs : Steps B ε h u)
    (hb : Bounds B L u v) (hd : 3 * L * u^2 ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Relations B u t := by
  constructor
  · intro a
    obtain ⟨s,h⟩ := hs.translate a
    exact s.by_parts hs.size hb hd ht ht' (s.test_zero hs.size) h
  · intro a b
    obtain ⟨s,h⟩ := hs.translate a
    exact s.by_parts hs.size hb hd ht ht' (s.test_one hs.size hb b) h
  · intro a
    obtain ⟨s,h⟩ := hs.translate a
    exact s.by_parts hs.size hb hd ht ht' (s.test_two hs.size hb) h
  · intro a b
    obtain ⟨s,h⟩ := hs.translate a
    exact s.by_parts hs.size hb hd ht ht' (s.test_three hs.size hb b) h

end

end ProperPlex.Stein
