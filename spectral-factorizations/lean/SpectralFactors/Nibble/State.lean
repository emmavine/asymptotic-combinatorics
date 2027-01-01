module

public import SpectralFactors.Nibble.Terms

@[expose] public section

/-! Deterministic consequences of the test tolerances. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

/-- Accuracy is imposed even for tests centered at covered points. -/
def Accurate (a z : ℝ) (V : Finset C) : Prop :=
  ∀ j, |((A.termsLeft V j).card : ℝ) - (A.terms j).card * z ^ power j| ≤
    err a z * z ^ power j * d

def Ready (a z : ℝ) (P : Finset B) : Prop :=
  A.Matching P ∧ A.Accurate a z (A.vacant P)

lemma start (q : Scale d D a) : A.Ready a 1 ∅ := by
  constructor
  · intro b hb
    exact False.elim (notMem_empty b hb)
  intro j
  have ha := q.pos
  simp [termsLeft, err]
  positivity

lemma accurate_degree {V : Finset C} (h : A.Accurate a z V) {c : C} (hc : c ∈ V) :
    |((A.activeStar V c).card : ℝ) - D * z ^ 2| ≤ err a z * z ^ 2 * d := by
  simpa only [A.pair_count V hc, A.pair_size, show power (Sum.inl c : C ⊕ L) = 2 from rfl]
    using h (.inl c)

lemma accurate_line {V : Finset C} (h : A.Accurate a z V) (l : L) :
    |((V ∩ A.line l).card : ℝ) - (A.line l).card * z| ≤ err a z * z * d := by
  simpa only [A.line_count, A.line_size, show power (Sum.inr l : C ⊕ L) = 1 from rfl,
    pow_one] using h (.inr l)

lemma line_upper (q : Scale d D a) (hz : a ≤ z)
    {V : Finset C} (h : A.Accurate a z V) (l : L) :
    ((V ∩ A.line l).card : ℝ) ≤ (1 + 2 * err a z) * z * (A.line l).card := by
  have he := q.err_pos hz
  have hp := q.pos.trans_le hz
  have hd : (d : ℝ) ≤ 2 * (A.line l).card := by exact_mod_cast A.lower l
  linarith [(abs_le.mp (A.accurate_line h l)).2,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ err a z * z by positivity)]

lemma vacant_upper (q : Scale d D a) (hz : a ≤ z)
    {P : Finset B} (h : A.Ready a z P) :
    A.U P ≤ (1 + 2 * err a z) * z * A.m := by
  have hv := coverage (A.vacant P) A.line A.frequency
  have ht := coverage univ A.line A.frequency
  simp only [univ_inter, card_univ] at ht
  have hv' : (∑ l, (((A.vacant P) ∩ A.line l).card : ℝ)) =
      (A.vacant P).card * (2 * (d : ℝ)) := by exact_mod_cast hv
  have ht' : (∑ l, ((A.line l).card : ℝ)) =
      Fintype.card C * (2 * (d : ℝ)) := by exact_mod_cast ht
  have hu := sum_le_sum (s := univ) (fun l _ => A.line_upper q hz h.2 l)
  rw [← mul_sum, hv', ht', A.size_vacant h.1] at hu
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 6 * d by have := q.dpos; positivity)
  unfold m
  linarith

lemma alive_lower (q : Scale d D a) (hz : a ≤ z)
    {P : Finset B} (h : A.Ready a z P) :
    (1 - 2 * err a z) * step a * A.U P ≤
      rate D a z * (A.live (A.vacant P)).card := by
  have he := q.err_pos hz
  have hp := q.pos.trans_le hz
  have hh (c : C) (hc : c ∈ A.vacant P) :
      (1 - 2 * err a z) * (D * z ^ 2) ≤ ((A.activeStar (A.vacant P) c).card : ℝ) := by
    linarith [(abs_le.mp (A.accurate_degree h.2 hc)).1,
      mul_le_mul_of_nonneg_left q.d_le (show 0 ≤ err a z * z ^ 2 by positivity)]
  have hs := sum_le_sum hh
  have hsum : (∑ c ∈ A.vacant P, ((A.activeStar (A.vacant P) c).card : ℝ)) =
      (A.live (A.vacant P)).card * (3 : ℝ) := by exact_mod_cast A.sum_active (A.vacant P)
  rw [sum_const, nsmul_eq_mul, A.size_vacant h.1, hsum] at hs
  unfold rate
  rw [div_mul_eq_mul_div, le_div_iff₀ (by have := q.Dpos; positivity)]
  linarith [mul_le_mul_of_nonneg_left hs q.step_pos.le]

end Frame

end

end SpectralFactors.Nibble
