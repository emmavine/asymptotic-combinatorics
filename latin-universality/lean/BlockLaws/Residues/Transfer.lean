module

public import BlockLaws.Residues.Progression
public import BlockLaws.Residues.Shift

@[expose] public section

/-!
# From a relative local estimate to periodic probabilities

The lower bound holds without a factor proportional to the modulus
multiplying the probability tail. This is essential for arbitrarily
large moduli.
-/

namespace BlockLaws.Residues

open Finset Comparison Real

noncomputable section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {Y : Ω → ℤ}
    {l : ℕ} {W μ H e T r : ℝ}

theorem atomized (hw : 0 < W) (hl : 2 ≤ l) (a : ℤ) (μ : ℝ) :
    HasSum (fun k : ℤ => (l:ℝ) * gauss W ((progression a l k : ℝ) - μ))
      (theta (W / (l:ℝ)^2) ((μ-a)/l)) := by
  have hl' : 0 < (l:ℝ) := by positivity
  rw [periodize hw hl']
  convert (gauss_summable hw hl' (μ-a)).hasSum.mul_left (l:ℝ) using 1
  funext k
  unfold progression
  push_cast
  congr 2
  ring

theorem lower_sum (hp : IsLaw p) (hw : 0 < W) (he : 0 ≤ e)
    (h : LocalEstimate p Y W μ H e T) (hl : 2 ≤ l) (a : ℤ) :
    theta (W/(l:ℝ)^2) ((μ-a)/l) - l * inClass p Y l a ≤
      (e + broader H) * theta (W/(l:ℝ)^2) 0 := by
  have hg := atomized hw hl a μ
  have hg' := atomized (show 0 < 2*W by positivity) hl a μ
  have hf := (progression_sum p Y hl a).mul_left (l:ℝ)
  have h₁ := (hg.mul_left e).add (hg'.mul_left (broader H))
  refine le_trans (hasSum_le ?_ (hg.sub hf) h₁) ?_
  · intro k
    simp only [Pi.sub_apply,Pi.add_apply,← mul_sub]
    rw [mul_left_comm e, mul_left_comm (broader H), ← mul_add]
    exact mul_le_mul_of_nonneg_left (lower_atom hp hw he h _) (Nat.cast_nonneg _)
  · have ha : 0 < W / (l:ℝ)^2 := by positivity
    have ha' : W / (l:ℝ)^2 ≤ 2 * W / (l:ℝ)^2 := by gcongr; linarith
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (theta_peak ha _) he)
      (mul_le_mul_of_nonneg_left
        ((theta_peak (ha.trans_le ha') _).trans (peak_antitone ha ha')) (broader_nn _))

theorem upper_sum (hp : IsLaw p) (hw : 0 < W) (he : 0 ≤ e)
    (h : LocalEstimate p Y W μ H e T) (hl : 2 ≤ l) (a : ℤ) :
    l * inClass p Y l a - theta (W/(l:ℝ)^2) ((μ-a)/l) ≤
      e * theta (W/(l:ℝ)^2) 0 + l * T := by
  let B (y : ℤ) := H^2 < radius W μ y
  have hg := atomized hw hl a μ
  have hf := (progression_sum p Y hl a).mul_left (l:ℝ)
  have ht := (part_sum p Y hl a B).mul_left (l:ℝ)
  refine le_trans (hasSum_le ?_ (hf.sub hg) ((hg.mul_left e).add ht)) ?_
  · intro k
    simp only [Pi.sub_apply,Pi.add_apply,← mul_sub]
    rw [mul_left_comm e,← mul_add]
    exact mul_le_mul_of_nonneg_left (upper_atom hp he h _) (Nat.cast_nonneg _)
  · exact add_le_add (mul_le_mul_of_nonneg_left (theta_peak (by positivity) _) he)
      (mul_le_mul_of_nonneg_left
        ((mass_mono hp (fun _ hw => hw.2)).trans h.2) (Nat.cast_nonneg l))

theorem corrected_error (hp : IsLaw p) (hw : 0 < W) (he : 0 ≤ e) (ht : 0 ≤ T)
    (hr : 1 ≤ r) (h : LocalEstimate p Y W μ H e T) (hl : 2 ≤ l) (a : ℤ) :
    |l * inClass p Y l a - theta (r * (W/(l:ℝ)^2)) ((μ-a)/l)| ≤
      (e + broader H + 2*(r-1)) * theta (W/(l:ℝ)^2 / 2) 0 + l*T := by
  let A := W / (l:ℝ)^2
  have ha : 0 < A := by unfold A; positivity
  have h₁ := lower_sum hp hw he h hl a
  have h₂ := upper_sum hp hw he h hl a
  have h₃ : |l * inClass p Y l a - theta A ((μ-a)/l)| ≤
      (e + broader H) * theta A 0 + l*T := by
    have hnn := mul_nonneg (broader_nn H) (theta_zero_nn A)
    have hnt := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) ht
    unfold A at *
    rw [abs_le]
    constructor <;> linarith
  have hp' : theta A 0 ≤ theta (A/2) 0 :=
    peak_antitone (by positivity) (by linarith)
  refine (abs_sub_le _ (theta A ((μ-a)/l)) _).trans ?_
  refine (add_le_add h₃ (variance_shift ha hr _)).trans ?_
  have hd := mul_le_mul_of_nonneg_left hp' (add_nonneg he (broader_nn H))
  unfold A at *
  linarith

theorem class_at_mean (hp : IsLaw p) (hw : 0 < W) (he : 0 ≤ e)
    (h : LocalEstimate p Y W μ H e T) (hl : 2 ≤ l) :
    1 + exp (-(π*(W/(l:ℝ)^2))) - 2 * (π/W + e + broader H) ≤
      l * inClass p Y l ⌊μ⌋ := by
  have hl' : 0 < (l:ℝ) := by positivity
  let b := π/W + e + broader H
  have hb : 0 ≤ b := add_nonneg (by positivity) (broader_nn H)
  have ha : 0 < W / (l:ℝ)^2 := by positivity
  have ht : exp (-(π*(W/(l:ℝ)^2))) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg pi_pos.le ha.le))
  rcases le_or_gt b 1 with h₁ | h₁
  · have h₂ := mul_le_mul_of_nonneg_left (peak_lower ha) (sub_nonneg.mpr h₁)
    have h₃ := mul_le_mul_of_nonneg_left ht hb
    have h₄ := near_mean hw hl' μ
    have h₅ := lower_sum hp hw he h hl ⌊μ⌋
    unfold b at *
    linarith
  · have hx : 0 ≤ l * inClass p Y l ⌊μ⌋ :=
      mul_nonneg hl'.le (mass_nonneg hp _)
    unfold b at *
    linarith

end
end BlockLaws.Residues
