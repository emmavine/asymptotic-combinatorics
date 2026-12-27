module

public import HamBip.Taylor.Templates
public import LatinSeq.Variance.Count
public import LatinSeq.Moments.Bound
public import LatinSeq.NormExp.Main

/-!
# The variance of the Taylor polynomial

The proof is that of `LatinSeq.Moments.stepTaylorVariance`, for `TaylorH`.
-/

@[expose] public section

namespace HamBip.Conc

open Finset Filter Real LatinSeq.Moments
open LatinSeq (Bip regs Emu bsize Pat inj comps pdens)
open Finset Equiv Filter
open OneFactorizations.Variance (ov)
open scoped Classical Topology

noncomputable section

/-- The variance of the Taylor polynomial of `log W` of the Hamiltonian pairs. -/
theorem taylorVarianceH (cv : LatinSeq.CountVariance) (tpl : TemplatesH) : ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
    Emu n j (fun G => (TaylorH L n j G - Emu n j (TaylorH L n j)) ^ 2) ≤ C * ((j : ℝ)⁻¹) ^ 3 := by
  intro L
  obtain ⟨K, v, w, H, -, hex, C, hT⟩ := tpl L
  choose D hD0 hD using fun i => cv (v i) (w i) (H i) (hex i)
  refine ⟨K * ∑ i, |C| ^ 2 * D i, mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => mul_nonneg (by positivity) (hD0 i)),
    ?_⟩
  filter_upwards [hT, eventually_all.2 hD, eventually_ge_atTop 1] with n hT hD hn j hbj hjn
  obtain ⟨κ, c, hc, hP⟩ := hT j hbj hjn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change EL n j (fun G => (TaylorH L n j G - EL n j (TaylorH L n j)) ^ 2) ≤ _
  refine (var_le hjn _ (κ + ∑ i, c i * EL n j (inj (H i)))).trans ?_
  have cs : ∀ G ∈ regs n j, (TaylorH L n j G - (κ + ∑ i, c i * EL n j (inj (H i)))) ^ 2 ≤
      K * ∑ i, c i ^ 2 * (inj (H i) G - EL n j (inj (H i))) ^ 2 := by
    intro G hG
    have e : TaylorH L n j G - (κ + ∑ i, c i * EL n j (inj (H i))) =
        ∑ i, c i * (inj (H i) G - EL n j (inj (H i))) := by
      rw [hP G hG, add_sub_add_left_eq_sub, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [card_univ, Fintype.card_fin]
    simp only [mul_pow]
  refine (EL_mono cs).trans ?_
  rw [P_mul _ _ fun G => ∑ i, c i ^ 2 * (inj (H i) G - EL n j (inj (H i))) ^ 2,
    P_sum _ _ fun i G => c i ^ 2 * (inj (H i) G - EL n j (inj (H i))) ^ 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [P_mul _ _ fun G => (inj (H i) G - EL n j (inj (H i))) ^ 2]
  have h1 : EL n j (fun G => (inj (H i) G - EL n j (inj (H i))) ^ 2) ≤
      D i * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n) ^ 2 * ((j : ℝ)⁻¹) ^ 3 := hD i j (by omega) hjn
  have h2 : (|c i| * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n)) ^ 2 ≤ |C| ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← mul_div_assoc, div_le_iff₀ hn0, ← mul_assoc]
    exact (hc i).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hn0.le)
  have hDi := hD0 i
  calc c i ^ 2 * EL n j (fun G => (inj (H i) G - EL n j (inj (H i))) ^ 2)
      ≤ c i ^ 2 * (D i * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n) ^ 2 * ((j : ℝ)⁻¹) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (|c i| * ((n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card / n)) ^ 2 * (D i * ((j : ℝ)⁻¹) ^ 3) := by
        rw [mul_pow, sq_abs]; ring
    _ ≤ |C| ^ 2 * (D i * ((j : ℝ)⁻¹) ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem countVariance : LatinSeq.CountVariance :=
  LatinSeq.Moments.stepCountVariance (LatinSeq.Moments.stepMoments LatinSeq.NormExp.normTailExp)

end

end HamBip.Conc
