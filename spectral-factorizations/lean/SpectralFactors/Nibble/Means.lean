module

public import SpectralFactors.Nibble.Drift
public import SpectralFactors.Nibble.Tolerance
public import SpectralFactors.Nibble.Events

@[expose] public section

/-! Expected surviving terms and one-step preservation of accuracy. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

open ArcMarginals

lemma score_formula (V : Finset C) (j : C ⊕ L) (ω : B → Bool) :
    A.score V j ω = ∑ s ∈ A.termsLeft V j,
      if ∀ b ∈ A.touch s, ω b = false then (1:ℝ) else 0 := by
  have he : A.termsLeft (A.lose V (marks ω)) j =
      (A.termsLeft V j).filter (fun s => ∀ b ∈ A.touch s, ω b = false) := by
    ext s
    rw [A.kept, mem_filter]
  rw [score, he, card_filter]
  simp

lemma avoid_active (R : Coins B) (s : Finset B) :
    R.space.prob (fun ω => ∀ b ∈ s, ω b = false) =
    exp (-R.rate * (s ∩ R.active).card) := by
  rw [← R.prob_avoid _ inter_subset_right]
  apply le_antisymm
  · exact R.space.prob_mono (fun _ h b hb => h b (mem_inter.mp hb).1)
  exact ProbTools.prob_mono_ae R.space (fun ω hw h b hb => by
    cases he : ω b
    · rfl
    · have ha := R.positive_active ω hw (mem_marks.mpr he)
      exact he.symm.trans (h b (mem_inter.mpr ⟨hb,ha⟩)))

lemma score_mean (R : Coins B) (V : Finset C) (j : C ⊕ L) :
    R.space.expect (A.score V j) =
    ∑ s ∈ A.termsLeft V j, exp (-R.rate * (A.touch s ∩ R.active).card) := by
  unfold FinProd.expect
  simp_rw [A.score_formula, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← avoid_active R, FinProd.prob_eq]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp_all

lemma mean_bound (q : Scale d D a) (hz : a ≤ z)
    (R : Coins B) (hr : R.rate = rate D a z) {V : Finset C} (ha : R.active = A.live V)
    (h : A.Accurate a z V) (j : C ⊕ L) :
    |R.space.expect (A.score V j) - (A.termsLeft V j).card * exp (-step a) ^ power j| ≤
      (A.termsLeft V j).card * (4 * step a * err a z + rate D a z) := by
  rw [A.score_mean, hr, ha]
  have hc (t : ℝ) : (A.termsLeft V j).card * t = ∑ _s ∈ A.termsLeft V j, t := by simp
  rw [hc, hc, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun _ hs => A.survival_error q hz h hs)

lemma advance (q : Scale d D a) (hz : a ≤ z) (hz' : z ≤ 1) (R : Coins B)
    (hr : R.rate = rate D a z) {V : Finset C} (ha : R.active = A.live V)
    (h : A.Accurate a z V) {ω : B → Bool} (hω : ∀ e, ¬ A.bad R V a e ω) :
    A.Accurate a (shrink a z) (A.lose V (marks ω)) := by
  intro j
  have hs := (A.term_sizes q j).2
  have hf : (A.termsLeft V j).card ≤ d := (card_filter_le _ _).trans hs
  have hk : power j ≤ 2 := by rcases power_cases j with hp | hp <;> omega
  have hb : |A.score V j ω - R.space.expect (A.score V j)| < tol d a :=
    lt_of_not_ge (hω (.inr j))
  exact q.tolerance hz hz' hk (by exact_mod_cast hs) (by exact_mod_cast hf)
    (h j) (A.mean_bound q hz R hr ha h j) hb.le

end Frame

end

end SpectralFactors.Nibble
