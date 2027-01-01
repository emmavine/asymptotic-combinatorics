module

public import BlockLaws.Residues.Statement
public import BlockLaws.Model.Scale

@[expose] public section

/-!
# A quantitative estimate sufficient for both asymptotic statements

One common constant is used for the uniform error, the distance of the
profile from one and the lower bound near the mean.
-/

namespace BlockLaws.Residues

open Filter Real
open scoped Topology

noncomputable section

/-- The selected residue is allowed to be any integer representative. -/
def Quantitative : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    ∀ (Q : Square n) (s t u : Sizes 1), Latin Q →
      Interior n η s → Interior n η t → Interior n η u →
      ∀ l : ℕ, 2 ≤ l →
        (∀ a : ℤ, |(l:ℝ) * residue Q s t u l a - profile n s t u l a| ≤
          K * (1 + ((l:ℝ) / n)^2) / scale n ^ 21) ∧
        (∀ a : ℤ, |profile n s t u l a - 1| ≤ K * ((l:ℝ) / n)^2) ∧
        1 + exp (-(2 * π^2 / ((l:ℝ) / n)^2)) - K / scale n ^ 21 ≤
          (l:ℝ) * residue Q s t u l ⌊centre n s t u⌋

theorem small_rate {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, K / scale n ^ 21 ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((K/ε)^160)
  refine ⟨max 1 N,le_max_left _ _, ?_⟩
  intro n hn
  have hn' : 0 < n := (le_max_left 1 N).trans hn
  have hx := scale_pos hn'
  have he := scale_cut (div_pos hK hε).le (hN.le.trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have ht : scale n ≤ scale n^21 := by
    simpa only [pow_one] using pow_le_pow_right₀ (scale_ge hn') (by decide : 1 ≤ 21)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hε).mp (he.trans ht)

theorem transition_of_estimate (h : Quantitative) : Transition := by
  intro η B ε hη hB hε
  obtain ⟨K,hK,N,hN,he⟩ := h η hη
  obtain ⟨N',_,he'⟩ := small_rate (K := K*(1+B^2)) (by positivity) hε
  refine ⟨max N N',le_max_of_le_left hN,?_⟩
  intro n hn Q s t u hQ hs ht hu l hl hb a
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    (hN.trans ((le_max_left N N').trans hn))
  have hx := scale_pos hn'
  have hr : (l:ℝ)/n ≤ B := (div_le_iff₀ (by positivity)).mpr hb
  refine ((he n ((le_max_left N N').trans hn) Q s t u hQ hs ht hu l hl).1 a).trans ?_
  exact le_trans (by gcongr) (he' n ((le_max_right N N').trans hn))

theorem critical_of_estimate (h : Quantitative) : CriticalModulus := by
  intro η hη n l hn Q s t u hd
  obtain ⟨K,hK,N,hN,he⟩ := h η hη
  have large : ∀ᶠ m in atTop, N ≤ n m := hn.eventually (eventually_ge_atTop _)
  have bound : ∀ᶠ m in atTop,
      (∀ a : ℤ, |profile (n m) (s m) (t m) (u m) (l m) a - 1| ≤ K * ((l m:ℝ) / n m)^2) ∧
      1 + exp (-(2 * π^2 / ((l m:ℝ) / n m)^2)) - K / scale (n m) ^ 21 ≤
        (l m:ℝ) * residue (Q m) (s m) (t m) (u m) (l m)
          ⌊centre (n m) (s m) (t m) (u m)⌋ := by
    filter_upwards [large,hd] with m hn' hm
    obtain ⟨hQ,hs,ht,hu,hl⟩ := hm
    exact (he _ hn' _ _ _ _ hQ hs ht hu _ hl).2
  constructor
  · intro hu
    rw [Metric.tendsto_nhds]
    intro ε hε
    let β := exp (-(2 * π^2 / ε^2))
    have hb : 0 < β := exp_pos _
    obtain ⟨N',_,hr⟩ := small_rate hK (show 0 < β/4 by positivity)
    filter_upwards [bound,hn.eventually (eventually_ge_atTop N'),hu (β/4) (by positivity)]
      with m hbound hm herror
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (l m:ℝ) / n m)]
    by_contra! hlarge
    have hc : β ≤ exp (-(2 * π^2 / ((l m:ℝ) / n m)^2)) := by
      unfold β
      rw [exp_le_exp,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hε.le hlarge _)
    have h₁ := (abs_le.mp (herror ⌊centre (n m) (s m) (t m) (u m)⌋)).2
    linarith [hr _ hm,hbound.2]
  · intro hl ε hε
    obtain ⟨N',hN',ht⟩ := transition_of_estimate h η 1 (ε/2) hη zero_lt_one (by positivity)
    have hsmall : Tendsto (fun m => K * ((l m:ℝ) / n m)^2) atTop (𝓝 0) := by
      simpa using (hl.pow 2).const_mul K
    filter_upwards [bound,hd,hn.eventually (eventually_ge_atTop N'),
      hl.eventually (gt_mem_nhds zero_lt_one),
      hsmall.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))]
      with m hbound hm hm' hl' hε'
    intro a
    obtain ⟨hQ,hs,ht',hu,hl₀⟩ := hm
    have hn' : 0 < n m := lt_of_lt_of_le (by decide : 0 < 2) (hN'.trans hm')
    have hr : (l m:ℝ) ≤ 1 * n m := (div_le_iff₀ (by positivity)).mp (le_of_lt hl')
    exact (abs_sub_le _ (profile (n m) (s m) (t m) (u m) (l m) a) _).trans
      ((add_le_add (ht _ hm' _ _ _ _ hQ hs ht' hu _ hl₀ hr a)
        ((hbound.1 a).trans (le_of_lt hε'))).trans (by linarith))

end
end BlockLaws.Residues
