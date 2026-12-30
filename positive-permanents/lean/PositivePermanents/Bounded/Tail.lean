module

public import PositivePermanents.Bounded.Frozen
public import ArrayPermanents.Extrema.Tail

@[expose] public section

/-! A fixed next cutoff chosen after the probability bound. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema

namespace Bounded

variable {d n Q : ℕ} {w : Weights d n} {A S : Finset (Point d n)} {F K M t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

theorem real_tail {L U : ℝ} (hA : Family w F A) (hl : L ≤ U)
    (hq : (keep w A U).card ≤ Q) :
    realSum w A L - Q*Real.exp (-L) ≤ realSum w A U := by
  let T := keep w A U \ keep w A L
  have hc : (T.card : ℝ) ≤ Q := by exact_mod_cast (card_le_card sdiff_subset).trans hq
  have he (u) (hu : u ∈ T) : ‖weight w u‖ ≤ Real.exp (-L) := by
    obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
    have hu' := (mem_filter.mp hu₁).1
    exact small_weight (hA.frame _ hu')
      (le_of_not_gt fun h => hu₂ (mem_filter.mpr ⟨hu',h.le⟩))
  have hs : ‖∑ u ∈ T, weight w u‖ ≤ Q*Real.exp (-L) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hs)).1
  unfold T at hh
  rw [sum_sdiff_eq_sub (keep_mono _ _ hl),Complex.sub_re] at hh
  unfold realSum
  linarith

theorem next_level (Q : ℕ) {c : ℝ} (hc : 0 < c) (E : ℝ) :
    ∃ L : ℝ, E ≤ L ∧ Q * Real.exp (-L) ≤ c/2 := by
  let L := max E ((Q:ℝ)/(c/2))
  refine ⟨L,le_max_left _ _,?_⟩
  have he : (Q:ℝ)/(c/2) ≤ Real.exp L :=
    le_trans (le_max_right _ _) (by
      change L ≤ Real.exp L
      linarith [Real.add_one_le_exp L])
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp he

theorem step (hd : 3 ≤ d) (hp : Blocks.LawPositive d)
    (Q : ℕ) (hF : 1 ≤ F) (hK : 0 < K) :
    ∃ L : ℝ, K ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      ∀ w : Weights d n, Polystochastic w → Safe d n Q →
      ∀ A, Family w F A → ∀ U : ℝ, L ≤ U → (keep w A U).card ≤ Q →
        c ≤ realSum w A U ∨ (keep w A K).card < (keep w A L).card := by
  obtain ⟨c,hc,N,hN,h⟩ := frozen hd hp Q hF hK
  obtain ⟨L,hL,hL'⟩ := next_level Q hc (extent d F K)
  have he := (sizes d hF hK).1
  have hk := he.trans hL
  refine ⟨L,hk,c/2,by positivity,N,hN,?_⟩
  intro n hn w hw hs A hA U hu hq
  by_cases hh : keep w A K = keep w A L
  · left
    have hr : keep w A (extent d F K) = keep w A K :=
      Subset.antisymm ((keep_mono _ _ hL).trans hh.symm.subset) (keep_mono _ _ he)
    have ht := h n hn w hw hs A hA ((card_le_card
      (keep_mono w A (hk.trans hu))).trans hq) hr
    have hsame : realSum w A K = realSum w A L := by rw [realSum,realSum,hh]
    linarith only [ht,hsame,hL',real_tail hA hu hq]
  · right
    exact card_lt_card ⟨keep_mono _ _ hk,fun hl =>
      hh (Subset.antisymm (keep_mono _ _ hk) hl)⟩

end Bounded

end

end PositivePermanents
