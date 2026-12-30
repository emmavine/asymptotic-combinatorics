module

public import PositivePermanents.Blocks.Progress

@[expose] public section

/-! Isolating a bounded set of trials with a small residual total risk. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {p : I → G → ℝ} {S A : Finset G} {J B R K : Finset I} {Q L k : ℕ} {α τ : ℝ}

def prominent (p : I → G → ℝ) (J : Finset I) (Q : ℕ) (τ : ℝ) : Finset I :=
  J.filter (fun i => Q*τ < risk (p i))

@[simp] theorem mem_prominent {i : I} :
    i ∈ prominent p J Q τ ↔ i ∈ J ∧ Q*τ < risk (p i) := mem_filter

theorem prominent_subset : prominent p J Q τ ⊆ J := filter_subset _ _

namespace Experiment

variable {h : Experiment p J S Q L α τ}

/-- Each unit of fuel removes a block whose choices force strict growth. -/
theorem Track.pressure (t : h.Track R k A) (u : ℕ) (hu : k + u ≤ L)
    (hk : K ⊆ R) (hs : ∀ i ∈ K, risk (p i) ≤ Q*τ)
    (hl : (u:ℝ)*(3*(Q*τ)) ≤ ∑ i ∈ K, risk (p i)) :
    A.card + u ≤ Fintype.card G := by
  induction u generalizing R k A K with
  | zero => simpa only [add_zero] using card_le_univ A
  | succ u ih =>
    rw [Nat.cast_succ] at hl
    have hd := h.cut.delta
    have he : 2*(Q*τ) ≤ ∑ i ∈ K, risk (p i) := by
      nlinarith only [hl,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) hd.le]
    obtain ⟨B,hb,hb',hb''⟩ := take_block hd he hs
    have hc := rich_block h.sample h.order h.cut.positive h.cut.half hb' (hb''.trans h.cut.small)
    have ha := t.growth (hb.trans hk) (by omega)
    rw [flex,if_pos hc] at ha
    have hs' : (K \ B) ⊆ (R \ B) := sdiff_subset_sdiff hk (Subset.refl _)
    have hl' : (u:ℝ)*(3*(Q*τ)) ≤ ∑ i ∈ K \ B, risk (p i) := by
      rw [← sum_sdiff hb] at hl
      linarith only [hl,hb'']
    have hv := ih (t.advance (hb.trans hk)) (by omega) hs'
      (fun i hi => hs i (mem_sdiff.mp hi).1) hl'
    omega

variable (h)

include h in
theorem residual (hQ : Q ≤ L) :
    ∑ i ∈ J \ prominent p J Q τ, risk (p i) < 3*(Q:ℝ)*(Q*τ) := by
  let K := J \ prominent p J Q τ
  have he (i : I) (hi : i ∈ K) : risk (p i) ≤ Q*τ := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun hu => h₂ (mem_prominent.mpr ⟨h₁,hu⟩)
  by_contra! h'
  have ht := h.start.pressure Q (by omega) sdiff_subset he (by linarith only [h'])
  rw [card_singleton] at ht
  exact (by have := h.order; omega)

include h in
theorem medium (hQ : Q ≤ L) (hs : K ⊆ prominent p J Q τ)
    (hh : ∀ i ∈ K, risk (p i) ≤ 1/2) : K.card < Q := by
  by_contra! hb
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hb
  have he (i : I) (hi : i ∈ B) : 2 ≤ flex (choices (p i) τ) := by
    have hl := (mem_prominent.mp (hs (hB hi))).2
    have hu := hh i (hB hi)
    unfold risk at hu
    have ht := choices_rich (h.sample i) h.order h.cut.positive
      (by linarith [h.cut.half] : τ ≤ p i 0) hl.le
    rw [flex,if_pos ht]
    exact ht
  have hc := h.capacity ((hB.trans hs).trans prominent_subset) (by omega)
  have ht := sum_le_sum he
  rw [sum_const,smul_eq_mul,hb] at ht
  have := h.order
  omega

include h in
theorem bounded (hm : 2*(∑ i ∈ J, risk (p i)) + Q ≤ (L:ℝ)) :
    (prominent p J Q τ).card ≤ L := by
  let F := prominent p J Q τ
  let K := F.filter fun i => risk (p i) ≤ 1/2
  have hk : K ⊆ F := filter_subset _ _
  have hn (i : I) (_ : i ∈ J) : 0 ≤ risk (p i) := risk_nonneg (h.sample i)
  have hQ : Q ≤ L := by
    have hz := sum_nonneg hn
    exact_mod_cast (show (Q:ℝ) ≤ L by linarith)
  have hl := h.medium hQ hk (fun i hi => (mem_filter.mp hi).2)
  have he (i : I) (hi : i ∈ F \ K) : (1:ℝ) ≤ 2*risk (p i) := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hi
    have ht : 1/2 < risk (p i) := lt_of_not_ge (fun h => hv (mem_filter.mpr ⟨hu,h⟩))
    linarith
  have ht := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at ht
  have hv := sum_le_sum_of_subset_of_nonneg
    (show (F \ K) ⊆ J from sdiff_subset.trans prominent_subset)
    (fun i hi _ => hn i hi)
  have hl' : (K.card:ℝ) ≤ Q := by exact_mod_cast hl.le
  have hle : (F \ K).card + K.card ≤ L := by
    exact_mod_cast (show ((F \ K).card:ℝ) + K.card ≤ L by linarith)
  rw [card_sdiff_of_subset hk,Nat.sub_add_cancel (card_le_card hk)] at hle
  exact hle

end Experiment

end

end PositivePermanents.Blocks
