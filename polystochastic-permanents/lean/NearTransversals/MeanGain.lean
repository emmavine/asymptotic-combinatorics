module

public import NearTransversals.Credits

@[expose] public section

/-! A uniform surplus for every non-free row, including isolated equal triples. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    {A : I → Finset L} {i : I}

theorem gain_no_singleton (h : (A i).card = 3) (hs : (lone A i).card = 0) :
    2 ≤ meanGain A i := by
  have hh := old_lower A i
  have hc : (common A i).card = 3 := by have := common_card A i; omega
  rw [hc, Nat.cast_ofNat] at hh
  linarith [gain_zero h hs]

theorem gain_ordinary (h : (A i).card = 3) (hs : (lone A i).card = 0) (ht : ¬Twin A i) :
    2+1/6 ≤ meanGain A i := by
  have hc : (common A i).card = 3 := by have := common_card A i; omega
  by_cases hh : Heavy A i
  · have hb := old_heavy hh
    rw [hc, Nat.cast_ofNat] at hb
    linarith [gain_zero h hs]
  have hp : (A i).Nonempty := card_pos.mp (by omega)
  have ht' : 3 ≤ (touch A i).card := by
    by_contra! hsmall
    exact ht ⟨h,hs,by omega⟩
  have he (σ : Ranking I) : (gain A σ i:ℝ) =
      2*(old A σ i).card - 2*flag ((old A σ i).card = (A i).card) := by
    have hl := old_lone_le A σ i
    rw [gain, hs, h, credit_none (by omega)]
  have he' : meanGain A i = 2 * (𝔼 σ : Ranking I, ((old A σ i).card:ℝ)) -
      2 * (𝔼 σ : Ranking I, flag ((old A σ i).card = (A i).card)) := by
    simp only [meanGain, he, expect_sub_distrib, ← mul_expect]
  have hl := (full_mean hp hh).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3)
    (by exact_mod_cast ht'))
  have hb := old_lower A i
  rw [hc, Nat.cast_ofNat] at hb
  linarith

theorem gain_triple (ha : Short A) (h : (A i).card = 3) :
    2 ≤ meanGain A i ∧ 2+1/6 ≤ meanGain A i + meanBonus A i := by
  have hn := meanBonus_nonneg A i
  have hc := common_card A i
  have hs : (lone A i).card = 0 ∨ (lone A i).card = 1 ∨ (lone A i).card = 2 ∨
      (lone A i).card = 3 := by omega
  rcases hs with hs | hs | hs | hs
  · refine ⟨gain_no_singleton h hs,?_⟩
    by_cases ht : Twin A i
    · have he : 1/2 ≤ meanBonus A i := by
        rw [← ht.copied_mean ha]
        exact expect_le_expect fun _ _ => flag_mono fun hu => .inr ⟨h,.inr hu⟩
      linarith [gain_no_singleton h hs]
    · linarith [gain_ordinary h hs ht]
  · constructor <;> linarith [gain_one h hs]
  · constructor <;> linarith [gain_two h hs]
  · obtain ⟨h1,h2⟩ := gain_three h hs
    exact ⟨h1, by linarith⟩

/-- The extra contribution for a constant frame keeps all singleton
powers, even when there are three constrained positions. -/
def fullGain (A : I → Finset L) (σ : Ranking I) (i : I) :=
  2 * min (old A σ i).card 2 + (lone A i).card

theorem gain_le_full (A : I → Finset L) (σ : Ranking I) (i : I) :
    gain A σ i ≤ fullGain A σ i := Nat.add_le_add_left (min_le_left _ _) _

theorem fullGain_ordinary (h : (A i).card = 3) (ht : ¬Twin A i) :
    2+1/6 ≤ 𝔼 σ : Ranking I, (fullGain A σ i:ℝ) := by
  have hc := common_card A i
  have hs : (lone A i).card = 0 ∨ (lone A i).card = 1 ∨ (lone A i).card = 2 ∨
      (lone A i).card = 3 := by omega
  have he : meanGain A i ≤ 𝔼 σ : Ranking I, (fullGain A σ i:ℝ) :=
    expect_le_expect fun _ _ => by exact_mod_cast gain_le_full _ _ _
  rcases hs with hs | hs | hs | hs
  · exact (gain_ordinary h hs ht).trans he
  · exact (gain_one h hs).trans he
  · exact (gain_two h hs).trans he
  · apply mean_ge_const
    intro σ
    have hh : 3 ≤ fullGain A σ i := by unfold fullGain; omega
    linarith [show (3:ℝ) ≤ fullGain A σ i by exact_mod_cast hh]

end

end NearTransversals.Reveal
