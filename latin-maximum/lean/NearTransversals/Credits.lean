module

public import NearTransversals.Twins

@[expose] public section

/-!
# Gains in the exponent from the order

We keep at most two marginal costs on each row. This file only uses
the incidence pattern, independently of the measures on the rows.
-/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

def credit (a s : ℕ) := 2 * min a 2 + min s (2 - min a 2)

theorem credit_short {a s : ℕ} (h : a+s ≤ 2) : credit a s = 2*a+s := by
  unfold credit; omega

theorem credit_le (a s : ℕ) : credit a s ≤ 4 := by unfold credit; omega

theorem credit_none {a : ℕ} (h : a ≤ 3) : (credit a 0:ℝ) = 2*a - 2*flag (a=3) := by
  by_cases h3 : a = 3
  · rw [flag_pos h3, h3]
    norm_num [credit]
  · rw [flag_neg h3, mul_zero, sub_zero, credit_short (by omega), add_zero]
    push_cast
    rfl

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    {A : I → Finset L} {i : I}

def gain (A : I → Finset L) (σ : Ranking I) (i : I) :=
  credit (old A σ i).card (lone A i).card

def bonus (A : I → Finset L) (σ : Ranking I) (i : I) :=
  ((A i).card = 2 ∧ (old A σ i).card = 0) ∨
    ((A i).card = 3 ∧ ((lone A i).card = 3 ∨ Copied A σ i))

def meanGain (A : I → Finset L) (i : I) : ℝ := 𝔼 σ : Ranking I, (gain A σ i:ℝ)

def meanBonus (A : I → Finset L) (i : I) := 𝔼 σ : Ranking I, flag (bonus A σ i)

theorem meanBonus_nonneg (A : I → Finset L) (i : I) : 0 ≤ meanBonus A i :=
  expect_nonneg fun _ _ => flag_nonneg _

theorem gain_short (h : (A i).card ≤ 2) :
    meanGain A i = 2*(𝔼 σ : Ranking I, ((old A σ i).card:ℝ)) + (lone A i).card := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have he (σ : Ranking I) :
      gain A σ i = 2*(old A σ i).card + (lone A i).card :=
    credit_short ((old_lone_le _ _ _).trans h)
  simp only [meanGain, he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, expect_add_distrib,
    ← mul_expect, Fintype.expect_const]

theorem sum_common (A : I → Finset L) (i : I) :
    ((common A i).card:ℝ) + (lone A i).card = (A i).card := by
  exact_mod_cast common_card A i

theorem gain_short_le (h : (A i).card ≤ 2) : ((A i).card:ℝ) ≤ meanGain A i := by
  rw [gain_short h]
  linarith [old_lower A i, sum_common A i]

theorem gain_pair (h : (A i).card = 2) : 2+1/6 ≤ meanGain A i + meanBonus A i := by
  have hc := sum_common A i
  rw [h, Nat.cast_ofNat] at hc
  by_cases hh : Heavy A i
  · rw [gain_short h.le]
    linarith [old_heavy hh, meanBonus_nonneg A i]
  have hp : (A i).Nonempty := card_pos.mp (by omega)
  have he : (1:ℝ)/(touch A i).card ≤ meanBonus A i := by
    rw [← none_mean hp]
    exact expect_le_expect fun _ _ => flag_mono fun hu => .inl ⟨h,hu⟩
  have ht := touch_bound hh
  have hd : (0:ℝ) < (touch A i).card := by exact_mod_cast card_pos.mpr ⟨i,self_touch hp⟩
  have hb : (touch A i).card ≤ 3 := by omega
  have hu := one_div_le_one_div_of_le hd (show ((touch A i).card:ℝ) ≤ 3 by exact_mod_cast hb)
  have h2 := gain_short_le h.le
  rw [h, Nat.cast_ofNat] at h2
  linarith

theorem gain_zero (h : (A i).card = 3) (hs : (lone A i).card = 0) :
    4 * (𝔼 σ : Ranking I, ((old A σ i).card:ℝ)) ≤ 3 * meanGain A i := by
  unfold meanGain
  rw [mul_expect, mul_expect]
  apply expect_le_expect
  intro σ _
  have hl := old_lone_le A σ i
  rw [gain, hs]
  exact_mod_cast (show 4*(old A σ i).card ≤ 3*credit (old A σ i).card 0 by unfold credit; omega)

theorem gain_one (h : (A i).card = 3) (hs : (lone A i).card = 1) :
    2+1/6 ≤ meanGain A i := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have he : (𝔼 σ : Ranking I, ((2:ℝ)+3*(old A σ i).card)) ≤
      𝔼 σ : Ranking I, (2:ℝ)*(gain A σ i) := by
    apply expect_le_expect
    intro σ _
    have hl := old_lone_le A σ i
    rw [gain, hs]
    exact_mod_cast (show 2 + 3*(old A σ i).card ≤ 2*credit (old A σ i).card 1 by
      unfold credit; omega)
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, ← mul_expect] at he
  have hb := old_lower A i
  have hc : (common A i).card = 2 := by have := common_card A i; omega
  rw [hc, Nat.cast_ofNat] at hb
  unfold meanGain
  linarith

theorem gain_two (h : (A i).card = 3) (hs : (lone A i).card = 2) :
    2+1/6 ≤ meanGain A i := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have he : (𝔼 σ : Ranking I, ((2:ℝ)+(old A σ i).card)) ≤ meanGain A i := by
    apply expect_le_expect
    intro σ _
    have hl := old_lone_le A σ i
    rw [gain, hs]
    exact_mod_cast (show 2+(old A σ i).card ≤ credit (old A σ i).card 2 by
      unfold credit; omega)
  rw [expect_add_distrib, Fintype.expect_const] at he
  have hb := old_lower A i
  have hc : (common A i).card = 1 := by have := common_card A i; omega
  rw [hc, Nat.cast_one] at hb
  linarith

theorem gain_three (h : (A i).card = 3) (hs : (lone A i).card = 3) :
    2 ≤ meanGain A i ∧ 1 ≤ meanBonus A i := by
  constructor
  · apply mean_ge_const
    intro σ
    rw [gain, hs]
    exact_mod_cast (show 2 ≤ credit (old A σ i).card 3 by unfold credit; omega)
  · exact mean_ge_const fun _ => (flag_pos (Or.inr ⟨h,Or.inl hs⟩)).ge

end

end NearTransversals.Reveal
