module

public import NearTransversals.Compression

@[expose] public section

/-! Principal rows and the extra mean gain of every other row. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

def Principal (A : I → Finset L) (i : I) :=
  Twin A i ∨ ((A i).card = 1 ∧ (lone A i).card = 1)

def PureRows (A : I → Finset L) := ∀ i, Principal A i

def badRows (A : I → Finset L) := univ.filter (fun i => ¬ Principal A i)

def rewarded (A : I → Finset L) (σ : Ranking I) (i : I) :=
  (A i).card = 1 ∨ ((A i).card = 3 ∧ Copied A σ i)

def rewards (A : I → Finset L) (σ : Ranking I) :=
  univ.filter (rewarded A σ)

def debit (A : I → Finset L) (σ : Ranking I) (i : I) :=
  if (A i).card = 1 then 1 + (old A σ i).card else min (old A σ i).card 2

def points (A : I → Finset L) (σ : Ranking I) (i : I) :=
  2*debit A σ i + (isolated 3 A i).card

variable {A : I → Finset L} {i : I}

theorem pure_iff : PureRows A ↔ (badRows A).card = 0 := by
  simp [PureRows,badRows,card_eq_zero,filter_eq_empty_iff]

theorem repeated_three (S : Finset L) : Repeated 3 S ↔ S.card = 1 :=
  and_iff_right (by decide)

theorem shape_three (h : Shape 3 (A i)) : (A i).card = 3 ∨ (A i).card = 1 :=
  h.2.2.imp_right (repeated_three _).mp

theorem points_normal (h : (A i).card = 3) (σ : Ranking I) :
    points A σ i = fullGain A σ i := by
  simp [points,debit,isolated,repeated_three,h,fullGain]

theorem points_diagonal (h : (A i).card = 1) (σ : Ranking I) :
    points A σ i = 2 + 2*(old A σ i).card := by
  simp [points,debit,isolated,repeated_three,h,mul_add]

theorem points_mean (ha : Short A) (hs : Shape 3 (A i)) :
    2 + flag (¬ Principal A i)/6 ≤ 𝔼 σ : Ranking I, (points A σ i:ℝ) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  rcases shape_three hs with h3 | h1
  · simp only [points_normal h3]
    by_cases ht : Twin A i
    · have hp : Principal A i := Or.inl ht
      rw [flag_neg (not_not.mpr hp),zero_div,add_zero]
      exact (gain_triple ha h3).1.trans (expect_le_expect fun σ _ => by
        exact_mod_cast gain_le_full A σ i)
    · have hn : ¬ Principal A i := by simp [Principal,h3,ht]
      rw [flag_pos hn]
      exact fullGain_ordinary h3 ht
  simp only [points_diagonal h1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    expect_add_distrib,← mul_expect,Fintype.expect_const]
  have hc := sum_common A i
  rw [h1,Nat.cast_one] at hc
  by_cases hp : Principal A i
  · rw [flag_neg (not_not.mpr hp)]
    linarith [old_lower A i,Nat.cast_nonneg (α := ℝ) (common A i).card]
  · have hh : (lone A i).card ≠ 1 := fun e => hp (Or.inr ⟨h1,e⟩)
    have hz : (lone A i).card = 0 := by have := common_card A i; omega
    rw [hz,Nat.cast_zero] at hc
    linarith [old_lower A i,flag_le (¬ Principal A i)]

theorem debit_two (A : I → Finset L) (i : I) (σ : Ranking I) : debit A σ i ≤ 2 := by
  have hc := old_lone_le A σ i
  unfold debit
  split <;> omega

theorem points_sum [Fintype L] (ha : Ordinary (fun _ => 3) A) :
    2*Fintype.card I + ((badRows A).card:ℝ)/6 ≤
      𝔼 σ : Ranking I, (∑ i, (points A σ i:ℝ)) := by
  have hh := sum_le_sum (s := univ) (fun i _ => points_mean ha.short (ha i))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← expect_sum_comm] at hh
  have he : ∑ i, flag (¬Principal A i)/6 = ((badRows A).card:ℝ)/6 := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [badRows,natCast_card_filter]
    congr 1
    exact sum_congr rfl fun i _ => by by_cases h : Principal A i <;> simp [flag,h]
  rw [he,mul_comm _ (2:ℝ)] at hh
  exact hh

end

end NearTransversals.Reveal
