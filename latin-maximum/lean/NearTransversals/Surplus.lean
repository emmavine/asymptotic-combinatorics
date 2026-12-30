module

public import NearTransversals.ConstantCost

@[expose] public section

/-! Rounding the singleton exponent and recording one error power on principal words. -/

namespace NearTransversals.Reveal

open Finset Words Moments
open scoped BigOperators Classical

noncomputable section

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

def ThreeRows (A : I → Finset L) := Ordinary (fun _ => 3) A

def counts (A : I → Finset L) := multiplicity (fun _ => 3) A

def rounded (A : I → Finset L) :=
  upHalf (singles (counts A)).card + if PureRows A then 1 else 0

def surplus (A : I → Finset L) (σ : Ranking I) : ℝ :=
  24*((rounded A:ℝ) + payCount A σ) - 24*Fintype.card I - (badRows A).card

variable {A : I → Finset L}

theorem ThreeRows.length (ha : ThreeRows A) :
    Words.length (counts A) = 3*Fintype.card I := by
  rw [counts,Ordinary.length ha,sum_const,card_univ,smul_eq_mul,mul_comm]

theorem rounded_le (ha : ThreeRows A) : rounded A ≤ 3*Fintype.card I + 1 := by
  have hh := (singles_le (counts A)).trans ha.length.le
  unfold rounded upHalf
  split <;> omega

theorem surplus_le (ha : ThreeRows A) (hn : 0 < Fintype.card I) (σ : Ranking I) :
    surplus A σ ≤ 144*Fintype.card I := by
  have hp : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have h1 : (rounded A:ℝ) ≤ 3*Fintype.card I + 1 := by exact_mod_cast rounded_le ha
  have h2 : (payCount A σ:ℝ) ≤ 2*Fintype.card I := by exact_mod_cast payCount_le A σ
  unfold surplus
  linarith [Nat.cast_nonneg (α := ℝ) (badRows A).card]

theorem surplus_pos {σ : Ranking I} (hs : 0 < surplus A σ) :
    24*Fintype.card I + (badRows A).card < 24*(rounded A+payCount A σ) := by
  unfold surplus at hs
  have hh : (24:ℝ)*Fintype.card I + (badRows A).card <
      24*((rounded A:ℝ)+payCount A σ) := by linarith
  exact_mod_cast hh

theorem points_identity (A : I → Finset L) (σ : Ranking I) :
    ∑ i, (points A σ i:ℝ) = 2*payCount A σ + ((singles (counts A)).card:ℝ) := by
  rw [counts,single_card]
  simp only [points,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    sum_add_distrib,← mul_sum,payCount]

theorem surplus_mean (ha : ThreeRows A) : 1 ≤ 𝔼 σ : Ranking I, surplus A σ := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have hh := points_sum ha
  simp only [points_identity,expect_add_distrib,← mul_expect,Fintype.expect_const] at hh
  simp only [surplus,expect_sub_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const]
  have hc : (singles (counts A)).card ≤ 2*upHalf (singles (counts A)).card := by
    unfold upHalf
    omega
  have hc' : ((singles (counts A)).card:ℝ) ≤ 2*upHalf (singles (counts A)).card := by
    exact_mod_cast hc
  by_cases hp : PureRows A
  · rw [rounded,if_pos hp,Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (badRows A).card]
  · have hb : (1:ℝ) ≤ (badRows A).card := by
      exact_mod_cast Nat.pos_of_ne_zero (mt pure_iff.mpr hp)
    rw [rounded,if_neg hp,add_zero]
    linarith

end

end NearTransversals.Reveal
