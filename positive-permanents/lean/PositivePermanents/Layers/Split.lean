module

public import PositivePermanents.Layers.Two

@[expose] public section

/-! A positive diagonal lies in one layer when the total label is zero. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Real

namespace Layers

variable {d n : ℕ} [NeZero n] {a : Labels d n (ZMod n)} {p : ℝ}

variable {S : Finset (Cell d n)}

theorem mono (hb : balance a = 0) (hS : S ∈ diagonals d n n)
    (he : ∀ x ∈ S, defect a x = 0 ∨ defect a x = 1) :
    (∀ x ∈ S, defect a x = 0) ∨ (∀ x ∈ S, defect a x = 1) := by
  let T := S.filter fun x => defect a x = 1
  have hh : (T.card : ZMod n) = 0 := by
    calc
      _ = ∑ _x ∈ T, (1 : ZMod n) := by simp
      _ = ∑ x ∈ S, defect a x := by
        unfold T
        rw [sum_filter]
        refine sum_congr rfl fun x hx => ?_
        split
        · exact Eq.symm (by assumption)
        · exact ((he x hx).resolve_right (by assumption)).symm
      _ = 0 := (sum_defects a hS).trans hb
  by_cases hz : T.card = 0
  · left
    intro x hx
    apply (he x hx).resolve_right
    intro hx'
    have ht : x ∈ T := mem_filter.mpr ⟨hx,hx'⟩
    exact (card_pos.mpr ⟨_,ht⟩).ne' hz
  · right
    have hu : n ≤ T.card := Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    have hT : T = S := eq_of_subset_of_card_le (filter_subset _ _)
      ((diag_card hS).le.trans hu)
    exact fun x hx => (mem_filter.mp (show x ∈ T by rw [hT]; exact hx)).2

theorem product (hb : balance a = 0) (hn : 1 < n) (hS : S ∈ diagonals d n n) (p : ℝ) :
    (∏ x ∈ S, blend a p x) =
      (1-p)^n * (∏ x ∈ S, sheet a 0 x) + p^n * (∏ x ∈ S, sheet a 1 x) := by
  have hc := diag_card hS
  have h01 : (1 : ZMod n) ≠ 0 := by
    rw [← Nat.cast_one (R:=ZMod n),Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_one]
    omega
  by_cases he : ∀ x ∈ S, defect a x = 0 ∨ defect a x = 1
  · rw [show (1-p)^n = ∏ _x ∈ S, (1-p) by rw [prod_const,hc],
      show p^n = ∏ _x ∈ S, p by rw [prod_const,hc],← prod_mul_distrib,← prod_mul_distrib]
    rcases mono hb hS he with h | h
    · have hzero : (∏ x ∈ S, p*sheet a 1 x) = 0 := by
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
        exact prod_eq_zero hx (by simp [sheet,h x hx,h01.symm])
      rw [hzero,add_zero]
      exact prod_congr rfl fun x hx => by simp [blend,sheet,h x hx,h01.symm]
    · have hzero : (∏ x ∈ S, (1-p)*sheet a 0 x) = 0 := by
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
        exact prod_eq_zero hx (by simp [sheet,h x hx,h01])
      rw [hzero,zero_add]
      exact prod_congr rfl fun x hx => by simp [blend,sheet,h x hx,h01]
  push Not at he
  obtain ⟨x,hx,hx₀,hx₁⟩ := he
  rw [prod_eq_zero (f:=blend a p) hx (by simp [blend,sheet,hx₀,hx₁]),
    prod_eq_zero (f:=sheet a 0) hx (by simp [sheet,hx₀]),
    prod_eq_zero (f:=sheet a 1) hx (by simp [sheet,hx₁])]
  ring

theorem split_value (hb : balance a = 0) (hn : 1 < n) (p : ℝ) :
    normalized (blend a p) n =
      (1-p)^n * normalized (sheet a 0) n + p^n * normalized (sheet a 1) n := by
  have he : permanent (blend a p) n =
      (1-p)^n * permanent (sheet a 0) n + p^n * permanent (sheet a 1) n := by
    rw [permanent,permanent,permanent,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ h => product hb hn h p
  unfold normalized
  rw [he]
  ring

end Layers

end

end PositivePermanents
