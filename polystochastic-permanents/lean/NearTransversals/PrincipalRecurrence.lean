module

public import NearTransversals.PrincipalSums

@[expose] public section

/-! Exact two-step recurrence for the signed and absolute principal contributions. -/

namespace NearTransversals.Reveal

open Finset Words
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L] {j : ℕ} {F : ℂ → ℂ} {e : ℂ}

theorem Probe.pair_sum (h : Probe F e) (μ : Finset L → ℝ) (i : Fin (j+1)) :
    ∑ S, ∑ A : RowList L (j+1), ((μ S * draw μ A:ℝ):ℂ) *
      (if S.card = 3 ∧ A i = S then F (principalValue (headRow S A)) else 0) =
      e * componentSum F μ (pairWeight μ) j := by
  rw [component_expand,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_addRow i, sum_eq_single S]
  · rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [addRow_same,draw_addRow]
    by_cases hs : S.card = 3
    · by_cases hd : Avoid S A <;>
        simp [hs,hd,pair_value hs,h.zero,h.neg,pairWeight]
      ring
    · simp [hs,pairWeight]
  · intro T _ ht
    simp [ht]
  · simp

theorem Probe.recurrence (h : Probe F e) (μ : Finset L → ℝ) (j : ℕ) :
    probeSum F μ (j+2) =
      componentSum F μ (diagWeight μ) (j+1) +
        ((j:ℂ)+1) * (e * componentSum F μ (pairWeight μ) j) := by
  rw [probeSum,sum_addRow 0]
  have he (S : Finset L) (A : RowList L (j+1)) :
      F (principalValue (addRow 0 S A)) = _ := h.head S A
  simp only [draw_addRow,he,mul_add,mul_sum,sum_add_distrib]
  rw [diagonal_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  simp only [h.pair_sum μ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]

theorem empty_principal (A : RowList L 0) : principalValue A = 1 := by
  have hp : PureRows A := fun i => Fin.elim0 i
  have hh (x : L) : counts A x = 0 := by
    simp [counts,Reveal.multiplicity,owners]
  simp [principalValue,hp,mainTerm_full,hh]

theorem Probe.zero_order (h : Probe F e) (μ : Finset L → ℝ) : probeSum F μ 0 = 1 := by
  simp [probeSum,draw,empty_principal,h.one]

theorem Probe.first_order (h : Probe F e) (μ : Finset L → ℝ) :
    probeSum F μ 1 = ((∑ S, diagWeight μ S:ℝ):ℂ) := by
  rw [probeSum,sum_addRow (j := 0) 0,Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  have he (A : RowList L 0) : F (principalValue (addRow 0 S A)) = _ := h.head S A
  have hd (A : RowList L 0) : Avoid S A := fun t => Fin.elim0 t
  by_cases hs : S.card = 1 <;> simp [draw_addRow,he,hd,hs,empty_principal,h.one,diagWeight,draw]
  ring

end

end NearTransversals.Reveal
