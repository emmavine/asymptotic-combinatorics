module

public import NearTransversals.WordSolution
public import NearTransversals.TableWeights
public import NearTransversals.ConstantProfile

@[expose] public section

/-! Uniform evaluation at the constant direction for every size below the order. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

open Reveal

variable {n k : ℕ} {w : Array3 n} {s : Savings} {p : Parameters}

theorem constant_word_mean (w : Array3 n) (j : ℕ) :
    constantMean w j = wordMean n (probability w) (tagged univ) j := by
  rw [constantMean,rowMean,wordMean]
  refine sum_congr rfl fun v _ => ?_
  rw [rowWord_eq]
  simp only [fullRows,Kind.places,Kind.weight,Complex.ofReal_prod,card_univ,
    Fintype.card_fin,counts,Function.comp_def]

theorem table_leading (w : Array3 n) (k : ℕ) :
    Real.exp (linearRate n k 0 - quadraticRate n k (kappa w)/2) = leading w k := by
  rw [leading,linearRate,quadraticRate]
  congr 1
  ring

theorem floor_cut_bounds (p : Parameters) (n : ℕ) :
    (⌊p.α*n⌋₊:ℝ) ≤ 3*p.α*n ∧ p.α*n ≤ 3*((⌊p.α*n⌋₊:ℝ)+1) := by
  have hh := mul_nonneg p.alpha_pos.le (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · linarith [Nat.floor_le hh]
  · linarith [Nat.lt_floor_add_one (p.α*n)]

theorem constant_bound (hs : s.Fits p.α p.ε) (hw : Polystochastic w) (hk : k < n) :
    ‖part w k p.α (center n) - (leading w k : ℂ)‖ ≤ constantCost s p.α / n := by
  have hp := hw.table_source (Nat.zero_lt_of_lt hk)
  obtain ⟨hl,hu⟩ := floor_cut_bounds p n
  rw [constant_eq hw hk p,← table_leading]
  simp only [constantSum,constantItem,constant_word_mean]
  exact hp.estimate hs p.alpha_pos p.epsilon_pos.le hk.le hl hu

theorem constant_sector (hs : s.Fits p.α p.ε) (hc : constantCost s p.α ≤ p.C) :
    ConstantSector AllSizes p := by
  intro n _ w hw k hk _
  exact (constant_bound hs hw hk).trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))

end

end NearTransversals
