module

public import SpectralFactors.Bipartite.First

@[expose] public section

/-! Factoring one regular bipartite graph by successive perfect matchings. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {G : Edges V} {d : ℕ}

lemma zero_positive (hs : Simple G) (hr : Regular G 0) : 1 ≤ col G 0 := by
  apply card_pos.mpr
  refine ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun i => Fin.elim0 i,?_⟩⟩
  intro e he
  obtain ⟨x,y,hxy,rfl⟩ := hs.pair he
  have hh : 0 < deg G x :=
    card_pos.mpr ⟨link x y,mem_star.mpr ⟨he,by simp⟩⟩
  rw [hr x] at hh
  omega

theorem factorial_count (hs : Simple G) (hg : Piece G d) :
    exp ((Fintype.card V : ℝ) / 2 * (log d.factorial - d)) ≤ (col G d : ℝ) := by
  induction d generalizing G with
  | zero =>
    simp only [Nat.factorial_zero,Nat.cast_one,Real.log_one,Nat.cast_zero,sub_zero,
      mul_zero, exp_zero]
    exact_mod_cast zero_positive hs hg.1
  | succ d ih =>
    let n := (Fintype.card V : ℝ) / 2
    have hh (M : Edges V) (hm : M ∈ perfect G) :
        exp (n * (log d.factorial - d)) ≤ (col (G \ M) d : ℝ) :=
      ih (G := G \ M) (hs.sub sdiff_subset) (sdiff_piece hg hm)
    have ht := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul] at ht
    have hm := mul_le_mul_of_nonneg_right (many_perfect hs hg (Nat.succ_pos d))
      (exp_pos (n * (log d.factorial - d))).le
    refine le_trans ?_ ((hm.trans ht).trans (by exact_mod_cast sum_children G d))
    rw [← exp_add,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    unfold n
    push_cast
    exact exp_le_exp.mpr (le_of_eq (by ring))

theorem piece_count (hs : Simple G) (hg : Piece G d) :
    exp ((Fintype.card V : ℝ) * d / 2 * (log d - 2)) ≤ (col G d : ℝ) := by
  have hl := Real.le_sum_log_nat d
  rw [Real.sum_log_eq_log_factorial] at hl
  refine le_trans (exp_le_exp.mpr ?_) (factorial_count hs hg)
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

theorem pieceBound : PieceBound := by
  intro V _ G r hs hg
  exact piece_count hs hg

end

end SpectralFactors.Bipartite
