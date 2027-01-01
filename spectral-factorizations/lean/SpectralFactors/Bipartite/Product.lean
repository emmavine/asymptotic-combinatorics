module

public import SpectralFactors.Bipartite.Skeleton
public import Decomp.Count.Bregman

@[expose] public section

/-! The degree entropy controls the product over pieces, including zero degrees. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] [Nonempty I] {d : ℕ} {r : I → ℕ}

lemma degree_entropy (hr : (∑ i, r i) = d) :
    d * (log d - log (Fintype.card I)) ≤ ∑ i, r i * log (r i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero,zero_mul]
    exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have he : (∑ i, (r i : ℝ)) = d := by exact_mod_cast hr
  have hp : (0 : ℝ) < ∑ i, (r i : ℝ) := by rw [he]; exact_mod_cast hd
  have hj := Decomp.Count.Bregman.jensen_aux univ (fun i => (r i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (by rw [card_univ]; exact Fintype.card_pos) hp
  rw [card_univ,he] at hj
  linarith

lemma total_entropy (hr : (∑ i, r i) = d) (n : ℝ) (hn : 0 ≤ n) :
    n * d / 2 * (log d - log (Fintype.card I) - 2) ≤
      ∑ i, n * (r i : ℝ) / 2 * (log (r i) - 2) := by
  have he : (∑ i, (r i : ℝ)) = d := by exact_mod_cast hr
  have hi (i : I) :
      n * (r i : ℝ) / 2 * (log (r i) - 2) =
      n / 2 * (r i * log (r i)) - n * r i := by ring
  simp_rw [hi]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,he]
  linarith [mul_le_mul_of_nonneg_left (degree_entropy hr) hn]

theorem product_of_pieces (hb : PieceBound) : ProductEstimate := by
  intro V I _ _ _ G d r F hs hr h
  refine le_trans (exp_le_exp.mpr (total_entropy hr _ (Nat.cast_nonneg _))) ?_
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun i _ => hb (hs.sub (h.1 i).1) (h.1 i).2)

end

end SpectralFactors.Bipartite
