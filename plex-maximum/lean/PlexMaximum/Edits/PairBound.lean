module

public import PlexMaximum.Edits.Weights

@[expose] public section

/-! Conversion from the weighted estimate on the copies to the count of full plexes. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes
open NearTransversals (Entry latinFactor)
open scoped Classical

noncomputable section

variable {n r : ℕ}

theorem restore_scale (hn : 1 ≤ n) (hr : 1 ≤ r) {P C : ℝ}
    (h : P * (r.factorial : ℝ)^(3*n) ≤
      (r:ℝ)^6 * (C * (1/r) * (1/r) * (((r*n:ℕ):ℝ) * latinFactor (r*n) (r*n)) /
        ((r*n:ℕ):ℝ)^2 * (r:ℝ)^(r*n))) :
    P ≤ (C * (r:ℝ)^3 / correction r) / (n:ℝ)^2 * top n r := by
  have hf : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hc := Upper.correction_pos r
  apply le_of_mul_le_mul_right _ (pow_pos hf (3*n))
  refine h.trans_eq ?_
  rw [top,← Upper.scale_full hn hr,Assembly.scale_eq,volume,Nat.cast_mul]
  field_simp

theorem pair_bound (hr : 1 ≤ r) : PairBound r := by
  obtain ⟨C,hC,N,hN,h⟩ := restricted_bound
  have hc := Upper.correction_pos r
  refine ⟨C * (r:ℝ)^3 / correction r,by positivity,N,hN,?_⟩
  intro n hn L hL u v huv
  have hm : N ≤ r*n := hn.trans (Nat.le_mul_of_pos_left _ hr)
  apply restore_scale (by omega) hr
  apply selected_bound
  intro a b
  let x := copied L u a
  let y := copied L v b
  have hxy : x ≠ y := by
    intro he
    exact huv ((copied_cell L u a).symm.trans ((congrArg cell he).trans (copied_cell L v b)))
  have hb := (pinned_le hr hL x y).trans
    (h _ hm _ (flat_valid hr hL) x y hxy)
  rw [flat_entry (copied_above L u a),flat_entry (copied_above L v b),
    one_div,inv_pow,← div_eq_mul_inv] at hb
  rw [one_div]
  exact (div_le_iff₀ (by positivity)).mp hb

end

end PlexMaximum.Edits

