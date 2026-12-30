module

public import NearTransversals.LatinEstimates
public import NearTransversals.RefinedAssembly

@[expose] public section

/-! Sharper additive bound in the weighted and Latin statements when at least four letters are free. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {s : Savings} {p : Parameters} {n k : ℕ} {w : Array3 n}

theorem normalized_refined (hc : AdmissibleParameters s p) (hn : 1 ≤ n) (hw : Polystochastic w) (hk : k < n)
    (hl : ∀ A : Finset (Point n), Cover w p.ε A →
      ‖pairing (partialForm w k) (residual p.α A)‖ ≤ p.C / n) :
    |normalized w k - leading w k| ≤ 4*p.C*refinedRate n (3*(n-k)) := by
  obtain ⟨A,hA⟩ := Geometry.tripartite_cover
    (Geometry.full_approximation hw hn p.epsilon_pos.le p.tiny)
    hw hn p.epsilon_pos.le (p.tiny.trans (by norm_num))
  have he' : (normalized w k:ℂ) = pairing (partialForm w k) (residual p.α A) +
      part w k p.α (center n) + ∑ u ∈ A, part w k p.α u := by
    let q : Parameters := { p with start := 1, first := le_rfl }
    exact extraction AllSizes q n hn w hw k hk trivial A hA
  refine sum_refined hn p.pos A hA.size _ _ _ _ (part w k p.α) he' (hl A hA)
    ((constant_bound hc.fits hw hk).trans
      (div_le_div_of_nonneg_right hc.main (Nat.cast_nonneg _))) ?_
  intro u hu
  obtain ⟨hz,lam,he,hf⟩ := hA.good u hu
  exact refined_piece ((stationary_mixed hf hw hz hk hc.fits he).trans
    (div_le_div_of_nonneg_right hc.mixed (by positivity))) (fun hh =>
      (stationary_mixed_refined hf hw hz hk hh hc.fits he).trans
        (div_le_div_of_nonneg_right hc.mixed (sq_nonneg _)))

theorem weighted_refined :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Array3 n,
      Polystochastic w → ∀ k < n,
      |permanent w k - weightedMain w k| ≤ C * refinedRate n (3*(n-k)) * latinFactor n k := by
  obtain ⟨s,p,hp⟩ := compatible_parameters
  obtain ⟨N,hN⟩ := localization p
  let q := p.later N
  refine ⟨4*p.C,mul_pos (by norm_num) p.pos,q.start,q.first,?_⟩
  intro n hn w hw k hk
  have hh := normalized_refined hp (q.first.trans hn) hw hk (hN n hn w hw k hk trivial)
  have hf := latinFactor_pos hk
  have he : permanent w k = normalized w k * latinFactor n k := by
    rw [normalized,div_mul_cancel₀ _ hf.ne']
  rw [he,weightedMain_eq,mul_comm (latinFactor n k),← sub_mul,abs_mul,abs_of_pos hf]
  exact mul_le_mul_of_nonneg_right hh hf.le

theorem latin_refined :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n,
      IsLatin L → ∀ k < n,
      |(count L k:ℝ) - latinMain n k| ≤ C * refinedRate n (3*(n-k)) * latinFactor n k := by
  obtain ⟨C,hC,N,hN,H⟩ := weighted_refined
  refine ⟨C,hC,N,hN,fun n hn L hL k hk => ?_⟩
  simpa only [graph_main (Nat.zero_lt_of_lt hk),graph_permanent] using
    H n hn _ (graph_polystochastic hL) k hk

end

end NearTransversals
