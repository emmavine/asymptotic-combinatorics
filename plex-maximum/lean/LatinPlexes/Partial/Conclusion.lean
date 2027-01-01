module

public import LatinPlexes.Partial.Error

@[expose] public section

/-! The uniform test for every fixed positive deficit. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Partial

open Topology Filter

theorem limit (C : ℝ) (h : ℕ) :
    Tendsto (fun n : ℕ => C / Real.sqrt n + (h:ℝ) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := tendsto_const_nhds (x:=C) |>.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have h₂ := tendsto_const_nhds (x:=(h:ℝ)) |>.div_atTop hn
  simpa only [add_zero,Function.comp_def] using h₁.add h₂

theorem partial_input : PartialInput := by
  intro r hr h hh δ hd
  obtain ⟨C,hC,N,hN,H⟩ := NearTransversals.weighted_all_sizes
  obtain ⟨M,hm⟩ := eventually_atTop.mp ((limit C h).eventually (ge_mem_nhds hd))
  refine ⟨max h (max N M),fun n hn L T hT _ => ?_⟩
  have hge := hn.trans (Nat.le_mul_of_pos_left n hr)
  have hk := (le_max_left h (max N M)).trans hge
  have hm' := (le_max_right h (max N M)).trans hge
  have hN' := (le_max_left N M).trans hm'
  have hg := hm _ ((le_max_right N M).trans hm')
  have hk' : r*n-h < r*n := Nat.sub_lt (hN.trans hN') hh
  have hε := error hT hk' hC (H _ hN' T hT _ hk' trivial)
  have hc : ((r*n:ℕ) : ℝ) - ((r*n-h:ℕ) : ℝ) = h := by rw [Nat.cast_sub hk]; ring
  rw [hc] at hε
  rw [one_mul]
  exact hε.trans hg

end Partial

end

end LatinPlexes
