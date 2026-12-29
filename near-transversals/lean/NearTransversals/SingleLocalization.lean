module

public import NearTransversals.SingleMarker
public import NearTransversals.Localization

@[expose] public section

/-! A uniform threshold for the one-block residual, independent of the triple system and size. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter NearTransversals.Geometry

theorem single_cost {n : ℕ} (hm : 0 < n/3) (he : extra n ≤ 1) :
    ((n/3:ℕ)+1:ℝ) * capCost n * n ≤ (96*4^6) * ((n/3:ℕ):ℝ)^6 := by
  have hc := capCost_pos n
  have hn : (n:ℝ) ≤ 4*((n/3:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 4*(n/3) by unfold extra at he; omega)
  have ht : ((n/3:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 3
  calc
    _ ≤ (n+1:ℝ) * capCost n * n := by gcongr
    _ ≤ 96 * (n:ℝ)^6 := capCost_bound (by omega)
    _ ≤ 96 * (4*((n/3:ℕ):ℝ))^6 := by gcongr
    _ = _ := by ring

theorem localization (p : Parameters) : ∃ N, Localization (p.later N) := by
  have he : p.ε ≤ 1 := p.tiny.trans (by norm_num)
  obtain ⟨ρ,η,g⟩ := choose_gaps p.epsilon_pos he
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (show 0 ≤ 1-p.ε/4 by linarith) (by linarith [p.epsilon_pos])
  have hh := ht.const_mul (96*4^6 * extraCost ρ η)
  rw [mul_zero] at hh
  have hr : ∀ᶠ m : ℕ in atTop, ready ρ η m :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.and (hh.eventually (gt_mem_nhds p.pos)))
  refine ⟨3*N,?_⟩
  intro n hn E _ hD k hk A ha
  have hn' : 3*N ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hr',hs⟩ := hN (n/3) (by omega)
  have hn0 : 0 < n := by omega
  have hax : Axes (incidence E) p A := ⟨ha,hD.1,hn0⟩
  refine (hax.partial_bound hD.2.1 hD.2.2 hk g hr').trans ?_
  have hc := g.cost
  have hb : 0 ≤ 1-p.ε/4 := by linarith
  have hm := Nat.zero_lt_of_lt hk
  change _ ≤ p.C/n
  rw [le_div_iff₀ (show (0:ℝ) < n by positivity)]
  calc
    _ = (((n/3:ℕ)+1:ℝ)*capCost n*n) * (extraCost ρ η * (1-p.ε/4)^(n/3)) := by ring
    _ ≤ ((96*4^6)*((n/3:ℕ):ℝ)^6) * (extraCost ρ η * (1-p.ε/4)^(n/3)) :=
      mul_le_mul_of_nonneg_right (single_cost hm hD.2.2) (by positivity)
    _ = 96*4^6 * extraCost ρ η * (((n/3:ℕ):ℝ)^6 * (1-p.ε/4)^(n/3)) := by ring
    _ ≤ p.C := le_of_lt hs

end

end NearTransversals.OneBlock
