module

public import PerfectCovers.Full.Global
public import PerfectCovers.Directions.Unique

@[expose] public section

/-! The additive expansion for the number of full transversals, including its uniform local version. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal

theorem full_formula : FullFormula :=
  Full.formula_of_unique fun _ hn _ hw _ he hs => Directions.unique hw hn he.le hs

/-- All sufficiently small positive thresholds have a common choice of cutoff. -/
theorem full_local :
    ∃ α ε₀ : ℝ, 0 < α ∧ α ≤ 1/100 ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n, IsLatin L →
      ∀ u, Geometry.Peak (graph L) ε u →
        ‖part (graph L) n α u - Full.phase (graph L) u‖ ≤ δ := by
  obtain ⟨s,p,hp⟩ := compatible_parameters
  refine ⟨p.α,p.ε,p.alpha_pos,p.alpha_small,p.epsilon_pos,?_⟩
  intro ε he he' δ hd
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (1:ℕ)).and (Full.eventual_sum hp.fits
      (show 0 < δ/2 by positivity)))
  have ht := tendsto_const_div_atTop_nhds_zero_nat (constantCost s p.α)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < δ/2 by positivity)))
  refine ⟨max N M,(hN N le_rfl).1.trans (le_max_left _ _),?_⟩
  intro n hn L hL u hu
  obtain ⟨hn',hm⟩ := hN n ((le_max_left _ _).trans hn)
  have hc := (hM n ((le_max_right _ _).trans hn)).le
  have hw := graph_polystochastic hL
  have hf := hu.2.frame hn'
  have ha := hm _ hw u hu.1.1 _ hf ((sub_le_sub_left he' 1).trans hu.1.2)
  rw [← Full.compare_identity hw hn' hu.2] at ha
  have hz : ‖Full.multiplier u ‖form (graph L) u‖‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (Full.inflation_ge hf.le n)).trans
      (Full.inflate_mult hn' hu.1.1 hf.pos.le hf.le)
  rw [Full.phase,mul_comm (Real.exp _ : ℂ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Full.multiplier u ‖form (graph L) u‖ * part (graph L) n p.α (center n)) _).trans ?_
  change _ + ‖_ - Full.multiplier u ‖form (graph L) u‖ * (Real.exp (-(1:ℝ)/2) : ℂ)‖ ≤ _
  rw [← mul_sub,norm_mul]
  have hb := (mul_le_of_le_one_left (norm_nonneg _) hz).trans (Full.latin_center hp.fits hn' hL)
  exact (add_le_add ha (hb.trans hc)).trans_eq (by ring)

end

end PerfectCovers
