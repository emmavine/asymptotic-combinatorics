module

public import PerfectCovers.Full.Local
public import PerfectCovers.Full.Endpoint
public import PerfectCovers.Directions.Bridge

@[expose] public section

/-! A complete separated set of representatives gives the global formula. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Geometry NearTransversals.Moments NearTransversals.Prox Filter

namespace Full

variable {n k : ℕ} {u : Point n} {ε : ℝ} {w : Array3 n} {p : Parameters}

theorem full_cover (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε) (hs : ε ≤ 1/10000)
    (hu : Directions.Unique w ε) :
    ∃ A, Cover w ε A ∧ Representatives w ε AllBlocks (allAxes A) ∧
      ∀ u ∈ allAxes A, Selected w ε u := by
  have ht : ε ≤ 1/100 := by linarith
  obtain ⟨A,h,hm⟩ := maximal_net AllBlocks hw hn ht
  have good (u : Point n) (hu : u ∈ A) : ZeroMeans u :=
    (h.good u hu).1.zero_means hw hn ht (h.good u hu).2.2
  have reps : Representatives w ε AllBlocks (allAxes A) :=
    Directions.reps_of_maximal hw hn he ht trivial h hm hu
  refine ⟨A,⟨h.size hw hn ht,?_,h.apart,?_⟩,reps,?_⟩
  · intro u hv
    exact ⟨good u hv,‖form w u‖,(h.good _ hv).1.1.2,(h.good _ hv).1.2⟩
  · intro z hz hfo
    obtain ⟨u,_,hu',hd⟩ := full_approximation hw hn he hs z trivial ⟨hz,hfo⟩
    obtain ⟨v,hv,hne⟩ := h.witness hm hu' trivial ht
    have hv' : Peak w ε v := hv.elim (fun h => h.symm ▸ peak_center hw hn he)
      (fun hh => (h.good _ hh).1)
    refine ⟨v,hv,fun i => (distance_sine hv'.1.1 hz i).trans ?_⟩
    have hb := (distance_triangle hv'.1.1 hu'.1.1 hz i).trans
      (add_le_add (hv'.neighbors hu' hw hn he hne i) (hd i))
    refine (pow_le_pow_left₀ (distance_nonneg _ _ _) hb 2).trans_eq ?_
    rw [← add_mul,mul_pow,Real.sq_sqrt he]
    ring
  · intro u hv
    refine ⟨(reps.good u hv).1,?_⟩
    exact (mem_insert.mp hv).imp_right (good u)

theorem global_estimate (h : ∀ n : ℕ, 0 < n → ∀ w : Array3 n, Polystochastic w →
    Directions.Unique w p.ε) : GlobalEstimate p := by
  have hp := p.epsilon_pos
  have hs : p.ε ≤ 1/10000 := by linarith [p.epsilon_small,p.alpha_small]
  intro δ hd
  have ht := tendsto_const_div_atTop_nhds_zero_nat p.C
  filter_upwards [eventually_ge_atTop 1, localized_test p, ht.eventually (gt_mem_nhds hd)]
    with n hn hr ht
  intro L hL
  have hw := graph_polystochastic hL
  obtain ⟨A,ha,hA,hsel⟩ := full_cover hw hn hp.le hs (h n hn _ hw)
  refine ⟨⟨_,hA⟩,?_⟩
  intro B hB
  refine ⟨allAxes A,(ha.card_axes hn).trans (by omega),hsel,hB.sum_eq hA,?_⟩
  rw [full_remainder hn ha]
  exact (hr _ hw A ha).trans ht.le

theorem formula_of_unique (h : ∀ n : ℕ, 0 < n → ∀ w : Array3 n, Polystochastic w →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/10000 → Directions.Unique w ε) : FullFormula := by
  obtain ⟨s,p,hp⟩ := compatible_parameters
  refine assemble_estimates p.epsilon_pos ?_
  intro ε he he'
  let q : Parameters := { p with ε := ε, epsilon_pos := he, epsilon_small := he'.trans p.epsilon_small }
  have hf : s.Fits q.α q.ε := by
    refine ⟨hp.fits.length,?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) hp.fits.loss
  have ht : ε ≤ 1/10000 := by linarith [p.epsilon_small,p.alpha_small]
  exact ⟨q,rfl,local_estimate hf,global_estimate fun n hn w hw => h n hn w hw ε he ht⟩

end Full

end

end PerfectCovers
