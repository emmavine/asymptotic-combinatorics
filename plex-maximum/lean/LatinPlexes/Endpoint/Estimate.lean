module

public import LatinPlexes.Inputs
public import PerfectCovers.Full.Global
public import PerfectCovers.Directions.Unique

@[expose] public section

/-! Full-size localization with an error proportional to the actual number of axes. -/

namespace LatinPlexes.Endpoint

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

open NearTransversals.Reveal Filter

variable {N : ℕ} {S : Array3 N} {A : Finset (Point N)}
    {p : Parameters} {s : Savings} {δ : ℝ}

theorem small (p : Parameters) : 2*p.ε ≤ 1/10000 := by
  linarith [p.epsilon_small,p.alpha_small]

theorem leading_full (hN : 0 < N) (S : Array3 N) :
    leading S N = Real.exp (-(kappa S) / 2) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  rw [leading]
  congr 1
  field_simp

theorem remainder (hN : 0 < N) (ha : Cover S p.ε A) :
    (normalized S N : ℂ) - ∑ u ∈ allAxes A, part S N p.α u =
      pairing (partialForm S N) (residual p.α A) := by
  have he := Full.endpoint_test S hN (le_refl N)
  rw [pairing_sectors S N p.α A] at he
  rw [he,allAxes,sum_insert (ha.center_out hN)]
  ring

theorem local_estimate (hs : s.Fits p.α p.ε) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Array3 N, Polystochastic S → ∀ u, Peak S p.ε u →
      ‖part S N p.α u - (Real.exp (-(kappa S)/2) : ℂ) *
        Full.multiplier u ‖form S u‖‖ ≤ δ := by
  have hd' : 0 < δ/2 := by positivity
  have ht := tendsto_const_div_atTop_nhds_zero_nat (constantCost s p.α)
  filter_upwards [eventually_ge_atTop 1, Full.eventual_sum hs hd', ht.eventually (gt_mem_nhds hd')]
    with N hn hm ht
  intro S hw u hu
  have hf := hu.2.frame hn
  have ha := hm _ hw u hu.1.1 _ hf hu.1.2
  rw [← Full.compare_identity hw hn hu.2] at ha
  have hz : ‖Full.multiplier u ‖form S u‖‖ ≤ 1 := by
    rw [Full.multiplier,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hf.le) (norm_nonneg _) (Z_le hu.1.1)
  have hc := Full.central_bound hs hw hn
  rw [leading_full hn] at hc
  rw [mul_comm (Real.exp _ : ℂ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Full.multiplier u ‖form S u‖ * part S N p.α (center N)) _).trans ?_
  rw [← mul_sub,norm_mul]
  have hb := (mul_le_of_le_one_left (norm_nonneg _) hz).trans hc
  exact (add_le_add ha (hb.trans ht.le)).trans_eq (by ring)

/-- The error is uniform even if the number of stationary classes stays bounded. -/
theorem estimate (hs : s.Fits p.α p.ε) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Array3 N, Polystochastic S →
      ∃ A : Finset (Point N), Cover S p.ε A ∧ Representatives S p.ε AllBlocks (allAxes A) ∧
        ‖(normalized S N : ℂ) - (Real.exp (-(kappa S)/2) : ℂ) *
          stationarySum S (allAxes A)‖ ≤ δ * (allAxes A).card := by
  have hd' : 0 < δ/2 := by positivity
  have ht := tendsto_const_div_atTop_nhds_zero_nat p.C
  filter_upwards [eventually_ge_atTop 1, local_estimate hs hd', Full.localized_test p,
    ht.eventually (gt_mem_nhds hd')] with N hn hl hr ht
  intro S hw
  obtain ⟨A,ha,hA,_⟩ := Full.full_cover hw hn p.epsilon_pos.le p.tiny
    (Directions.unique hw hn p.epsilon_pos.le p.tiny)
  refine ⟨A,ha,hA,?_⟩
  have hc : (1:ℝ) ≤ (allAxes A).card := by
    exact_mod_cast card_pos.mpr (show (allAxes A).Nonempty from ⟨center N,mem_axes.mpr (.inl rfl)⟩)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ allAxes A, part S N p.α u) _).trans ?_
  rw [remainder hn ha,stationarySum,mul_sum,← sum_sub_distrib]
  have hb := norm_sum_le_of_le (allAxes A) (fun u hu => hl S hw u (hA.good u hu).1)
  rw [sum_const,nsmul_eq_mul] at hb
  refine (add_le_add ((hr S hw A ha).trans ht.le) hb).trans ?_
  nlinarith

end

end LatinPlexes.Endpoint
