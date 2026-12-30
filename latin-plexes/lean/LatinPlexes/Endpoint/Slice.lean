module

public import LatinPlexes.Endpoint.Estimate

@[expose] public section

/-! A flat slice kills the test at every centered stationary point. -/

namespace LatinPlexes.Endpoint

open NearTransversals PerfectCovers Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

open Filter

variable {N : ℕ} {S : Array3 N} {A : Finset (Point N)}
    {u : Point N} {ε lam : ℝ}

theorem flat_wheel (h : FlatSlice S) :
    ∃ (i : Fin 3) (x : Fin N), ∀ y z, wheel S i x y z = 1/(N:ℝ) := by
  rcases h with ⟨x,hx⟩ | ⟨x,hx⟩ | ⟨x,hx⟩
  · exact ⟨0,x,hx⟩
  · exact ⟨1,x,fun y z => hx z y⟩
  · exact ⟨2,x,hx⟩

theorem vanishing (h : FlatSlice S) (hu : Stationary S u lam) (hz : ZeroMeans u) :
    Z u = 0 := by
  obtain ⟨i,x,hx⟩ := flat_wheel h
  have hc : contract S u i x = 0 := by
    simp only [contract,hx,← mul_sum,hz (i+2),mul_zero,sum_const_zero]
  have he := hu.2.2.2 i x
  rw [form_coord,hc,zero_div,eq_comm,mul_eq_zero] at he
  have hv : u (i,x) = 0 := by
    simpa using he.resolve_left (Complex.ofReal_ne_zero.mpr hu.2.1.ne')
  have ht : test u = 0 := by
    apply prod_eq_zero (mem_univ i)
    apply prod_eq_zero (mem_univ x)
    rw [hv,mul_zero]
  rw [Z,ht,map_zero]

theorem sum_bound (hN : 0 < N) (hw : Polystochastic S)
    (h : FlatSlice S) (ha : Cover S ε A) : ‖stationarySum S (allAxes A)‖ ≤ 1 := by
  have hz : (∑ u ∈ A, (‖form S u‖ : ℂ)^N * Z u) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    obtain ⟨hz,_,_,hs⟩ := ha.good u hu
    rw [vanishing h hs hz,mul_zero]
  rw [stationarySum,allAxes,sum_insert (ha.center_out hN),hz,add_zero,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hw.form_bound hN (unit_center hN)))
    (norm_nonneg _) (Z_le (unit_center hN))

theorem factor_pos (hN : 0 < N) : 0 < latinFactor N N := by
  have hd : 0 < N.descFactorial N := Nat.descFactorial_pos.mpr le_rfl
  have hf := Nat.factorial_pos N
  unfold latinFactor NearTransversals.falling
  positivity

theorem slice_estimate : SliceInput := by
  intro δ hd
  obtain ⟨s,p,hp⟩ := compatible_parameters
  have ht := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (((eventually_ge_atTop (1:ℕ)).and
    (estimate hp.fits (show 0 < δ/6 by positivity))).and
      (ht.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))))
  refine ⟨M,?_⟩
  intro N hn S hw hflat
  obtain ⟨⟨hN,hest⟩,hb⟩ := hM N hn
  obtain ⟨A,ha,_,he⟩ := hest S hw
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hc : ((allAxes A).card:ℝ) ≤ 3*N := by
    exact_mod_cast (ha.card_axes hN).trans (show 2*N+1 ≤ 3*N by omega)
  have hk : 0 ≤ kappa S := by
    unfold kappa
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hz : ‖(Real.exp (-(kappa S)/2) : ℂ) * stationarySum S (allAxes A)‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by linarith)) (norm_nonneg _)
      (sum_bound hN hw hflat ha)
  have hh := (norm_le_norm_sub_add _ _).trans (add_le_add he hz)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  rw [← div_le_iff₀ (factor_pos hN)]
  refine ((le_abs_self (normalized S N)).trans hh).trans ?_
  have hb' : (1:ℝ) ≤ δ / 2 * N := (div_le_iff₀ hN').mp hb.le
  nlinarith

end

end LatinPlexes.Endpoint
