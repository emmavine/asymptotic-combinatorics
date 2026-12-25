module

public import HyperTours.Join.FreshAux
public import HyperTours.Join.Contacts
public import HyperTours.Skeleton

/-!
# `FreshStep` (article, Lemma 8.1)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace HyperTours
namespace Join

open Tours

theorem freshStep : FreshStep := by
  intro few gauss s p ρ μ Z hs hp1 hpt hρ hZ hμ ε hε
  obtain ⟨τ, a, C, η, τ1, τs, a1, C0, η0, hfew⟩ := few s μ hs hμ ε hε
  obtain ⟨c, c0, hg⟩ := gauss
  have hprob := hρ.prob
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set g := gF ρ with hgdef
  set Z0 := max Z 0 with hZ0
  have Z00 : 0 ≤ Z0 := le_max_right _ _
  have bd : ∀ t, g t ≤ Z0 := by
    intro t
    refine (gF_le_iff hρ Z00 t).2 ?_
    have h1 : ρ (Set.Ioi Z0) = 0 := measure_mono_null (Set.Ioi_subset_Ioi (le_max_left _ _)) hZ
    have h2 : ρ.real (Set.Iic Z0) = 1 := by
      have h3 := measureReal_add_measureReal_compl (μ := ρ) (measurableSet_Iic (a := Z0))
      rw [Set.compl_Iic, probReal_univ] at h3
      have h4 : ρ.real (Set.Ioi Z0) = 0 := by rw [measureReal_def, h1]; rfl
      linarith
    rw [h2]
    linarith [Real.exp_pos (-t)]
  have g0 : g 0 = 0 :=
    le_antisymm ((gF_le_iff hρ le_rfl 0).2 (by simp)) (gF_nonneg _)
  have gm : Measurable g := (gF_mono hρ).measurable
  obtain ⟨Ce, Ce0, sc⟩ := scalar_bound hs (gF_asymp hs hρ) g0 bd Z00 a1 hε
  set γ := min 2 (2 / s) with hγ
  have γ0 : 0 < γ := lt_min two_pos (div_pos two_pos hs)
  have γ2 : γ ≤ 2 := min_le_left _ _
  have p0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  set q := p.toReal with hq
  have q0 : 0 < q := ENNReal.toReal_pos p0 hpt
  obtain ⟨M, Mtop, mom⟩ := moment_of_tail (q := γ * q) c0 (mul_pos γ0 q0)
  set Mr := (M ^ (1 / q)).toReal with hMr
  have Mrtop : M ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) Mtop
  set bt := beta s μ with hbt
  -- the deterministic bounds
  set B : ℕ → ℝ := fun D => Ce * 2 ^ γ * ((D:ℝ) ^ (1 / s) * ((2:ℝ) ^ D) ^ (-(γ / 2))) with hB
  set L : ℕ → ℝ := fun D => 2 ^ D * (D:ℝ) ^ (-τ) * (C + 1 + C * (τ + 1) * Real.log D) with hL
  set m : ℕ → ℝ := fun D => Real.sqrt (L D / c) with hm
  set A : ℕ → ℝ := fun D => (1 + ε) * (bt + 2 * ε) + Ce * η D + B D * m D ^ γ with hA
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have B0 : ∀ D, 0 ≤ B D := fun D => mul_nonneg (mul_nonneg Ce0 (by positivity))
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (by positivity) _))
  have Blim : Tendsto B atTop (𝓝 0) := by
    have h1 := (tendsto_pow_exp (k := 1 / s) (c := Real.log 2 * (γ / 2)) (e := 1)
      (mul_pos (Real.log_pos one_lt_two) (half_pos γ0)) one_pos).comp cast
    have h2 := h1.const_mul (Ce * 2 ^ γ)
    rw [mul_zero] at h2
    refine h2.congr fun D => ?_
    simp only [hB, Function.comp_apply, Real.rpow_one]
    congr 2
    rw [← Real.rpow_natCast 2 D, ← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos two_pos]
    congr 1; ring
  have Bm : Tendsto (fun D => B D * m D ^ γ) atTop (𝓝 0) := by
    set r := (1 / s) / (γ / 2) with hr
    have rτ : r < τ := by
      rw [hr, div_lt_iff₀ (half_pos γ0), hγ]
      rcases le_total (2:ℝ) (2 / s) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]
        have : τ * (2 / s / 2) = τ * (1 / s) := by ring
        rw [this]
        have := mul_lt_mul_of_pos_right τ1 (one_div_pos.2 hs)
        linarith
    set δ := (τ - r) / 2 with hδ
    have δ0 : 0 < δ := by rw [hδ]; linarith
    set K0 := C + 1 + C * (τ + 1) / δ with hK0
    have τ0 : 0 ≤ τ + 1 := by linarith
    have K00 : 0 ≤ K0 := by
      have : 0 ≤ C * (τ + 1) / δ := div_nonneg (mul_nonneg C0 τ0) δ0.le
      linarith
    have e0 : 1 / s + (δ - τ) * (γ / 2) < 0 := by
      have h1 : r * (γ / 2) = 1 / s := by rw [hr]; exact div_mul_cancel₀ _ (half_pos γ0).ne'
      have h2 : 0 < (τ - r - δ) * (γ / 2) := mul_pos (by rw [hδ]; linarith) (half_pos γ0)
      nlinarith
    have lim : Tendsto (fun D : ℕ => Ce * 2 ^ γ * (K0 / c) ^ (γ / 2)
        * (D:ℝ) ^ (1 / s + (δ - τ) * (γ / 2))) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (neg_pos.2 e0)).comp cast).const_mul
        (Ce * 2 ^ γ * (K0 / c) ^ (γ / 2))
      simpa only [neg_neg, mul_zero, Function.comp_def] using h1
    refine squeeze_zero' ?_ ?_ lim
    · exact Eventually.of_forall fun D =>
        mul_nonneg (B0 D) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    filter_upwards [eventually_ge_atTop 1] with D hD
    have x1 : (1:ℝ) ≤ D := by exact_mod_cast hD
    have x0 : (0:ℝ) < D := by linarith
    have lg : 0 ≤ Real.log D := Real.log_nonneg x1
    have U0 : (0:ℝ) < 2 ^ D := by positivity
    have L0 : 0 ≤ L D := by
      simp only [hL]
      refine mul_nonneg (mul_nonneg U0.le (Real.rpow_nonneg x0.le _)) ?_
      have := mul_nonneg (mul_nonneg C0 τ0) lg
      linarith
    have br : C + 1 + C * (τ + 1) * Real.log D ≤ K0 * (D:ℝ) ^ δ := by
      have h1 := Real.log_le_rpow_div x0.le δ0
      have h2 : 1 ≤ (D:ℝ) ^ δ := Real.one_le_rpow x1 δ0.le
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg C0 τ0)
      have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C + 1 by linarith)
      have e : K0 * (D:ℝ) ^ δ = (C + 1) * (D:ℝ) ^ δ + C * (τ + 1) * ((D:ℝ) ^ δ / δ) := by
        rw [hK0]; ring
      rw [e]; linarith
    have Lc : L D / c ≤ 2 ^ D * (K0 / c * (D:ℝ) ^ (δ - τ)) := by
      have h1 : (D:ℝ) ^ (δ - τ) = (D:ℝ) ^ (-τ) * (D:ℝ) ^ δ := by
        rw [← Real.rpow_add x0]; ring_nf
      have h2 := mul_le_mul_of_nonneg_left br
        (mul_nonneg U0.le (Real.rpow_nonneg x0.le (-τ)))
      have h3 := div_le_div_of_nonneg_right h2 c0.le
      refine h3.trans (le_of_eq ?_)
      rw [h1]; ring
    have mg : m D ^ γ = (L D / c) ^ (γ / 2) := by
      simp only [hm]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg L0 c0.le)]
      congr 1; ring
    have h5 : m D ^ γ ≤ ((2:ℝ) ^ D) ^ (γ / 2) * ((K0 / c) ^ (γ / 2) * (D:ℝ) ^ ((δ - τ) * (γ / 2))) := by
      rw [mg]
      refine (Real.rpow_le_rpow (div_nonneg L0 c0.le) Lc (half_pos γ0).le).trans (le_of_eq ?_)
      have k0 : 0 ≤ K0 / c := div_nonneg K00 c0.le
      rw [Real.mul_rpow U0.le (mul_nonneg k0 (Real.rpow_nonneg x0.le _)),
        Real.mul_rpow k0 (Real.rpow_nonneg x0.le _), ← Real.rpow_mul x0.le]
    refine (mul_le_mul_of_nonneg_left h5 (B0 D)).trans (le_of_eq ?_)
    have h6 : ((2:ℝ) ^ D) ^ (-(γ / 2)) * ((2:ℝ) ^ D) ^ (γ / 2) = 1 := by
      rw [← Real.rpow_add U0, neg_add_cancel, Real.rpow_zero]
    have h7 : (D:ℝ) ^ (1 / s) * (D:ℝ) ^ ((δ - τ) * (γ / 2)) = (D:ℝ) ^ (1 / s + (δ - τ) * (γ / 2)) :=
      (Real.rpow_add x0 _ _).symm
    simp only [hB]
    rw [← h7]
    linear_combination (Ce * 2 ^ γ * (D:ℝ) ^ (1 / s) * (K0 / c) ^ (γ / 2)
      * (D:ℝ) ^ ((δ - τ) * (γ / 2))) * h6
  have lim : Tendsto (fun D => A D + B D * Mr) atTop (𝓝 ((1 + ε) * (bt + 2 * ε))) := by
    have h1 := (((η0.const_mul Ce).const_add ((1 + ε) * (bt + 2 * ε))).add Bm).add
      (Blim.mul_const Mr)
    simpa only [mul_zero, add_zero, zero_mul] using h1
  refine ⟨τ, C, τ1, τs, C0, ?_⟩
  filter_upwards [hfew, eventually_ge_atTop 1,
    lim.eventually_le_const (show (1 + ε) * (bt + 2 * ε) < (1 + ε) * (bt + 2 * ε) + ε by linarith)]
    with D hS hD hAB
  classical
  have x1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have x0 : (0:ℝ) < D := by linarith
  set U : ℝ := 2 ^ D with hU
  have U0 : 0 < U := by positivity
  set B1 := (bt + 2 * ε) * U * (D:ℝ) ^ (-(1 / s)) with hB1
  set B2 := η D * U * (D:ℝ) ^ (-(1 / s)) with hB2
  set SR : Finset (Sym2 (Cube D)) → Set (Sym2 (Cube D) → ℝ) := fun R =>
    {Y | ∃ P, IsPathCover (Q D) P R ∧ ∑ e ∈ P, max (Y e) 0 ^ (1 / s) ≤ B1 ∧
      ∑ e ∈ P, max (Y e) 0 ^ (a / s) ≤ B2} with hSR
  have closed : ∀ R, IsClosed (SR R) := by
    intro R
    have e : SR R = ⋃ P : Finset (Sym2 (Cube D)), {Y | IsPathCover (Q D) P R ∧
        ∑ e ∈ P, max (Y e) 0 ^ (1 / s) ≤ B1 ∧ ∑ e ∈ P, max (Y e) 0 ^ (a / s) ≤ B2} := by
      ext Y; simp only [hSR, Set.mem_setOf_eq, Set.mem_iUnion]
    rw [e]
    refine isClosed_iUnion_of_finite fun P => ?_
    by_cases h : IsPathCover (Q D) P R
    · simp only [h, true_and, Set.setOf_and]
      have cont : ∀ r : ℝ, 0 ≤ r → Continuous fun Y : Sym2 (Cube D) → ℝ =>
          ∑ e ∈ P, max (Y e) 0 ^ r := fun r r0 => continuous_finsetSum _ fun e _ =>
        ((continuous_apply e).max continuous_const).rpow_const fun _ => Or.inr r0
      exact (isClosed_le (cont _ (one_div_pos.2 hs).le) continuous_const).inter
        (isClosed_le (cont _ (div_nonneg (by linarith) hs.le)) continuous_const)
    · simp only [h, false_and, Set.setOf_false, isClosed_empty]
  -- the pigeonhole on the sets of end pairs
  set K : ℝ := C * U * (D:ℝ) ^ (-τ) with hK
  set Fam := (Q D).edgeFinset.powerset.filter fun T => (#T : ℝ) ≤ K with hFam
  set S := {Y : Sym2 (Cube D) → ℝ | ∃ M, IsTwoFactor (Q D) M ∧
      (numCycles M : ℝ) ≤ C * 2 ^ D * (D : ℝ) ^ (-τ) ∧
      ∑ e ∈ M, max (Y e) 0 ^ (1 / s) ≤ (beta s μ + 2 * ε) * 2 ^ D * (D : ℝ) ^ (-(1 / s)) ∧
      ∑ e ∈ M, max (Y e) 0 ^ (a / s) ≤ η D * 2 ^ D * (D : ℝ) ^ (-(1 / s))} with hSdef
  have Sbig : Real.exp (-C * U * (D:ℝ) ^ (-τ)) ≤ (marks D).real S :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hS
  have cover : S ⊆ ⋃ R ∈ Fam, SR R := by
    rintro Y ⟨N, m1, m2, m3, m4⟩
    obtain ⟨R, RN, Rc, pc⟩ := pathCover_of_factor m1
    have RF : R ∈ Fam := by
      refine mem_filter.2 ⟨mem_powerset.2 fun e he => ?_, ?_⟩
      · exact SimpleGraph.mem_edgeFinset.2 (m1.1 e (RN he))
      · have h1 : (#R : ℝ) ≤ numCycles N := by exact_mod_cast Rc
        exact h1.trans m2
    refine Set.mem_biUnion RF ⟨N \ R, pc, ?_, ?_⟩
    · exact (sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ =>
        Real.rpow_nonneg (le_max_right _ _) _).trans m3
    · exact (sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ =>
        Real.rpow_nonneg (le_max_right _ _) _).trans m4
  have Fne : Fam.Nonempty := by
    have : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.1 h, measureReal_empty] at Sbig
      exact absurd Sbig (not_le.2 (Real.exp_pos _))
    obtain ⟨Y, hY⟩ := this
    obtain ⟨R, hR⟩ := Set.mem_iUnion.1 (cover hY)
    obtain ⟨RF, _⟩ := Set.mem_iUnion.1 hR
    exact ⟨R, RF⟩
  obtain ⟨R, RF, Rmax⟩ := exists_max_image Fam (fun R => (marks D).real (SR R)) Fne
  have Fcard : (#Fam : ℝ) ≤ Real.exp (U * (D:ℝ) ^ (-τ) * (C * (τ + 1) * Real.log D + 1)) := by
    set x := (D:ℝ) ^ (-(τ + 1)) with hx
    have xp : 0 < x := Real.rpow_pos_of_pos x0 _
    have xl : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith)
    refine (card_small_le (Q D).edgeFinset xp xl).trans ?_
    have e1 : x ^ (-K) = Real.exp (K * (τ + 1) * Real.log D) := by
      rw [hx, ← Real.rpow_mul x0.le, Real.rpow_def_of_pos x0]; congr 1; ring
    rw [e1, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have N1 : (#(Q D).edgeFinset : ℝ) ≤ U * D := by
      rw [hU]; exact_mod_cast card_edges_le D
    have e2 : x * (U * D) = U * (D:ℝ) ^ (-τ) := by
      have : x * (D:ℝ) = (D:ℝ) ^ (-τ) := by
        rw [hx]
        nth_rewrite 2 [← Real.rpow_one (D:ℝ)]
        rw [← Real.rpow_add x0]; ring_nf
      rw [← this]; ring
    have := mul_le_mul_of_nonneg_left N1 xp.le
    rw [e2] at this
    have e3 : U * (D:ℝ) ^ (-τ) * (C * (τ + 1) * Real.log D + 1)
        = K * (τ + 1) * Real.log D + U * (D:ℝ) ^ (-τ) := by rw [hK]; ring
    rw [e3]; linarith
  have Rbig : Real.exp (-L D) ≤ (marks D).real (SR R) := by
    have h1 : (marks D).real S ≤ #Fam * (marks D).real (SR R) := by
      refine (measureReal_mono cover (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ?_)
      refine (sum_le_card_nsmul Fam _ _ Rmax).trans (le_of_eq ?_)
      rw [nsmul_eq_mul]
    have h2 := Sbig.trans (h1.trans (mul_le_mul_of_nonneg_right Fcard measureReal_nonneg))
    have e : -L D = -C * U * (D:ℝ) ^ (-τ)
        - U * (D:ℝ) ^ (-τ) * (C * (τ + 1) * Real.log D + 1) := by
      simp only [hL, ← hU]; ring
    rw [e, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm ((marks D).real (SR R))]
    exact h2
  have Rk : (#R : ℝ) ≤ C * 2 ^ D * (D:ℝ) ^ (-τ) := (mem_filter.1 RF).2
  have Rne : (SR R).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, measureReal_empty] at Rbig
    exact absurd Rbig (not_le.2 (Real.exp_pos _))
  refine ⟨R, Rk, ?_, ?_⟩
  · obtain ⟨Y, P, hP, _⟩ := Rne
    exact ⟨P, hP⟩
  -- the Gaussian side
  set κ := Sym2 (Cube D) ⊕ Sym2 (Cube D)
  set ν := Measure.pi fun _ : κ => gaussianReal 0 1 with hν
  have mpY : MeasurePreserving (Ymap (E := Sym2 (Cube D))) ν (marks D) := mp_Ymap
  set E := Ymap (E := Sym2 (Cube D)) ⁻¹' SR R with hE
  have Ec : IsClosed E := (closed R).preimage continuous_Ymap
  have Ebig : Real.exp (-L D) ≤ ν.real E := by
    rw [hE, mpY.measureReal_preimage (closed R).measurableSet.nullMeasurableSet]
    exact Rbig
  have Ene : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, measureReal_empty] at Ebig
    exact absurd Ebig (not_le.2 (Real.exp_pos _))
  set T : Set (EuclideanSpace ℝ κ) := WithLp.ofLp ⁻¹' E with hT
  have Tc : IsClosed T := Ec.preimage (PiLp.continuous_ofLp 2 _)
  have Tne : T.Nonempty := by
    obtain ⟨x, hx⟩ := Ene
    exact ⟨WithLp.toLp 2 x, hx⟩
  set Δ : (κ → ℝ) → ℝ := fun x => Metric.infDist (WithLp.toLp 2 x) T with hΔ
  have distE : ∀ x y : κ → ℝ, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    rw [EuclideanSpace.dist_eq]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]
  have Δlip : ∀ x y, |Δ x - Δ y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    rw [one_mul, ← distE, ← Real.dist_eq]
    have := (Metric.lipschitz_infDist_pt T).dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    rwa [NNReal.coe_one, one_mul] at this
  have Δc : Continuous Δ :=
    (Metric.continuous_infDist_pt T).comp (PiLp.continuous_toLp 2 _)
  obtain ⟨_, up⟩ := hg κ Δ 1 one_pos Δlip
  obtain ⟨_, down⟩ := hg κ (fun x => -Δ x) 1 one_pos (fun x y => by
    rw [neg_sub_neg, abs_sub_comm]; exact Δlip x y)
  set m0 := ∫ y, Δ y ∂ν with hm0
  have m00 : 0 ≤ m0 := integral_nonneg fun _ => Metric.infDist_nonneg
  have mm : m0 ≤ m D := by
    have h1 := down m0 m00
    rw [integral_neg, one_pow, div_one] at h1
    have h2 : ν.real E ≤ Real.exp (-c * m0 ^ 2) := by
      refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans h1
      have : Δ x = 0 := Metric.infDist_zero_of_mem (show WithLp.toLp 2 x ∈ T from hx)
      change m0 ≤ -Δ x - -m0
      rw [this]; linarith
    have h3 := Real.exp_le_exp.1 (Ebig.trans h2)
    have h4 : m0 ^ 2 ≤ L D / c := by
      rw [le_div_iff₀ c0]; nlinarith
    exact Real.le_sqrt_of_sq_le h4
  set W : (κ → ℝ) → ℝ := fun x => max (Δ x - m0) 0 with hW
  have W0 : ∀ x, 0 ≤ W x := fun _ => le_max_right _ _
  have Wm : Measurable W := ((Δc.sub continuous_const).max continuous_const).measurable
  have Wmom : ∫⁻ x, ENNReal.ofReal (W x ^ (γ * q)) ∂ν ≤ M := by
    refine mom _ ν W W0 Wm fun t t0 => ?_
    have h1 := up t t0.le
    rw [one_pow, div_one] at h1
    have h2 : ν.real {x | t ≤ W x} ≤ Real.exp (-c * t ^ 2) := by
      refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans h1
      have h3 : t ≤ max (Δ x - m0) 0 := hx
      rcases le_max_iff.1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 (not_le.2 t0)
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h2
  -- the costs
  set Tm : (κ → ℝ) → Sym2 (Cube D) → ℝ := fun x e => g (Ymap x e) with hTm
  have mpT : MeasurePreserving Tm ν (cubeCosts D ρ) := by
    have h1 : MeasurePreserving (fun (y : Sym2 (Cube D) → ℝ) e => g (y e)) (marks D)
        (cubeCosts D ρ) := measurePreserving_pi _ _ fun _ => ⟨gm, map_gF hρ⟩
    exact h1.comp mpY
  set f : (Sym2 (Cube D) → ℝ) → ℝ := fun z => scale s D * coverCost (Q D) R z with hf
  have fm : Measurable f := (measurable_leastCost _).const_mul _
  rw [← eLpNorm_comp_measurePreserving fm.aestronglyMeasurable mpT]
  have sc0 : 0 ≤ scale s D := div_nonneg (Real.rpow_nonneg x0.le _) (by positivity)
  have mD0 : 0 ≤ m D := Real.sqrt_nonneg _
  have point : ∀ x, ‖(f ∘ Tm) x‖ ≤ A D + B D * W x ^ γ := by
    intro x
    have z0 : ∀ e, 0 ≤ Tm x e := fun e => gF_nonneg _
    have J0 : 0 ≤ coverCost (Q D) R (Tm x) := leastCost_nonneg z0
    rw [Function.comp_apply, Real.norm_of_nonneg (mul_nonneg sc0 J0)]
    obtain ⟨w, wT, wd⟩ := Tc.exists_infDist_eq_dist Tne (WithLp.toLp 2 x)
    set x' : κ → ℝ := w.ofLp with hx'
    have x'E : x' ∈ E := wT
    obtain ⟨P, pc, s1, s2⟩ := x'E
    have Δx : Δ x = Real.sqrt (∑ i, (x i - x' i) ^ 2) := by
      rw [← distE]; exact wd
    set δ : Sym2 (Cube D) → ℝ := fun e =>
      Real.sqrt ((x (.inl e) - x' (.inl e)) ^ 2 + (x (.inr e) - x' (.inr e)) ^ 2) with hδ
    have Δ0 : 0 ≤ Δ x := Metric.infDist_nonneg
    have δsq : ∑ e ∈ P, δ e ^ 2 ≤ Δ x ^ 2 := by
      rw [Δx, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_sum_type,
        ← sum_add_distrib]
      refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_))
        (sum_le_sum_of_subset_of_nonneg (subset_univ P) fun _ _ _ =>
          add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact Real.sq_sqrt (by positivity)
    have Pc : (#P : ℝ) ≤ U := by
      have h := card_pathCover_le pc
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
      rw [hU]; exact_mod_cast h
    have hold := sum_rpow_le P δ (fun _ => Real.sqrt_nonneg _) γ0 γ2 Pc Δ0 δsq
    have edge : ∀ e ∈ P, Tm x e ≤ (1 + ε) * max (Ymap x' e) 0 ^ (1 / s)
        + Ce * (max (Ymap x' e) 0 ^ (a / s) + δ e ^ γ) := by
      intro e _
      have Y0 : ∀ v : κ → ℝ, 0 ≤ Ymap v e := fun v => by unfold Ymap; positivity
      have h := sc (Real.sqrt (Ymap x' e)) (Real.sqrt (Ymap x e)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (Y0 x)] at h
      have pw : ∀ r : ℝ, Real.sqrt (Ymap x' e) ^ (2 * r) = Ymap x' e ^ r := by
        intro r
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Y0 x')]; congr 1; ring
      have e1 : (2:ℝ) / s = 2 * (1 / s) := by ring
      have e2 : 2 * a / s = 2 * (a / s) := by ring
      rw [max_eq_left (Y0 x')]
      rw [e2, pw] at h
      rw [show Real.sqrt (Ymap x' e) ^ (2 / s) = Ymap x' e ^ (1 / s) by rw [e1, pw]] at h
      refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) Ce0))
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ γ0.le
      rw [abs_sub_comm]
      exact abs_norm_sub_le _ _ _ _
    have J : coverCost (Q D) R (Tm x)
        ≤ (1 + ε) * B1 + Ce * (B2 + U ^ (1 - γ / 2) * Δ x ^ γ) := by
      refine (leastCost_le (P := fun N => IsPathCover (Q D) N R) pc).trans
        ((sum_le_sum edge).trans ?_)
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
      exact add_le_add (mul_le_mul_of_nonneg_left s1 (by linarith))
        (mul_le_mul_of_nonneg_left (add_le_add s2 hold) Ce0)
    have ΔW : Δ x ^ γ ≤ 2 ^ γ * (m D ^ γ + W x ^ γ) := by
      have h1 : Δ x ≤ m D + W x := by
        have h2 : Δ x - m0 ≤ W x := le_max_left _ _
        linarith
      have h3 : Δ x ≤ 2 * max (m D) (W x) := by
        have := le_max_left (m D) (W x)
        have := le_max_right (m D) (W x)
        linarith
      have mx : 0 ≤ max (m D) (W x) := le_trans mD0 (le_max_left _ _)
      refine (Real.rpow_le_rpow Δ0 h3 γ0.le).trans ?_
      rw [Real.mul_rpow zero_le_two mx]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_cases (m D) (W x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact le_add_of_nonneg_right (Real.rpow_nonneg (W0 x) _)
      · exact le_add_of_nonneg_left (Real.rpow_nonneg mD0 _)
    have sU : scale s D = (D:ℝ) ^ (1 / s) / U := rfl
    have inv : (D:ℝ) ^ (1 / s) * (D:ℝ) ^ (-(1 / s)) = 1 := by
      rw [← Real.rpow_add x0, add_neg_cancel, Real.rpow_zero]
    have Upow : U ^ (1 - γ / 2) = U * U ^ (-(γ / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add U0, Real.rpow_one]
    have h1 := mul_le_mul_of_nonneg_left J sc0
    have e1 : scale s D * ((1 + ε) * B1 + Ce * (B2 + U ^ (1 - γ / 2) * Δ x ^ γ))
        = (1 + ε) * (bt + 2 * ε) + Ce * η D
          + Ce * ((D:ℝ) ^ (1 / s) * U ^ (-(γ / 2))) * Δ x ^ γ := by
      rw [sU, hB1, hB2, Upow]
      have : U ≠ 0 := U0.ne'
      field_simp
      linear_combination ((1 + ε) * (bt + 2 * ε) + Ce * η D) * inv
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left ΔW (mul_nonneg Ce0
      (mul_nonneg (Real.rpow_nonneg x0.le (1 / s)) (Real.rpow_nonneg U0.le (-(γ / 2)))))
    have e2 : Ce * ((D:ℝ) ^ (1 / s) * U ^ (-(γ / 2))) * (2 ^ γ * (m D ^ γ + W x ^ γ))
        = B D * m D ^ γ + B D * W x ^ γ := by
      simp only [hB, ← hU]; ring
    rw [e2] at h2
    simp only [hA]
    linarith
  have A0 : 0 ≤ A D := by
    obtain ⟨Y, P, _, s1, s2⟩ := Rne
    have h1 : 0 ≤ B1 := (sum_nonneg fun e _ => Real.rpow_nonneg (le_max_right _ _) _).trans s1
    have h2 : 0 ≤ B2 := (sum_nonneg fun e _ => Real.rpow_nonneg (le_max_right _ _) _).trans s2
    have pos : 0 < U * (D:ℝ) ^ (-(1 / s)) := mul_pos U0 (Real.rpow_pos_of_pos x0 _)
    rw [hB1, mul_assoc] at h1
    rw [hB2, mul_assoc] at h2
    have h3 := nonneg_of_mul_nonneg_left h1 pos
    have h4 := nonneg_of_mul_nonneg_left h2 pos
    simp only [hA]
    exact add_nonneg (add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg Ce0 h4))
      (mul_nonneg (B0 D) (Real.rpow_nonneg mD0 _))
  have Wγm : Measurable fun x => W x ^ γ := Wm.pow_const _
  have normW : eLpNorm (fun x => W x ^ γ) p ν ≤ M ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal p0 hpt Wγm.aestronglyMeasurable, ← hq]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) Wmom
    rw [Real.enorm_of_nonneg (Real.rpow_nonneg (W0 x) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (W0 x) _) q0.le, ← Real.rpow_mul (W0 x)]
  calc eLpNorm (f ∘ Tm) p ν
      ≤ eLpNorm (fun x => A D + B D * W x ^ γ) p ν := eLpNorm_mono_real (fm.comp mpT.measurable).aestronglyMeasurable point
    _ ≤ eLpNorm (fun _ : κ → ℝ => A D) p ν + eLpNorm (fun x => B D * W x ^ γ) p ν :=
        eLpNorm_add_le hp1
    _ ≤ ENNReal.ofReal (A D) + ENNReal.ofReal (B D) * M ^ (1 / q) := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [eLpNorm_const _ p0 (IsProbabilityMeasure.ne_zero ν), measure_univ,
            ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg A0]
        · have e : (fun x => B D * W x ^ γ) = B D • fun x => W x ^ γ := rfl
          rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg (B0 D)]
          exact mul_le_mul_right normW _
    _ = ENNReal.ofReal (A D + B D * Mr) := by
        rw [ENNReal.ofReal_add A0 (mul_nonneg (B0 D) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (B0 D),
          show ENNReal.ofReal Mr = M ^ (1 / q) from ENNReal.ofReal_toReal Mrtop]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hAB

end Join
end HyperTours
