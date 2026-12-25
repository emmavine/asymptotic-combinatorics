module

public import HyperTours.Join.FreshAux
public import HyperTours.Skeleton

/-!
# `ConcentrationStep` (article, end of Section 9)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace HyperTours
namespace Join

open Tours

/-! ## The two laws -/

lemma isCostLaw_exp : IsCostLaw 1 (expMeasure 1) := by
  have hp := isProbabilityMeasure_expMeasure (r := 1) one_pos
  refine ⟨hp, ?_, ?_⟩
  · have h := exp_ae_nonneg
    rw [ae_iff] at h
    have e : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
    rwa [e] at h
  · have d : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
      have := ((hasDerivAt_neg (0:ℝ)).exp).const_sub 1
      simpa using this
    have h := d.tendsto_slope_zero_right
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have t0 : (0:ℝ) < t := ht
    rw [exp_Iic t0.le, Real.rpow_one, zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero,
      smul_eq_mul, inv_mul_eq_div]

lemma unif_Iic {t : ℝ} (t0 : 0 ≤ t) : unif.real (Set.Iic t) = min t 1 := by
  unfold unif
  rw [measureReal_restrict_apply measurableSet_Iic]
  have e : Set.Iic t ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 (min t 1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
  rw [e, Real.volume_real_Icc_of_le (le_min t0 zero_le_one), sub_zero]

lemma isProb_unif : IsProbabilityMeasure unif := by
  constructor
  unfold unif
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

lemma isCostLaw_unif : IsCostLaw 1 unif := by
  refine ⟨isProb_unif, ?_, ?_⟩
  · unfold unif
    rw [Measure.restrict_apply measurableSet_Iio]
    have e : Set.Iio (0:ℝ) ∩ Set.Icc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩
      linarith
    rw [e, measure_empty]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [unif_Iic ht.1.le, min_eq_left ht.2.le, Real.rpow_one, div_self ht.1.ne']

lemma memLp_exp : MemLp id 1 (expMeasure 1) := by
  rw [memLp_one_iff_integrable, ← map_half_sq,
    integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  have h : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  exact ((h.comp_fst _).add (h.comp_snd _)).div_const 2

lemma memLp_unif : MemLp id 1 unif := by
  have := isProb_unif
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  unfold unif
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [id, Real.norm_of_nonneg hx.1]
  exact hx.2

lemma gF_exp {y : ℝ} (y0 : 0 ≤ y) : gF (expMeasure 1) y = y := by
  have key : ∀ x : ℝ, 0 ≤ x → (gF (expMeasure 1) y ≤ x ↔ y ≤ x) := by
    intro x x0
    rw [gF_le_iff isCostLaw_exp x0, exp_Iic x0]
    rw [sub_le_sub_iff_left, Real.exp_le_exp, neg_le_neg_iff]
  exact le_antisymm ((key y y0).2 le_rfl) ((key _ (gF_nonneg _)).1 le_rfl)

lemma gF_unif {y : ℝ} (y0 : 0 ≤ y) : gF unif y = 1 - Real.exp (-y) := by
  have e1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have key : ∀ x : ℝ, 0 ≤ x → (gF unif y ≤ x ↔ 1 - Real.exp (-y) ≤ x) := by
    intro x x0
    rw [gF_le_iff isCostLaw_unif x0, unif_Iic x0, le_min_iff]
    exact and_iff_left (by linarith [Real.exp_pos (-y)])
  exact le_antisymm ((key _ (by linarith)).2 le_rfl) ((key _ (gF_nonneg _)).1 le_rfl)

/-- `u ↦ sqrt (1 - exp (-u²))` is `1`-Lipschitz on `[0, ∞)`. -/
lemma psi_lip {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) :
    |Real.sqrt (1 - Real.exp (-b ^ 2)) - Real.sqrt (1 - Real.exp (-a ^ 2))| ≤ b - a := by
  rcases ab.eq_or_lt with rfl | lt
  · simp
  set ψ : ℝ → ℝ := fun u => Real.sqrt (1 - Real.exp (-u ^ 2)) with hψ
  have pos : ∀ u : ℝ, 0 < u → 0 < 1 - Real.exp (-u ^ 2) := by
    intro u u0
    have : Real.exp (-u ^ 2) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have der : ∀ u ∈ Set.Ioo a b, HasDerivAt ψ
      (-(Real.exp (-u ^ 2) * (-(2 * u))) / (2 * Real.sqrt (1 - Real.exp (-u ^ 2)))) u := by
    intro u hu
    have u0 : 0 < u := lt_of_le_of_lt a0 hu.1
    have h1 : HasDerivAt (fun v : ℝ => -v ^ 2) (-(2 * u)) u := by
      have := (hasDerivAt_pow 2 u).fun_neg
      simpa using this
    exact ((h1.exp).const_sub 1).sqrt (pos u u0).ne'
  have cont : ContinuousOn ψ (Set.Icc a b) := by
    apply Continuous.continuousOn
    rw [hψ]; fun_prop
  obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope ψ _ lt cont der
  have u0 : 0 < u := lt_of_le_of_lt a0 hu.1
  have sp : 0 < Real.sqrt (1 - Real.exp (-u ^ 2)) := Real.sqrt_pos.2 (pos u u0)
  set D := -(Real.exp (-u ^ 2) * (-(2 * u))) / (2 * Real.sqrt (1 - Real.exp (-u ^ 2))) with hD
  have D0 : 0 ≤ D := by
    refine div_nonneg ?_ (by positivity)
    have := mul_nonneg (Real.exp_pos (-u ^ 2)).le (show 0 ≤ 2 * u by linarith)
    linarith
  have D1 : D ≤ 1 := by
    have e2 : D = u * Real.exp (-u ^ 2) / Real.sqrt (1 - Real.exp (-u ^ 2)) := by
      rw [hD]; field_simp
    rw [e2, div_le_one sp]
    refine Real.le_sqrt_of_sq_le ?_
    set v := u ^ 2 with hv
    have v0 : 0 ≤ v := sq_nonneg _
    have E0 := Real.exp_pos (-v)
    have E1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have k : Real.exp (-v) * (1 + v) ≤ 1 := by
      have h := Real.add_one_le_exp v
      calc _ ≤ Real.exp (-v) * Real.exp v := by
            exact mul_le_mul_of_nonneg_left (by linarith) E0.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [mul_pow, ← hv, sq (Real.exp (-v))]
    have h2 : v * Real.exp (-v) * Real.exp (-v) ≤ v * Real.exp (-v) :=
      mul_le_of_le_one_right (mul_nonneg v0 E0.le) E1
    nlinarith
  rw [abs_le]
  have ba : 0 < b - a := sub_pos.2 lt
  have h1 : ψ b - ψ a = D * (b - a) := by rw [e]; field_simp
  have h2 : D * (b - a) ≤ b - a := mul_le_of_le_one_left ba.le D1
  have h3 : 0 ≤ D * (b - a) := mul_nonneg D0 ba.le
  change -(b - a) ≤ ψ b - ψ a ∧ ψ b - ψ a ≤ b - a
  constructor <;> linarith

/-! ## The square root of a least cost -/

variable {ι : Type*} [DecidableEq ι]

lemma sqrt_sum_le (M : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ i ∈ M, f i ^ 2)
      ≤ Real.sqrt (∑ i ∈ M, g i ^ 2) + Real.sqrt (∑ i ∈ M, (f i - g i) ^ 2) := by
  have nm : ∀ h : ι → ℝ, ‖(WithLp.toLp 2 (fun i : M => h i) : EuclideanSpace ℝ M)‖
      = Real.sqrt (∑ i ∈ M, h i ^ 2) := by
    intro h
    rw [EuclideanSpace.norm_eq, ← sum_coe_sort M (fun i => h i ^ 2)]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs])
  have h := norm_le_norm_add_norm_sub' (WithLp.toLp 2 (fun i : M => f i) : EuclideanSpace ℝ M)
    (WithLp.toLp 2 (fun i : M => g i))
  rw [nm, nm, ← WithLp.toLp_sub] at h
  have e : ((fun i : M => f i) - fun i : M => g i) = fun i : M => (fun j => f j - g j) i := rfl
  rw [e] at h
  exact h.trans (add_le_add le_rfl (nm fun j => f j - g j).le)

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sqrt_leastCost_le (P : Finset (Sym2 V) → Prop) (f g : Sym2 V → ℝ) {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ M, Real.sqrt (∑ e ∈ M, (f e - g e) ^ 2) ≤ K) :
    Real.sqrt (leastCost P fun e => f e ^ 2)
      ≤ Real.sqrt (leastCost P fun e => g e ^ 2) + K := by
  classical
  by_cases ne : ({M | P M} : Finset (Finset (Sym2 V))).Nonempty
  · obtain ⟨M, mM, e⟩ := exists_mem_eq_inf' ne fun M => ∑ e ∈ M, g e ^ 2
    have eg : leastCost P (fun e => g e ^ 2) = ∑ e ∈ M, g e ^ 2 := by
      unfold leastCost
      rw [dif_pos ne]
      exact e
    have le : leastCost P (fun e => f e ^ 2) ≤ ∑ e ∈ M, f e ^ 2 :=
      leastCost_le (by simpa using mM)
    rw [eg]
    exact (Real.sqrt_le_sqrt le).trans ((sqrt_sum_le M f g).trans (add_le_add le_rfl (h M)))
  · unfold leastCost
    rw [dif_neg ne, dif_neg ne]
    linarith

theorem concentrationStep : ConcentrationStep := by
  intro limit gauss ρ μ hρ hμ ε hε
  obtain ⟨c, c0, hg⟩ := gauss
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  -- the law and its square root
  obtain ⟨ψ, law, mem, ψsq, ψlip⟩ : ∃ ψ : ℝ → ℝ, IsCostLaw 1 ρ ∧ MemLp id 1 ρ ∧
      (∀ u, 0 ≤ u → ψ u ^ 2 = gF ρ (u ^ 2)) ∧
      (∀ a b, 0 ≤ a → 0 ≤ b → |ψ a - ψ b| ≤ |a - b|) := by
    rcases hρ with rfl | rfl
    · exact ⟨id, isCostLaw_exp, memLp_exp, fun u _ => (gF_exp (sq_nonneg u)).symm,
        fun _ _ _ _ => le_rfl⟩
    · refine ⟨fun u => Real.sqrt (1 - Real.exp (-u ^ 2)), isCostLaw_unif, memLp_unif,
        fun u _ => ?_, fun a b a0 b0 => ?_⟩
      · rw [gF_unif (sq_nonneg u), Real.sq_sqrt]
        have : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      · rcases le_total a b with h | h
        · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h)]
          exact psi_lip a0 h
        · rw [abs_of_nonneg (sub_nonneg.2 h)]
          exact psi_lip b0 h
  have hprob := law.prob
  obtain ⟨βpos, lim, _⟩ := limit 1 1 ρ μ one_pos le_rfl ENNReal.one_ne_top law mem hμ
  set bt := beta 1 μ with hbt
  set sb := Real.sqrt bt with hsb
  have sb0 : 0 < sb := Real.sqrt_pos.2 βpos
  set δ := min 1 (ε / (2 * sb + 1)) with hδ
  have δ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  set c' := c * δ ^ 2 / 8 with hc'
  have c'0 : 0 < c' := by positivity
  refine ⟨c', c'0, ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ c' * 2 ^ n / n := by
    have h := (tendsto_pow_exp (k := 1) (c := Real.log 2) (e := 1) (Real.log_pos one_lt_two)
      one_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    filter_upwards [h.eventually_le_const (div_pos c'0 l2), eventually_ge_atTop 1] with n hn n1
    have x0 : (0:ℝ) < n := by exact_mod_cast n1
    simp only [Function.comp_apply, Real.rpow_one] at hn
    have e : Real.exp (-Real.log 2 * n) = ((2:ℝ) ^ n)⁻¹ := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
    rw [e, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) l2] at hn
    rwa [le_div_iff₀ x0, mul_comm]
  have small : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun z => scale 1 n * tourCost n z - bt) 1 (cubeCosts n ρ)
        ≤ ENNReal.ofReal (sb * (δ / 2)) :=
    ENNReal.tendsto_nhds_zero.1 lim _ (ENNReal.ofReal_pos.2 (mul_pos sb0 (half_pos δ0)))
  filter_upwards [large, small, eventually_ge_atTop 1] with n hl hs n1
  have x0 : (0:ℝ) < n := by exact_mod_cast n1
  -- the Gaussian side
  set κ := Sym2 (Cube n) ⊕ Sym2 (Cube n)
  set ν := Measure.pi fun _ : κ => gaussianReal 0 1 with hν
  set Tm : (κ → ℝ) → Sym2 (Cube n) → ℝ := fun x e => gF ρ (Ymap x e) with hTm
  have gm : Measurable (gF ρ) := (gF_mono law).measurable
  have mpT : MeasurePreserving Tm ν (cubeCosts n ρ) := by
    have h1 : MeasurePreserving (fun (y : Sym2 (Cube n) → ℝ) e => gF ρ (y e)) (marks n)
        (cubeCosts n ρ) := measurePreserving_pi _ _ fun _ => ⟨gm, map_gF law⟩
    exact h1.comp mp_Ymap
  have Tmeas : Measurable (tourCost n) := measurable_leastCost _
  set H : (κ → ℝ) → ℝ := fun x => Real.sqrt (tourCost n (Tm x)) with hH
  set u : (κ → ℝ) → Sym2 (Cube n) → ℝ := fun x e => Real.sqrt (Ymap x e) with hu
  have Y0 : ∀ (v : κ → ℝ) e, 0 ≤ Ymap v e := fun v e => by unfold Ymap; positivity
  have eT : ∀ x, Tm x = fun e => ψ (u x e) ^ 2 := by
    intro x
    funext e
    rw [ψsq _ (Real.sqrt_nonneg _)]
    simp only [hTm, hu, Real.sq_sqrt (Y0 x e)]
  have half : ∀ x y : κ → ℝ, H x ≤ H y + Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    simp only [hH, eT]
    refine sqrt_leastCost_le _ _ _ (Real.sqrt_nonneg _) fun M => Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    refine le_trans (sum_le_sum fun e _ => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ M)
      fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 := ψlip (u x e) (u y e) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : |u x e - u y e|
        ≤ Real.sqrt ((x (.inl e) - y (.inl e)) ^ 2 + (x (.inr e) - y (.inr e)) ^ 2) :=
      abs_norm_sub_le _ _ _ _
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at h3
  have Hlip : ∀ x y, |H x - H y| ≤ 1 * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    have h1 := half x y
    have h2 := half y x
    have e : ∑ i, (y i - x i) ^ 2 = ∑ i, (x i - y i) ^ 2 :=
      sum_congr rfl fun _ _ => by ring
    rw [e] at h2
    rw [one_mul, abs_le]
    constructor <;> linarith
  obtain ⟨Hint, up⟩ := hg κ H 1 one_pos Hlip
  obtain ⟨_, down⟩ := hg κ (fun x => -H x) 1 one_pos (fun x y => by
    rw [neg_sub_neg, abs_sub_comm]; exact Hlip x y)
  set m := ∫ y, H y ∂ν with hm
  set a := Real.sqrt ((n:ℝ) / 2 ^ n) with ha
  have a0 : 0 < a := Real.sqrt_pos.2 (div_pos x0 (by positivity))
  have a2 : a ^ 2 = (n:ℝ) / 2 ^ n := Real.sq_sqrt (by positivity)
  have sc : scale 1 n = (n:ℝ) / 2 ^ n := by
    unfold scale; rw [div_one, Real.rpow_one]
  have T0 : ∀ x, 0 ≤ tourCost n (Tm x) := fun x => leastCost_nonneg fun e => gF_nonneg _
  have X : ∀ x, scale 1 n * tourCost n (Tm x) = (a * H x) ^ 2 := by
    intro x
    rw [sc, mul_pow, a2]
    simp only [hH, Real.sq_sqrt (T0 x)]
  -- the mean
  set f : (Sym2 (Cube n) → ℝ) → ℝ := fun z => scale 1 n * tourCost n z - bt with hf
  have fm : Measurable f := (Tmeas.const_mul _).sub_const _
  have hs' : eLpNorm (f ∘ Tm) 1 ν ≤ ENNReal.ofReal (sb * (δ / 2)) := by
    rw [eLpNorm_comp_measurePreserving fm.aestronglyMeasurable mpT]; exact hs
  have fint : Integrable (f ∘ Tm) ν :=
    memLp_one_iff_integrable.1 (lt_of_le_of_lt hs' ENNReal.ofReal_lt_top)
  have L1 : ∫ x, |(f ∘ Tm) x| ∂ν ≤ sb * (δ / 2) := by
    have h := hs'
    rw [eLpNorm_one_eq_lintegral_enorm fint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm fint] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos sb0 (half_pos δ0)).le).1 h
  have pt : ∀ x, |a * H x - sb| ≤ |(f ∘ Tm) x| / sb := by
    intro x
    have h0 : 0 ≤ a * H x := mul_nonneg a0.le (Real.sqrt_nonneg _)
    have e : (f ∘ Tm) x = (a * H x - sb) * (a * H x + sb) := by
      have : sb ^ 2 = bt := Real.sq_sqrt βpos.le
      simp only [hf, Function.comp_apply]
      rw [X, ← this]; ring
    rw [le_div_iff₀ sb0, e, abs_mul, abs_of_nonneg (show 0 ≤ a * H x + sb by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have mean : |a * m - sb| ≤ δ / 2 := by
    have i1 : Integrable (fun x => a * H x - sb) ν := (Hint.const_mul a).sub (integrable_const _)
    have e : ∫ x, (a * H x - sb) ∂ν = a * m - sb := by
      rw [integral_sub (Hint.const_mul a) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    rw [← e]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono i1.abs (fint.abs.div_const sb) pt).trans ?_
    rw [integral_div, div_le_iff₀ sb0, mul_comm]
    exact L1
  -- the tails
  set t := δ / (2 * a) with ht
  have t0 : 0 ≤ t := by positivity
  set S := {z | ε < |(n : ℝ) / 2 ^ n * tourCost n z - bt|} with hS
  have Sm : MeasurableSet S :=
    measurableSet_lt measurable_const (by
      have := ((Tmeas.const_mul ((n : ℝ) / 2 ^ n)).sub_const bt).norm
      simpa only [Real.norm_eq_abs] using this)
  have sub : Tm ⁻¹' S ⊆ {x | t ≤ H x - m} ∪ {x | t ≤ -H x - ∫ y, -H y ∂ν} := by
    intro x hx
    have h1 : ε < |(a * H x) ^ 2 - sb ^ 2| := by
      have : sb ^ 2 = bt := Real.sq_sqrt βpos.le
      rw [this, ← X, sc]; exact hx
    have h2 : δ < |a * H x - sb| := by
      by_contra h
      rw [not_lt] at h
      have h0 : 0 ≤ a * H x := mul_nonneg a0.le (Real.sqrt_nonneg _)
      have d1 : δ ≤ 1 := min_le_left _ _
      have d2 : δ * (2 * sb + 1) ≤ ε := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      have h3 : |a * H x + sb| ≤ 2 * sb + 1 := by
        rw [abs_of_nonneg (show 0 ≤ a * H x + sb by linarith)]
        have := (abs_le.1 h).2
        linarith
      have h4 : |(a * H x) ^ 2 - sb ^ 2| ≤ δ * (2 * sb + 1) := by
        rw [sq_sub_sq, abs_mul, mul_comm]
        exact mul_le_mul h h3 (abs_nonneg _) δ0.le
      linarith
    have h3 : δ / 2 ≤ a * |H x - m| := by
      have e : a * H x - sb = a * (H x - m) + (a * m - sb) := by ring
      have := abs_add_le (a * (H x - m)) (a * m - sb)
      rw [← e, abs_mul, abs_of_pos a0] at this
      linarith
    have h4 : t ≤ |H x - m| := by
      rw [ht, div_le_iff₀ (by positivity)]
      linarith
    rcases le_abs.1 h4 with h | h
    · exact Or.inl h
    · refine Or.inr (show t ≤ -H x - ∫ y, -H y ∂ν from ?_)
      rw [integral_neg, ← hm]; linarith
  have tail : (cubeCosts n ρ).real S ≤ 2 * Real.exp (-c * t ^ 2) := by
    rw [← mpT.measureReal_preimage Sm.nullMeasurableSet]
    have h1 := up t t0
    have h2 := down t t0
    rw [one_pow, div_one] at h1 h2
    have := (measureReal_mono (μ := ν) sub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    linarith
  refine tail.trans ?_
  have e : c * t ^ 2 = 2 * (c' * 2 ^ n / n) := by
    rw [ht, hc', div_pow, mul_pow, a2]
    field_simp
    ring
  have e2 : -c * t ^ 2 = -(c' * 2 ^ n / n) + -(c' * 2 ^ n / n) := by
    rw [neg_mul, e]; ring
  have e3 : -c' * 2 ^ n / (n:ℝ) = -(c' * 2 ^ n / n) := by ring
  rw [e2, e3, Real.exp_add]
  have h1 : Real.exp (-(c' * 2 ^ n / n)) ≤ 1 / 2 := by
    have := Real.exp_le_exp.2 (neg_le_neg hl)
    rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, inv_eq_one_div] at this
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(c' * 2 ^ n / n))).le
  linarith

end Join
end HyperTours
