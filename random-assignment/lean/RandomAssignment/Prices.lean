module

public import RandomAssignment.Net
public import RandomAssignment.Centres

/-!
# Bounds for the optimal prices (Lemmas 3.4, 3.6 and Proposition 3.1)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal

namespace RandomAssignment

variable {n : ℕ}

/-! ## The costs of the edges of `E` -/

/-- Numbering of the edges. -/
noncomputable def edgeAt (E : Finset (Fin n × Fin n)) (k : Fin E.card) : Fin n × Fin n :=
  (E.equivFin.symm k).1

lemma edgeAt_injective (E : Finset (Fin n × Fin n)) : Function.Injective (edgeAt E) :=
  Subtype.val_injective.comp E.equivFin.symm.injective

lemma sum_edgeAt (E : Finset (Fin n × Fin n)) (g : Fin n × Fin n → ℝ) :
    ∑ k, g (edgeAt E k) = ∑ e ∈ E, g e := by
  unfold edgeAt
  rw [E.equivFin.symm.sum_comp fun x : E => g x.1, sum_coe_sort]

lemma measurePreserving_edges (E : Finset (Fin n × Fin n)) :
    MeasurePreserving (fun (w : Fin n × Fin n → ℝ) k => w (edgeAt E k)) (costLaw n)
      (expPi E.card 1) := by
  classical
  have hm : Measurable fun (w : Fin n × Fin n → ℝ) k => w (edgeAt E k) := by fun_prop
  refine ⟨hm, ?_⟩
  unfold expPi
  refine (Measure.pi_eq (μ := fun _ : Fin E.card => expMeasure 1) fun s hs => ?_).symm
  set t : Fin n × Fin n → Set ℝ := fun e =>
    if h : ∃ k, edgeAt E k = e then s h.choose else Set.univ with ht
  have htk : ∀ k, t (edgeAt E k) = s k := by
    intro k
    have h : ∃ k', edgeAt E k' = edgeAt E k := ⟨k, rfl⟩
    simp only [ht, dif_pos h]
    exact congrArg s (edgeAt_injective E h.choose_spec)
  have hpre : (fun (w : Fin n × Fin n → ℝ) k => w (edgeAt E k)) ⁻¹' Set.pi Set.univ s
      = Set.pi Set.univ t := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h e
      by_cases he : ∃ k, edgeAt E k = e
      · obtain ⟨k, rfl⟩ := he
        rw [htk]; exact h k
      · simp only [ht, dif_neg he, Set.mem_univ]
    · intro h k
      rw [← htk]; exact h _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre]
  unfold costLaw
  rw [Measure.pi_pi]
  refine (prod_subset (subset_univ (Finset.univ.image (edgeAt E))) fun e _ he => ?_).symm.trans ?_
  · have : ¬ ∃ k, edgeAt E k = e := fun ⟨k, hk⟩ => he (mem_image.2 ⟨k, mem_univ _, hk⟩)
    simp only [ht, dif_neg this, measure_univ]
  · rw [prod_image fun a _ b _ h => edgeAt_injective E h]
    exact prod_congr rfl fun k _ => by rw [htk]

/-- The scaled price differences on the edges. -/
noncomputable def gvec (d : ℕ) (E : Finset (Fin n × Fin n)) (h : V n → ℝ) :
    Fin E.card → ℝ := fun k => grad h (edgeAt E k) / d

lemma sum_abs_gvec (d : ℕ) (E : Finset (Fin n × Fin n)) (h : V n → ℝ) :
    ∑ k, |gvec d E h k| = esum d E (fun e => |grad h e|) := by
  unfold esum gvec
  rw [sum_div, ← sum_edgeAt E fun e => |grad h e| / d]
  exact sum_congr rfl fun k _ => by rw [abs_div, Nat.abs_cast]

lemma sum_max_gvec {d : ℕ} (hd : 0 < d) (E : Finset (Fin n × Fin n)) (h : V n → ℝ) :
    ∑ k, max (gvec d E h k) 0 = esum d E (fun e => max (grad h e) 0) := by
  unfold esum gvec
  rw [sum_div, ← sum_edgeAt E fun e => max (grad h e) 0 / d]
  refine sum_congr rfl fun k _ => ?_
  rw [← max_div_div_right (Nat.cast_nonneg d), zero_div]

lemma sum_gvec {d : ℕ} (hd : 0 < d) {E : Finset (Fin n × Fin n)} (hE : IsRegular d E)
    (h : V n → ℝ) : ∑ k, gvec d E h k = Jd h := by
  rw [← esum_grad hd hE h]
  unfold esum gvec
  rw [sum_div, ← sum_edgeAt E fun e => grad h e / d]

/-- `‖∇h‖ ≤ 2 P(∇h)` when `J(h) ≥ 0`. -/
lemma norm_le_two_mass {d : ℕ} (hd : 0 < d) {E : Finset (Fin n × Fin n)} (hE : IsRegular d E)
    (h : V n → ℝ) (hJ : 0 ≤ Jd h) :
    esum d E (fun e => |grad h e|) ≤ 2 * esum d E (fun e => max (grad h e) 0) := by
  rw [← sum_abs_gvec, ← sum_max_gvec hd]
  rw [← sum_gvec hd hE] at hJ
  have : ∀ k, |gvec d E h k| = 2 * max (gvec d E h k) 0 - gvec d E h k := by
    intro k
    rcases le_total (gvec d E h k) 0 with h' | h'
    · rw [abs_of_nonpos h', max_eq_right h']; ring
    · rw [abs_of_nonneg h', max_eq_left h']; ring
  rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum]
  linarith

/-- Transfer of a bound for `Exp(1)` vectors to the costs. -/
lemma costLaw_le_of_edges {E : Finset (Fin n × Fin n)} {A : Set (Fin n × Fin n → ℝ)}
    {B : Set (Fin E.card → ℝ)}
    (hAB : ∀ᵐ w ∂costLaw n, w ∈ A → (fun k => w (edgeAt E k)) ∈ B) :
    (costLaw n).real A ≤ (expPi E.card 1).real B := by
  have := isProbabilityMeasure_expPi E.card (show (0:ℝ) < 1 by norm_num)
  have hmp := measurePreserving_edges E
  have h1 : costLaw n A ≤ expPi E.card 1 B := by
    refine (measure_mono_ae (t := (fun w k => w (edgeAt E k)) ⁻¹' toMeasurable (expPi E.card 1) B)
      ?_).trans ?_
    · filter_upwards [hAB] with w hw hwA
      exact subset_toMeasurable _ _ (hw hwA)
    · rw [hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
        measure_toMeasurable]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h1

/-! ## Lemma 3.4: large total positive part is very unlikely -/

/-- The constant of Lemma 3.4. -/
noncomputable def B0 : ℝ := 16 * Real.log 66

lemma B0_pos : 0 < B0 := mul_pos (by norm_num) (Real.log_pos (by norm_num))

lemma expBound {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) {E : Finset (Fin n × Fin n)}
    (hE : IsRegular d E) {u : ℝ} (hu : B0 ≤ u) :
    (costLaw n).real {w | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧ 0 ≤ Jd h ∧
        u * n ≤ esum d E (fun e => max (grad h e) 0)} ≤ rexp (-(u / 8) * n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast hd.trans_le hdn
  have hu0 : 0 < u := B0_pos.trans_le hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set L : (V n → ℝ) →ₗ[ℝ] (Fin E.card → ℝ) :=
    { toFun := gvec d E
      map_add' := fun a b => by
        funext k; simp only [gvec, grad, Pi.add_apply]; ring
      map_smul' := fun c a => by
        funext k; simp only [gvec, grad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  set S := LinearMap.range L with hS
  have hrank : Module.finrank ℝ S ≤ 2 * n := by
    refine (LinearMap.finrank_range_le L).trans_eq ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul]
  have h1 := net_bound (N := E.card) S 0 (R := 2 * u * n) (τ := u * n) (by positivity)
    (by positivity)
  refine (costLaw_le_of_edges (E := E) ?_).trans (h1.trans ?_)
  · filter_upwards [ae_nonneg_cost n] with w hw
    rintro ⟨h, hfeas, hJ, hm⟩
    set P := esum d E (fun e => max (grad h e) 0) with hP
    have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hm
    set t := u * n / P with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hP0).2 hm
    have hgv : gvec d E (t • h) = t • gvec d E h := L.map_smul t h
    have hsum : ∑ k, max (gvec d E (t • h) k) 0 = u * n := by
      have : ∀ k, max (gvec d E (t • h) k) 0 = t * max (gvec d E h k) 0 := by
        intro k
        rw [hgv, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht0, mul_zero]
      rw [sum_congr rfl fun k _ => this k, ← mul_sum, sum_max_gvec hd, ← hP, ht,
        div_mul_cancel₀ _ hP0.ne']
    refine ⟨gvec d E (t • h), ?_, ?_, ?_, hsum.ge⟩
    · rw [sub_zero]; exact ⟨t • h, rfl⟩
    · rw [sum_abs_gvec]
      have hJ' : 0 ≤ Jd (t • h) := by
        rw [← sum_gvec hd hE, hgv]
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_gvec hd hE]
        exact mul_nonneg ht0 hJ
      refine (norm_le_two_mass hd hE _ hJ').trans_eq ?_
      rw [← sum_max_gvec hd, hsum]; ring
    · intro k
      change grad (t • h) (edgeAt E k) / d ≤ w (edgeAt E k)
      have hmem : edgeAt E k ∈ E := (E.equivFin.symm k).2
      have h2 := hfeas _ hmem
      have h3 : grad (t • h) (edgeAt E k) = t * grad h (edgeAt E k) := by
        simp only [grad, Pi.smul_apply, smul_eq_mul]; ring
      rw [h3, div_le_iff₀ hd']
      refine (mul_le_mul_of_nonneg_left h2 ht0).trans ?_
      have h4 := mul_le_of_le_one_left (mul_nonneg hd'.le (hw (edgeAt E k))) ht1
      linarith
  · have h66 : 2 * (1 + 16 * (2 * u * n) / (u * n)) = 66 := by
      field_simp; ring
    rw [h66]
    have h2 : (66:ℝ) ^ Module.finrank ℝ S ≤ rexp (u / 8 * n) := by
      refine (pow_le_pow_right₀ (by norm_num) hrank).trans ?_
      have h3 : (66:ℝ) ^ (2 * n) = rexp ((2 * n : ℕ) * Real.log 66) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h3]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_le_mul_of_nonneg_right hu hn.le
      unfold B0 at h4
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring

/-! ## Moments -/

lemma moments_of_duality (hdual : DualityStatement) : MomentStatement := by
  intro q
  have hB := B0_pos
  set a : ℕ → ℝ := fun j => (B0 + j + 1) ^ q * rexp (-((B0 + j) / 8)) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have hsum : Summable a := by
    set K := ⌈B0 + 1⌉₊ with hK
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul q (r := 1/8) (by norm_num)
    have h2 := ((summable_nat_add_iff K).2 h1).mul_left (rexp (K / 8))
    refine Summable.of_nonneg_of_le ha0 (fun j => ?_) h2
    have h3 : B0 + j + 1 ≤ ((j + K : ℕ) : ℝ) := by
      have := Nat.le_ceil (B0 + 1)
      rw [← hK] at this
      push_cast; linarith
    have h4 : rexp (-((B0 + j) / 8))
        ≤ rexp (K / 8) * rexp (-(1/8) * ((j + K : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast; linarith
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h3 q) h4 (Real.exp_pos _).le
      (by positivity)).trans_eq ?_
    ring
  refine ⟨B0 ^ q + ∑' j, a j, fun n d E hd hdn hE => ?_⟩
  have hn : 0 < n := hd.trans_le hdn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  set X : (Fin n × Fin n → ℝ) → ℝ := fun w => (d:ℝ) * minCost E w / n with hX
  have hXm : Measurable X := ((measurable_minCost E).const_mul _).div_const _
  have hX0 : ∀ᵐ w ∂costLaw n, 0 ≤ X w := by
    filter_upwards [ae_nonneg_cost n] with w hw
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (minCost_nonneg E hw)) hnr.le
  -- tail of `X`
  have htail : ∀ j : ℕ, costLaw n {w | B0 + j ≤ X w}
      ≤ ENNReal.ofReal (rexp (-((B0 + j) / 8))) := by
    intro j
    set u : ℝ := B0 + j with hu
    have huB : B0 ≤ u := by rw [hu]; exact le_add_of_nonneg_right (Nat.cast_nonneg j)
    have hu0 : 0 < u := hB.trans_le huB
    have h1 := expBound hd hdn hE huB
    have h2 : (costLaw n).real {w | u ≤ X w} ≤ rexp (-(u / 8) * n) := by
      refine le_trans ?_ h1
      refine measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)
      obtain ⟨h, hfeas, hJ⟩ := hdual n d E w hd hE
      have h3 : u * n ≤ (d:ℝ) * minCost E w := (le_div_iff₀ hnr).1 hw
      refine ⟨h, hfeas, hJ ▸ le_trans (by positivity) h3, ?_⟩
      refine h3.trans ?_
      rw [← hJ, ← esum_grad hd hE h]
      exact div_le_div_of_nonneg_right (sum_le_sum fun e _ => le_max_left _ _) (Nat.cast_nonneg d)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h2.trans (Real.exp_le_exp.2 ?_))
    have h4 : u / 8 * 1 ≤ u / 8 * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
    linarith
  have hpt : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (x ^ q) ≤ ENNReal.ofReal (B0 ^ q)
      + ∑' j : ℕ, (Set.Ici (B0 + j)).indicator
          (fun _ => ENNReal.ofReal ((B0 + j + 1) ^ q)) x := by
    intro x hx
    rcases lt_or_ge x B0 with h | h
    · exact le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx h.le q))
        zero_le
    · set j := ⌊x - B0⌋₊ with hj
      have h1 : (j:ℝ) ≤ x - B0 := Nat.floor_le (by linarith)
      have h2 : x - B0 < j + 1 := Nat.lt_floor_add_one _
      have h3 : x ∈ Set.Ici (B0 + j) := by simp only [Set.mem_Ici]; linarith
      refine le_add_of_nonneg_of_le zero_le (le_trans ?_ (ENNReal.le_tsum j))
      rw [Set.indicator_of_mem h3]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx (by linarith) q)
  have hlint : ∫⁻ w, ENNReal.ofReal (X w ^ q) ∂costLaw n
      ≤ ENNReal.ofReal (B0 ^ q + ∑' j, a j) := by
    have hmeas : ∀ j : ℕ, Measurable fun w => (Set.Ici (B0 + j)).indicator
        (fun _ => ENNReal.ofReal ((B0 + j + 1) ^ q)) (X w) := fun j =>
      (measurable_const.indicator measurableSet_Ici).comp hXm
    refine (lintegral_mono_ae (hX0.mono fun w hw => hpt _ hw)).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun j => (hmeas j).aemeasurable,
      ENNReal.ofReal_add (by positivity) (tsum_nonneg ha0), ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun j => ?_)
    have h1 : (fun w => (Set.Ici (B0 + j)).indicator
        (fun _ => ENNReal.ofReal ((B0 + j + 1) ^ q)) (X w))
        = {w | B0 + j ≤ X w}.indicator fun _ => ENNReal.ofReal ((B0 + j + 1) ^ q) := by
      funext w; rfl
    rw [h1, lintegral_indicator_const (measurableSet_le measurable_const hXm), ha,
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl (htail j)
  rw [integral_eq_lintegral_of_nonneg_ae (hX0.mono fun w hw => pow_nonneg hw q)
    (hXm.pow_const q).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) (tsum_nonneg ha0)) hlint

/-! ## Lemma 3.6: large price differences -/

/-- Counting integer vectors with small `ℓ¹` norm. -/
lemma sum_geom_Icc (r : ℝ) (hr : r < 1) (hr0 : 0 ≤ r) (K : ℕ) :
    ∑ z ∈ Finset.Icc (-(K:ℤ)) K, r ^ z.natAbs ≤ (1 + r) / (1 - r) := by
  have key : (1 - r) * ∑ z ∈ Finset.Icc (-(K:ℤ)) K, r ^ z.natAbs = 1 + r - 2 * r ^ (K+1) := by
    induction K with
    | zero => simp; ring
    | succ K ih =>
      have h1 : Finset.Icc (-((K+1 : ℕ):ℤ)) ((K+1 : ℕ):ℤ)
          = insert (-((K+1 : ℕ):ℤ)) (insert (((K+1 : ℕ)):ℤ) (Finset.Icc (-(K:ℤ)) K)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast; omega
      have h2 : (-((K+1 : ℕ):ℤ)) ∉ insert (((K+1 : ℕ)):ℤ) (Finset.Icc (-(K:ℤ)) K) := by
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast; omega
      have h3 : (((K+1 : ℕ)):ℤ) ∉ Finset.Icc (-(K:ℤ)) K := by
        simp only [Finset.mem_Icc]
        push_cast; omega
      rw [h1, sum_insert h2, sum_insert h3, Int.natAbs_neg, Int.natAbs_natCast, mul_add, mul_add,
        ih]
      ring
  rw [le_div_iff₀ (by linarith), mul_comm, key]
  linarith [pow_nonneg hr0 (K+1)]

lemma card_small_vectors {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr : r < 1)
    (hr0 : 0 < r) (K : ℕ) (t : ℝ) (ht : r = rexp (-t)) (M : ℝ) :
    (((Fintype.piFinset fun _ : ι => Finset.Icc (-(K:ℤ)) K).filter
        fun ν => ∑ i, ((ν i).natAbs : ℝ) ≤ M).card : ℝ)
      ≤ rexp (t * M) * ((1 + r) / (1 - r)) ^ Fintype.card ι := by
  have ht0 : 0 ≤ t := by
    have := hr.le
    rw [ht, Real.exp_le_one_iff] at this
    linarith
  set box := Fintype.piFinset fun _ : ι => Finset.Icc (-(K:ℤ)) K
  have h1 : ∀ ν ∈ box.filter (fun ν => ∑ i, ((ν i).natAbs : ℝ) ≤ M),
      (1:ℝ) ≤ rexp (t * M) * ∏ i, r ^ (ν i).natAbs := by
    intro ν hν
    have h2 := (mem_filter.1 hν).2
    have h3 : ∏ i, r ^ (ν i).natAbs = rexp (-(t * ∑ i, ((ν i).natAbs : ℝ))) := by
      rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun i _ => ?_
      rw [ht, ← Real.exp_nat_mul]; congr 1; ring
    rw [h3, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have := mul_le_mul_of_nonneg_left h2 ht0
    linarith
  have h4 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ box) fun ν _ _ =>
    prod_nonneg fun i _ => pow_nonneg hr0.le _).trans ?_
  rw [sum_prod_piFinset (Finset.Icc (-(K:ℤ)) K) fun _ (z : ℤ) => r ^ z.natAbs, prod_const,
    card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr0.le _)
    (sum_geom_Icc r hr hr0.le K) _

/-- Truncation towards zero. -/
noncomputable def trunc0 (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

lemma trunc0_spec (x : ℝ) : |x - trunc0 x| ≤ 1 ∧ ((trunc0 x).natAbs : ℝ) ≤ |x| := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  unfold trunc0
  split_ifs with h
  · have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.2 h
    rw [abs_of_nonneg h3, abs_of_nonneg h, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, h1⟩
  · have h0 : x < 0 := not_le.1 h
    have h1 := Int.le_ceil x
    have h2 := Int.ceil_lt_add_one x
    have h3 : (⌈x⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using h0.le)
    rw [abs_of_nonpos h3, abs_of_neg h0, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The prices for one fixed map to the centres. -/
lemma fixedMap {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) {E : Finset (Fin n × Fin n)}
    (hE : IsRegular d E) (cen : V n → V n) {u B r t H0 κ : ℝ} (hu : 0 < u) (hB : 0 < B)
    (hr0 : 0 < r) (hr1 : r < 1) (ht : r = rexp (-t)) (hH0 : 0 < H0)
    (hrho : Real.log ((1 + r) / (1 - r)) ≤ u / 32) (htH : t * (16 * B / H0) ≤ u / 16)
    (hκ : κ * Real.log (2 * (1 + 16 * (B + 4 * H0) / u)) ≤ u / 16)
    (hcen : ((Finset.univ.image cen).card : ℝ) ≤ κ * n) :
    (costLaw n).real {w | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧
        esum d E (fun e => |grad h e|) ≤ B * n ∧ ∑ v, |h v - h (cen v)| ≤ 16 * B * n ∧
        u * n < esum d E (fun e => max (grad h e - 4 * H0) 0)} ≤ rexp (-(u / 16) * n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast hd.trans_le hdn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  set M : ℝ := 16 * B * n / H0 with hM
  set K := ⌊M⌋₊
  set Nu := (Fintype.piFinset fun _ : V n => Finset.Icc (-(K:ℤ)) K).filter
    fun ν => ∑ i, ((ν i).natAbs : ℝ) ≤ M with hNu
  set I := Finset.univ.image cen with hI
  set cen' : V n → I := fun v => ⟨cen v, mem_image_of_mem _ (mem_univ v)⟩
  set L : (I → ℝ) →ₗ[ℝ] (Fin E.card → ℝ) :=
    { toFun := fun f => gvec d E (f ∘ cen')
      map_add' := fun a b => by
        funext k; simp only [gvec, grad, Pi.add_apply, Function.comp]; ring
      map_smul' := fun c a => by
        funext k
        simp only [gvec, grad, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Function.comp]; ring }
  set S := LinearMap.range L
  have hrank : (Module.finrank ℝ S : ℝ) ≤ κ * n := by
    refine le_trans (Nat.cast_le.2 (LinearMap.finrank_range_le L)) ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hcen
  set off : (V n → ℤ) → (Fin E.card → ℝ) := fun ν k =>
    (H0 * ν (.inl (edgeAt E k).1) - H0 * ν (.inr (edgeAt E k).2) - 2 * H0) / d
  set R : ℝ := (B + 4 * H0) * n with hR
  set bad : (V n → ℤ) → Set (Fin E.card → ℝ) := fun ν => {w | ∃ g : Fin E.card → ℝ,
    g - off ν ∈ S ∧ ∑ k, |g k| ≤ R ∧ g ≤ w ∧ u * n ≤ ∑ k, max (g k) 0}
  have := isProbabilityMeasure_expPi E.card (show (0:ℝ) < 1 by norm_num)
  have hsub : (costLaw n).real {w | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧
        esum d E (fun e => |grad h e|) ≤ B * n ∧ ∑ v, |h v - h (cen v)| ≤ 16 * B * n ∧
        u * n < esum d E (fun e => max (grad h e - 4 * H0) 0)}
      ≤ (expPi E.card 1).real (⋃ ν ∈ Nu, bad ν) := by
    refine costLaw_le_of_edges (E := E) (ae_of_all _ fun w => ?_)
    rintro ⟨h, hfeas, hnorm, hmove, htail⟩
    set ν : V n → ℤ := fun v => trunc0 ((h v - h (cen v)) / H0) with hν
    have hclose : ∀ v, |h v - (h (cen v) + H0 * ν v)| ≤ H0 := by
      intro v
      have h1 := (trunc0_spec ((h v - h (cen v)) / H0)).1
      have h2 : h v - (h (cen v) + H0 * ν v)
          = H0 * ((h v - h (cen v)) / H0 - ν v) := by
        field_simp; ring
      rw [h2, abs_mul, abs_of_pos hH0]
      exact (mul_le_mul_of_nonneg_left h1 hH0.le).trans_eq (mul_one _)
    have hsize : ∑ v, ((ν v).natAbs : ℝ) ≤ M := by
      have h1 : ∀ v, ((ν v).natAbs : ℝ) ≤ |h v - h (cen v)| / H0 := by
        intro v
        refine (trunc0_spec _).2.trans_eq ?_
        rw [abs_div, abs_of_pos hH0]
      refine (sum_le_sum fun v _ => h1 v).trans ?_
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hmove hH0.le
    have hνNu : ν ∈ Nu := by
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun v => ?_, hsize⟩
      have h1 : (ν v).natAbs ≤ K := by
        refine Nat.le_floor (le_trans ?_ hsize)
        exact single_le_sum (f := fun v => ((ν v).natAbs : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (mem_univ v)
      rw [Finset.mem_Icc]
      omega
    set g : Fin E.card → ℝ := L (fun x => h x.1) + off ν with hg
    have hgk : ∀ k, g k = (grad (fun v => h (cen v) + H0 * ν v) (edgeAt E k) - 2 * H0) / d := by
      intro k
      change (h (cen (.inl (edgeAt E k).1)) - h (cen (.inr (edgeAt E k).2))) / d
        + (H0 * ν (.inl (edgeAt E k).1) - H0 * ν (.inr (edgeAt E k).2) - 2 * H0) / d = _
      rw [← add_div]; simp only [grad]; ring_nf
    have hbounds : ∀ k, (grad h (edgeAt E k) - 4 * H0) / d ≤ g k ∧
        g k ≤ grad h (edgeAt E k) / d := by
      intro k
      rw [hgk]
      have h1 := abs_le.1 (hclose (.inl (edgeAt E k).1))
      have h2 := abs_le.1 (hclose (.inr (edgeAt E k).2))
      constructor <;> refine div_le_div_of_nonneg_right ?_ hd'.le <;>
        simp only [grad] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine mem_iUnion₂.2 ⟨ν, hνNu, g, ?_, ?_, ?_, ?_⟩
    · rw [hg, add_sub_cancel_right]; exact ⟨_, rfl⟩
    · have h1 : ∀ k, |g k| ≤ |gvec d E h k| + 4 * H0 / d := by
        intro k
        obtain ⟨hlo, hhi⟩ := hbounds k
        have h2 : (grad h (edgeAt E k) - 4 * H0) / d = gvec d E h k - 4 * H0 / d := sub_div _ _ _
        rw [h2] at hlo
        have h3 : 0 ≤ 4 * H0 / d := by positivity
        change g k ≤ gvec d E h k at hhi
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (gvec d E h k)]
        · linarith [le_abs_self (gvec d E h k)]
      refine (sum_le_sum fun k _ => h1 k).trans ?_
      rw [sum_add_distrib, sum_abs_gvec, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4 : (E.card : ℝ) * (4 * H0 / d) = 4 * H0 * n := by
        have h5 := sum_edges_left hE fun _ => (1:ℝ)
        rw [sum_const, nsmul_eq_mul, mul_one, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h5
        rw [h5]; field_simp
      rw [h4, hR, add_mul]
      linarith
    · intro k
      refine (hbounds k).2.trans ?_
      rw [div_le_iff₀ hd']
      have := hfeas (edgeAt E k) (E.equivFin.symm k).2
      linarith
    · refine htail.le.trans ?_
      unfold esum
      rw [sum_div, ← sum_edgeAt E fun e => max (grad h e - 4 * H0) 0 / d]
      refine sum_le_sum fun k _ => ?_
      rw [← max_div_div_right hd'.le, zero_div]
      exact max_le_max (hbounds k).1 le_rfl
  refine hsub.trans ?_
  have hbad : ∀ ν, (expPi E.card 1).real (bad ν)
      ≤ rexp (u / 16 * n) * rexp (-(u * n) / 4) := by
    intro ν
    refine (net_bound S (off ν) (R := R) (τ := u * n) (by positivity) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : 2 * (1 + 16 * R / (u * n)) = 2 * (1 + 16 * (B + 4 * H0) / u) := by
      rw [hR]; field_simp
    rw [h1]
    set b := 2 * (1 + 16 * (B + 4 * H0) / u) with hb
    have hb1 : 1 ≤ b := by
      have : 0 ≤ 16 * (B + 4 * H0) / u := by positivity
      rw [hb]; linarith
    have h2 : b ^ Module.finrank ℝ S = rexp (Module.finrank ℝ S * Real.log b) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [h2]
    refine Real.exp_le_exp.2 ?_
    refine (mul_le_mul_of_nonneg_right hrank (Real.log_nonneg hb1)).trans ?_
    have := mul_le_mul_of_nonneg_right hκ hn.le
    linarith
  have hcount : (Nu.card : ℝ) ≤ rexp (u / 16 * n) * rexp (u / 16 * n) := by
    refine (card_small_vectors (ι := V n) r hr1 hr0 K t ht M).trans ?_
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ ?_ (Real.exp_pos _).le
    · have h1 : t * M = t * (16 * B / H0) * n := by rw [hM]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right htH hn.le
    · have hρ : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
      have h2 : ((1 + r) / (1 - r)) ^ Fintype.card (V n)
          = rexp ((Fintype.card (V n) : ℕ) * Real.log ((1 + r) / (1 - r))) := by
        rw [Real.exp_nat_mul, Real.exp_log hρ]
      rw [h2, Fintype.card_sum, Fintype.card_fin]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hrho (show (0:ℝ) ≤ ((n + n : ℕ) : ℝ) from Nat.cast_nonneg _)
      push_cast at this ⊢
      linarith
    · exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  calc (expPi E.card 1).real (⋃ ν ∈ Nu, bad ν)
      ≤ ∑ ν ∈ Nu, (expPi E.card 1).real (bad ν) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ν ∈ Nu, rexp (u / 16 * n) * rexp (-(u * n) / 4) := sum_le_sum fun ν _ => hbad ν
    _ = Nu.card * (rexp (u / 16 * n) * rexp (-(u * n) / 4)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (rexp (u / 16 * n) * rexp (u / 16 * n)) * (rexp (u / 16 * n) * rexp (-(u * n) / 4)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = rexp (-(u / 16) * n) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## Averaging over a random map -/

/-- If every outcome of `S` belongs to the events `A t` for a set of `t` of probability at
least one half, then `μ S ≤ 2 max μ (A t)`. -/
lemma measure_le_of_random {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ι → ℝ) (hp : ∀ t, 0 ≤ p t) (good : Finset ι)
    (hgood : ∑ t ∈ good, p t ≤ 1) (A : ι → Set Ω) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∀ t ∈ good, μ.real (A t) ≤ ε) (S : Set Ω)
    (hS : ∀ w ∈ S, ∃ F : Finset ι, F ⊆ good ∧ 1 / 2 ≤ ∑ t ∈ F, p t ∧ ∀ t ∈ F, w ∈ A t) :
    μ.real S ≤ 2 * ε := by
  classical
  set Φ : Ω → ℝ := fun w => ∑ t ∈ good, p t * (toMeasurable μ (A t)).indicator 1 w with hΦ
  have hind : ∀ t, Integrable ((toMeasurable μ (A t)).indicator (1 : Ω → ℝ)) μ := fun t =>
    (integrable_const 1).indicator (measurableSet_toMeasurable _ _)
  have hΦi : Integrable Φ μ := integrable_finsetSum _ fun t _ => (hind t).const_mul _
  have hΦ0 : 0 ≤ᵐ[μ] Φ := ae_of_all _ fun w => sum_nonneg fun t _ =>
    mul_nonneg (hp t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hsub : S ⊆ {w | 1 / 2 ≤ Φ w} := by
    intro w hw
    obtain ⟨F, hF, hF2, hFA⟩ := hS w hw
    refine hF2.trans ((sum_le_sum fun t ht => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hF fun t _ _ =>
        mul_nonneg (hp t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
    rw [Set.indicator_of_mem (subset_toMeasurable _ _ (hFA t ht)), Pi.one_apply, mul_one]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hΦ0 hΦi (1/2)
  have hint : ∫ w, Φ w ∂μ ≤ ε := by
    rw [hΦ, integral_finsetSum _ fun t _ => (hind t).const_mul _]
    have h1 : ∀ t ∈ good, ∫ w, p t * (toMeasurable μ (A t)).indicator 1 w ∂μ ≤ p t * ε := by
      intro t ht
      rw [integral_const_mul, integral_indicator_one (measurableSet_toMeasurable _ _),
        measureReal_def, measure_toMeasurable, ← measureReal_def]
      exact mul_le_mul_of_nonneg_left (hA t ht) (hp t)
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left hε hgood
  have h2 := measureReal_mono (μ := μ) hsub (measure_ne_top _ _)
  linarith

/-- The mass of the random maps which have few centres and move the prices little. -/
lemma mass_good {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (hp : ∀ t, 0 ≤ p t)
    (h1 : ∑ t, p t = 1) (X Y : ι → ℝ) (hX : ∀ t, 0 ≤ X t) (hY : ∀ t, 0 ≤ Y t)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hEX : ∑ t, p t * X t ≤ a / 4) (hEY : ∑ t, p t * Y t ≤ b / 4) :
    1 / 2 ≤ ∑ t ∈ univ.filter (fun t => X t ≤ a ∧ Y t ≤ b), p t := by
  have markov : ∀ (Z : ι → ℝ), (∀ t, 0 ≤ Z t) → ∀ c : ℝ, 0 < c → ∑ t, p t * Z t ≤ c / 4 →
      ∑ t ∈ univ.filter (fun t => ¬ Z t ≤ c), p t ≤ 1 / 4 := by
    intro Z hZ c hc hE
    have h2 : (∑ t ∈ univ.filter (fun t => ¬ Z t ≤ c), p t) * c ≤ c / 4 := by
      refine le_trans ?_ hE
      rw [sum_mul]
      refine (sum_le_sum fun t ht => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => mul_nonneg (hp t) (hZ t))
      exact mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 ht).2).le (hp t)
    have h3 : c / 4 = 1 / 4 * c := by ring
    exact le_of_mul_le_mul_right (h2.trans_eq h3) hc
  have hX' := markov X hX a ha hEX
  have hY' := markov Y hY b hb hEY
  have h4 : ∑ t, p t ≤ ∑ t ∈ univ.filter (fun t => X t ≤ a ∧ Y t ≤ b), p t
      + ∑ t ∈ univ.filter (fun t => ¬ X t ≤ a), p t
      + ∑ t ∈ univ.filter (fun t => ¬ Y t ≤ b), p t := by
    simp only [sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have := hp t
    split_ifs <;> first | linarith | tauto
  linarith

/-- Proposition 3.1. -/
theorem prices : PriceStatement := by
  have hB0 := B0_pos
  refine ⟨2 * B0, by positivity, fun u hu => ?_⟩
  set B := 2 * B0 with hBdef
  have hB : 0 < B := by positivity
  set r : ℝ := min (u / 256) (1 / 2) with hrdef
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set t : ℝ := -Real.log r
  have ht : r = rexp (-t) := by simp [t, Real.exp_log hr0]
  have ht0 : 0 < t := neg_pos.2 (Real.log_neg hr0 hr1)
  have hrho : Real.log ((1 + r) / (1 - r)) ≤ u / 32 := by
    have h1 : 0 < 1 - r := by linarith
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)).trans ?_
    have h2 : (1 + r) / (1 - r) - 1 = 2 * r / (1 - r) := by
      field_simp; ring
    have h3 : 2 * r / (1 - r) ≤ 4 * r := by
      rw [div_le_iff₀ h1]
      have h4 := min_le_right (u / 256) (1 / 2 : ℝ)
      rw [← hrdef] at h4
      nlinarith
    have h5 := min_le_left (u / 256) (1 / 2 : ℝ)
    rw [← hrdef] at h5
    linarith
  set H0 : ℝ := 256 * B * t / u with hH0def
  have hH0 : 0 < H0 := by positivity
  have htH : t * (16 * B / H0) ≤ u / 16 := by
    refine le_of_eq ?_
    rw [hH0def]; field_simp; ring
  set L := Real.log (2 * (1 + 16 * (B + 4 * H0) / u)) with hL
  have hL0 : 0 < L := by
    refine Real.log_pos ?_
    have : 0 ≤ 16 * (B + 4 * H0) / u := by positivity
    linarith
  set κ := u / (16 * L) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : κ * L ≤ u / 16 := by
    refine le_of_eq ?_
    rw [hκdef]; field_simp
  set c := min (u / 16) (B0 / 8) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set d₁ := ⌈(40 / κ) ^ 2⌉₊
  set d₂ := ⌈2 * Real.log 3 / c⌉₊
  refine ⟨4 * H0, c / 2, d₁ + d₂ + 1, by positivity, by positivity, fun n d E hd hdn hE => ?_⟩
  have hd0 : 0 < d := by omega
  have hn : 0 < n := hd0.trans_le hdn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  set P1 := {w : Fin n × Fin n → ℝ | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧ 0 ≤ Jd h ∧
    B0 * n ≤ esum d E (fun e => max (grad h e) 0)}
  set P2 := {w : Fin n × Fin n → ℝ | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧
    esum d E (fun e => |grad h e|) ≤ B * n ∧ u * n < esum d E (fun e => max (grad h e - 4 * H0) 0)}
  have hsub : {w | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧ 0 ≤ Jd h ∧
      (B * n < esum d E (fun e => |grad h e|) ∨
        u * n < esum d E (fun e => max (grad h e - 4 * H0) 0))} ⊆ P1 ∪ P2 := by
    rintro w ⟨h, hfeas, hJ, hor⟩
    rcases le_or_gt (esum d E (fun e => |grad h e|)) (B * n) with hle | hlt
    · rcases hor with h1 | h1
      · exact absurd h1 (not_lt.2 hle)
      · exact Or.inr ⟨h, hfeas, hle, h1⟩
    · refine Or.inl ⟨h, hfeas, hJ, ?_⟩
      have h1 := norm_le_two_mass hd0 hE h hJ
      rw [hBdef] at hlt
      linarith
  have hP1 : (costLaw n).real P1 ≤ rexp (-c * n) := by
    refine (expBound hd0 hdn hE le_rfl).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right (min_le_right (u / 16) (B0 / 8)) hnr.le
    rw [← hc] at this
    linarith
  have hP2 : (costLaw n).real P2 ≤ 2 * rexp (-c * n) := by
    obtain ⟨N, p, cen, hp0, hp1, hpim, hpsum⟩ := centres n d E hd0 hE
    set good : Finset (Fin N) := {t | ((Finset.univ.image (cen t)).card : ℝ) ≤ κ * n} with hgood
    refine measure_le_of_random (costLaw n) p hp0 good
      ((sum_le_sum_of_subset_of_nonneg (subset_univ good) fun t _ _ => hp0 t).trans_eq hp1)
      (fun i => {w | ∃ h : V n → ℝ, (∀ e ∈ E, grad h e ≤ d * w e) ∧
        esum d E (fun e => |grad h e|) ≤ B * n ∧ ∑ v, |h v - h (cen i v)| ≤ 16 * B * n ∧
        u * n < esum d E (fun e => max (grad h e - 4 * H0) 0)}) _ (Real.exp_pos _).le
      (fun i hi => ?_) P2 ?_
    · refine (fixedMap hd0 hdn hE (cen i) hu hB hr0 hr1 ht hH0 hrho htH hκ
        (mem_filter.1 hi).2).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_right (min_le_left (u / 16) (B0 / 8)) hnr.le
      rw [← hc] at this
      linarith
    · rintro w ⟨h, hfeas, hnorm, htail⟩
      have hsq : 0 < √(d:ℝ) := Real.sqrt_pos.2 hd'
      have hEX : ∑ i, p i * ((Finset.univ.image (cen i)).card : ℝ) ≤ κ * n / 4 := by
        refine hpim.trans ?_
        have h6 : 40 / κ ≤ √d := by
          refine Real.le_sqrt_of_sq_le ?_
          exact (Nat.le_ceil _).trans (by exact_mod_cast (show d₁ ≤ d by omega))
        rw [div_le_iff₀ hsq]
        rw [div_le_iff₀ hκ0] at h6
        have := mul_le_mul_of_nonneg_right h6 hnr.le
        linarith
      have hEY : ∑ i, p i * ∑ v, |h v - h (cen i v)| ≤ 16 * B * n / 4 := by
        refine (hpsum h).trans ?_
        linarith
      have hm := mass_good p hp0 hp1 (fun i => ((Finset.univ.image (cen i)).card : ℝ))
        (fun i => ∑ v, |h v - h (cen i v)|) (fun _ => Nat.cast_nonneg _)
        (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (κ * n) (16 * B * n) (by positivity)
        (by positivity) hEX hEY
      refine ⟨_, fun i hi => ?_, hm, fun i hi => ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩
      · exact ⟨h, hfeas, hnorm, (mem_filter.1 hi).2.2, htail⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  have htot : 3 * rexp (-c * n) ≤ rexp (-(c / 2) * n) := by
    have h6 : 2 * Real.log 3 / c ≤ n := Nat.ceil_le.1 (show d₂ ≤ n by omega)
    rw [div_le_iff₀ hc0] at h6
    have h7 : (3:ℝ) ≤ rexp (c / 2 * n) := by
      calc (3:ℝ) = rexp (Real.log 3) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  linarith

end RandomAssignment
