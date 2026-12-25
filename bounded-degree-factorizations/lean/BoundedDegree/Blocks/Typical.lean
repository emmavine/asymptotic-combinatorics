module

public import BoundedDegree.Blocks.Laplace

@[expose] public section

/-!
# Typical families (Proposition XI.5), in an elementary form

A statistic `Σ_v f(π_v)` of a family concentrates around `N · mean f` under the uniform law (exponential moment), and the
weight of a set `E` of families is small as soon as `E` is small for the uniform law: the Gaussian representation is
split according to whether all entries of `|x|` are close to `1`.
-/

namespace BoundedDegree.Blocks

open Finset Equiv MeasureTheory
open OneFactorizations.GaussEstimate
open scoped Classical Nat

noncomputable section

local notation "sqF" => OneFactorizations.GaussEstimate.sq

variable {N t k σ : ℕ}

/-! ## Concentration under the uniform law -/

lemma card_exp_le {Ω : Type*} [Fintype Ω] (N : ℕ) (f : Ω → ℝ) {B l d : ℝ} (hl : 0 ≤ l) (hlB : l * B ≤ 1)
    (hf : ∀ τ, |f τ| ≤ B) (h0 : ∑ τ, f τ = 0) :
    ((univ.filter fun π : Fin N → Ω => d ≤ ∑ v, f (π v)).card : ℝ)
      ≤ (Fintype.card Ω : ℝ) ^ N * Real.exp (N * (l ^ 2 * B ^ 2) - l * d) := by
  have one : ∑ τ, Real.exp (l * f τ) ≤ Fintype.card Ω * Real.exp (l ^ 2 * B ^ 2) := by
    have h1 : ∀ τ ∈ (univ : Finset Ω), Real.exp (l * f τ) ≤ 1 + l * f τ + l ^ 2 * B ^ 2 := by
      intro τ _
      have a1 : |l * f τ| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hl]
        exact (mul_le_mul_of_nonneg_left (hf τ) hl).trans hlB
      have a2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a1)).2
      have a3 : (l * f τ) ^ 2 ≤ l ^ 2 * B ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have := pow_le_pow_left₀ (abs_nonneg _) (hf τ) 2
        rwa [sq_abs] at this
      linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0, mul_zero, add_zero, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have := Real.add_one_le_exp (l ^ 2 * B ^ 2)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
    linarith
  have all : ∑ π : Fin N → Ω, Real.exp (l * ∑ v, f (π v)) = (∑ τ, Real.exp (l * f τ)) ^ N := by
    rw [← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun π _ => by rw [mul_sum, Real.exp_sum]
  have markov : ((univ.filter fun π : Fin N → Ω => d ≤ ∑ v, f (π v)).card : ℝ) * Real.exp (l * d)
      ≤ ∑ π : Fin N → Ω, Real.exp (l * ∑ v, f (π v)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun π hπ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Real.exp_nonneg _)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hπ).2 hl)
  have pw := pow_le_pow_left₀ (sum_nonneg fun τ _ => Real.exp_nonneg _) one N
  rw [← all, mul_pow, ← Real.exp_nat_mul] at pw
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact markov.trans pw

/-- The mean of a statistic of one vertex. -/
def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ τ, f τ) / Fintype.card Ω

/-- A nonnegative bounded statistic is within a factor `1 ± η` of its mean, except with small probability. -/
lemma card_dev_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (N : ℕ) (f : Ω → ℝ) {B η : ℝ} (hB : 0 < B) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hf0 : ∀ τ, 0 ≤ f τ) (hfB : ∀ τ, f τ ≤ B) (hN : 0 < N) :
    ((univ.filter fun π : Fin N → Ω => η * (N * mean f) < |∑ v, f (π v) - N * mean f|).card : ℝ)
      ≤ (Fintype.card Ω : ℝ) ^ N * (2 * Real.exp (-(η ^ 2 * N * mean f ^ 2 / (4 * B ^ 2)))) := by
  have c0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  set μ := mean f with hμ
  have μ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun τ _ => hf0 τ) c0.le
  have μB : μ ≤ B := by
    rw [hμ, mean, div_le_iff₀ c0]
    refine (sum_le_sum fun τ _ => hfB τ).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  set g : Ω → ℝ := fun τ => f τ - μ with hg
  have g0 : ∑ τ, g τ = 0 := by
    rw [hg, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hμ, mean]
    field_simp
    ring
  have gB : ∀ τ, |g τ| ≤ B := fun τ => by
    rw [hg, abs_le]
    exact ⟨by linarith [hf0 τ], by linarith [hfB τ]⟩
  set d : ℝ := η * (N * μ) with hd
  set l : ℝ := d / (2 * N * B ^ 2) with hl
  have d0 : 0 ≤ d := mul_nonneg hη (mul_nonneg NR.le μ0)
  have l0 : 0 ≤ l := div_nonneg d0 (by positivity)
  have lB : l * B ≤ 1 := by
    rw [hl, div_mul_eq_mul_div, div_le_one (by positivity)]
    have h1 : d ≤ N * B := by
      rw [hd]
      calc η * (N * μ) ≤ 1 * (N * B) :=
            mul_le_mul hη1 (mul_le_mul_of_nonneg_left μB NR.le) (mul_nonneg NR.le μ0) zero_le_one
        _ = N * B := one_mul _
    have h2 := mul_le_mul_of_nonneg_right h1 hB.le
    have : 0 ≤ (N : ℝ) * B ^ 2 := by positivity
    nlinarith
  have ev : (N : ℝ) * (l ^ 2 * B ^ 2) - l * d = -(η ^ 2 * N * μ ^ 2 / (4 * B ^ 2)) := by
    rw [hl, hd]
    have := hB.ne'
    have := NR.ne'
    field_simp
    ring
  have up := card_exp_le N g l0 lB gB g0 (d := d)
  have dn := card_exp_le N (fun τ => -g τ) l0 lB (fun τ => by rw [abs_neg]; exact gB τ)
    (by rw [sum_neg_distrib, g0, neg_zero]) (d := d)
  rw [ev] at up dn
  have sub : (univ.filter fun π : Fin N → Ω => d < |∑ v, f (π v) - N * μ|)
      ⊆ (univ.filter fun π : Fin N → Ω => d ≤ ∑ v, g (π v))
        ∪ (univ.filter fun π : Fin N → Ω => d ≤ ∑ v, -g (π v)) := by
    intro π hπ
    have h := (mem_filter.1 hπ).2
    have e : ∑ v, g (π v) = ∑ v, f (π v) - N * μ := by
      rw [hg, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mem_union, mem_filter, mem_filter, sum_neg_distrib, e]
    rcases lt_abs.1 h with h | h
    · exact Or.inl ⟨mem_univ _, h.le⟩
    · exact Or.inr ⟨mem_univ _, h.le⟩
  refine ((Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  linarith

/-! ## The weight of a set of families -/

/-- All entries of `|y|` are within `r` of `1`. -/
def Nr (k : ℕ) (r : ℝ) : Set (Mat k) := Set.univ.pi fun _ => {u : ℝ | |u| ∈ Set.Icc (1 - r) (1 + r)}

lemma measurableSet_Nr (r : ℝ) : MeasurableSet (Nr k r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc.preimage continuous_abs.measurable

lemma volume_Nr_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1 / 4) : volume.real (Nr k r) ≤ 1 := by
  have h1 : volume {u : ℝ | |u| ∈ Set.Icc (1 - r) (1 + r)} ≤ 1 := by
    have s : {u : ℝ | |u| ∈ Set.Icc (1 - r) (1 + r)} ⊆ Set.Icc (1 - r) (1 + r) ∪ Set.Icc (-(1 + r)) (-(1 - r)) := by
      intro u hu
      rcases le_or_gt 0 u with h | h
      · exact Or.inl (by rwa [Set.mem_setOf_eq, abs_of_nonneg h] at hu)
      · rw [Set.mem_setOf_eq, abs_of_neg h] at hu
        exact Or.inr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine (measure_mono s).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : volume (Nr k r) ≤ 1 := by
    unfold Nr
    rw [volume_pi_pi]
    exact prod_le_one' fun _ _ => h1
  have := ENNReal.toReal_mono ENNReal.one_ne_top h2
  rwa [ENNReal.toReal_one] at this

/-- `exp (N F(|y|))`. -/
def Wa (N σ : ℕ) (y : Mat k) : ℝ := Ws N σ (fun p => |y p|)

lemma continuous_Wa : Continuous (Wa (k := k) N σ) :=
  continuous_Ws.comp (continuous_pi fun p => continuous_abs.comp (continuous_apply p))

lemma Wa_nonneg (y : Mat k) : 0 ≤ Wa N σ y := by
  unfold Wa Ws wt
  have : 0 ≤ per (Yx σ fun p => |y p|) := by
    rw [per_Yx]
    exact sum_nonneg fun π _ => prod_nonneg fun p _ => abs_nonneg _
  exact mul_nonneg (pow_nonneg (div_nonneg this (Nat.cast_nonneg _)) _) (Real.exp_nonneg _)

lemma Wa_le_one (hs : 3 ≤ k * σ) (y : Mat k) : Wa N σ y ≤ 1 := by
  have h := per_le_radial hs (x := Yx σ fun p => |y p|) (fun p => abs_nonneg _)
  have F0 : (0 : ℝ) < (k * σ)! := by exact_mod_cast Nat.factorial_pos _
  have p0 : 0 ≤ per (Yx σ fun p => |y p|) := by
    rw [per_Yx]
    exact sum_nonneg fun π _ => prod_nonneg fun p _ => abs_nonneg _
  have h1 : per (Yx σ fun p => |y p|) / (k * σ)!
      ≤ Real.exp ((sqF (Yx σ fun p => |y p|) - (k * σ : ℕ) ^ 2) / (2 * (k * σ : ℕ))) := by
    exact (div_le_iff₀' F0).2 h
  unfold Wa Ws wt
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg p0 F0.le) h1 N) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine le_of_eq ?_
  rw [← Real.exp_zero]
  congr 1
  ring

lemma Wa_le_Dom (hs : 3 ≤ k * σ) (hσ : 0 < σ) (hN0 : 0 < N) {r : ℝ} (hr : 0 < r)
    (h : 640 * ((k * σ : ℕ) : ℝ) ^ 3 * r ≤ 1) {y : Mat k} (hy : y ∉ Nr k r) : Wa N σ y ≤ Dom N σ r y := by
  set z : Mat k := fun p => |y p| with hz
  have far : r ^ 2 ≤ sqF (Yx σ z - 1) := by
    have e : Yx σ z - 1 = Yx σ (z - 1) := rfl
    rw [e, sq_Yx]
    obtain ⟨p, hp⟩ : ∃ p, |y p| ∉ Set.Icc (1 - r) (1 + r) := by
      by_contra hc
      apply hy
      intro p _
      by_contra hp
      exact hc ⟨p, hp⟩
    have h1 : r ^ 2 ≤ (z p - 1) ^ 2 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · have : r ≤ 1 - z p := by rw [hz]; simp only; linarith
        nlinarith
      · have : r ≤ z p - 1 := by rw [hz]; simp only; linarith
        nlinarith
    have h2 : (z p - 1) ^ 2 ≤ sqF (z - 1) :=
      single_le_sum (f := fun p => (z - 1) p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)
    have σ1 : (1 : ℝ) ≤ (σ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hσ)
    exact h1.trans (h2.trans (le_mul_of_one_le_left (sq_nonneg' _) σ1))
  have p := per_le_far hs (x := Yx σ z) (fun p => abs_nonneg _) hr h far
  have q := per_le_quarter hs (x := Yx σ z) (fun p => abs_nonneg _)
  have p0 : 0 ≤ per (Yx σ z) := by
    rw [per_Yx]
    exact sum_nonneg fun π _ => prod_nonneg fun p _ => abs_nonneg _
  have pa : |per (Yx σ z)| = per (Yx σ z) := abs_of_nonneg p0
  have key := abs_wt_le_restDom (N := N) (n := k * σ) (ρ := r) (x := Yx σ z) hs hN0 (pa.trans_le p) (pa.trans_le q)
  have e : Dom N σ r y = Dom N σ r z := by
    rw [Dom_eq, Dom_eq, hz, sq_abs']
  rw [e]
  change wt N (Yx σ z) ≤ restDom N (k * σ) r (Yx σ z)
  exact (le_abs_self _).trans key

lemma integrableOn_Nr_compl (hs : 3 ≤ k * σ) (hk : 0 < k) (hσ : 0 < σ) (hN0 : 0 < N) {r : ℝ} (hr : 0 < r)
    (h : 640 * ((k * σ : ℕ) : ℝ) ^ 3 * r ≤ 1) :
    IntegrableOn (Wa (k := k) N σ) (Nr k r)ᶜ ∧
      ∫ y in (Nr k r)ᶜ, Wa N σ y ≤ ∫ y : Mat k, Dom N σ r y := by
  have di := integrable_Dom (N := N) (k := k) hk hσ r
  have m := (measurableSet_Nr (k := k) r).compl
  have i : IntegrableOn (Wa (k := k) N σ) (Nr k r)ᶜ := by
    refine Integrable.mono' di.integrableOn continuous_Wa.aestronglyMeasurable ?_
    refine (ae_restrict_iff' m).2 (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Wa_nonneg _)]
    exact Wa_le_Dom hs hσ hN0 hr h hy
  refine ⟨i, (setIntegral_mono_on i di.integrableOn m fun y hy => Wa_le_Dom hs hσ hN0 hr h hy).trans ?_⟩
  exact setIntegral_le_integral di (Filter.Eventually.of_forall fun x => Dom_nonneg _ _)

/-- The scaling constant of the Gaussian variables. -/
def cs (N k σ : ℕ) : ℝ := σ * Real.sqrt (N / (k * σ : ℕ))

lemma cs_pos (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) : 0 < cs N k σ := by
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hσ
  exact mul_pos σR (Real.sqrt_pos.2 (div_pos NR sR))

/-- `∫ f(x) dx = c^(k²) ∫ f(c y) dy`. -/
lemma integral_cs (f : Mat k → ℝ) {c : ℝ} (c0 : 0 < c) :
    ∫ x : Mat k, f x = c ^ (k * k) * ∫ y : Mat k, f (c • y) := by
  have h := Measure.integral_comp_smul (volume : Measure (Mat k)) f c
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    abs_of_pos (inv_pos.2 (pow_pos c0 _)), smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]

/-- The weight of a block is the product of the pieces. -/
lemma cs_identity (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) :
    cs N k σ ^ (k * k + k * σ * N) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2)) / Real.sqrt (2 * Real.pi) ^ (k * k)
      = Kf N k σ / (k * σ)! ^ N := by
  have F : (((k * σ)! : ℕ) : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos _).ne')
  unfold Kf cs
  field_simp

/-- The integrand of one block, with `|x|`. -/
def ha (N σ : ℕ) (x : Mat k) : ℝ := pY σ (fun p => |x p|) ^ N * gw x

lemma ha_nonneg (x : Mat k) : 0 ≤ ha N σ x :=
  mul_nonneg (pow_nonneg (sum_nonneg fun π _ => prod_nonneg fun p _ => abs_nonneg _) _) (Real.exp_nonneg _)

lemma ha_cs (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) (y : Mat k) :
    cs N k σ ^ (k * k) * ha N σ (cs N k σ • y)
      = Kf N k σ * Real.sqrt (2 * Real.pi) ^ (k * k) * Wa N σ y := by
  have c0 := cs_pos hk hσ hN
  have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
  have NR : (0 : ℝ) < N := by exact_mod_cast hN
  have sR : (0 : ℝ) < ((k * σ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hσ
  have c2 : cs N k σ ^ 2 = σ ^ 2 * N / (k * σ : ℕ) := by
    unfold cs
    rw [mul_pow, Real.sq_sqrt (div_pos NR sR).le]; ring
  have F0 : (((k * σ)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have s2 : Real.sqrt (2 * Real.pi) ^ (k * k) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'
  have ex : gw (cs N k σ • y) = Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2))
      * Real.exp (-(N : ℝ) * ((sqF (Yx σ fun p => |y p|) - (k * σ : ℕ) ^ 2) / (2 * (k * σ : ℕ)))) := by
    unfold gw
    rw [sq_smul, c2, sq_Yx, sq_abs', ← Real.exp_add]
    congr 1
    have := sR.ne'
    field_simp
    ring
  have ab : (fun p => |(cs N k σ • y) p|) = cs N k σ • (fun p => |y p|) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos c0]
  have e := cs_identity (N := N) hk hσ hN
  rw [div_eq_iff s2] at e
  unfold ha Wa Ws wt
  rw [ab, pY_smul, ex, per_Yx, mul_pow, ← pow_mul, div_pow]
  rw [pow_add] at e
  have key : Kf N k σ * Real.sqrt (2 * Real.pi) ^ (k * k)
      = cs N k σ ^ (k * k) * cs N k σ ^ (k * σ * N) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2))
        * (((k * σ)! : ℕ) : ℝ) ^ N := by
    rw [e]
    field_simp
  rw [key]
  field_simp

lemma integrable_ha (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) : Integrable (ha (k := k) N σ) := by
  have h : ∀ ρ : Fin N → Perm (Fin k × Fin σ), Integrable fun x : Mat k => |(∏ c, x c ^ M1 ρ c) * gw x| :=
    fun ρ => (integrable_mono1 _).abs
  have e : ha (k := k) N σ = fun x => ∑ ρ : Fin N → Perm (Fin k × Fin σ), |(∏ c, x c ^ M1 ρ c) * gw x| := by
    funext x
    unfold ha
    rw [pY_pow, sum_mul]
    refine sum_congr rfl fun ρ _ => ?_
    have g : |gw x| = gw x := abs_of_pos (Real.exp_pos _)
    rw [mono_eq, abs_mul, g, abs_prod]
    simp only [abs_pow]
  rw [e]
  exact integrable_finsetSum _ fun ρ _ => h ρ

lemma w1_le (ρ : Fin N → Perm (Fin k × Fin σ)) :
    w1 ρ ≤ (Real.sqrt (2 * Real.pi) ^ (k * k))⁻¹ * ∫ x : Mat k, mono (fun p => |x p|) ρ * gw x := by
  have s2 : 0 < Real.sqrt (2 * Real.pi) ^ (k * k) := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have e : Real.sqrt (2 * Real.pi) ^ (k * k) * w1 ρ = ∫ x : Mat k, (∏ c, x c ^ M1 ρ c) * gw x := by
    rw [integral_mono1]
    unfold w1
    simp_rw [mcount_eq_mom]
  rw [le_inv_mul_iff₀ s2, e]
  have f : (fun x : Mat k => mono (fun p => |x p|) ρ * gw x) = fun x => |(∏ c, x c ^ M1 ρ c) * gw x| := by
    funext x
    have g : |gw x| = gw x := abs_of_pos (Real.exp_pos _)
    rw [mono_eq, abs_mul, g, abs_prod]
    simp only [abs_pow]
  rw [f]
  exact (le_abs_self _).trans (abs_integral_le_integral_abs)

lemma integrable_mono_abs (ρ : Fin N → Perm (Fin k × Fin σ)) :
    Integrable fun x : Mat k => mono (fun p => |x p|) ρ * gw x := by
  have f : (fun x : Mat k => mono (fun p => |x p|) ρ * gw x) = fun x => |(∏ c, x c ^ M1 ρ c) * gw x| := by
    funext x
    have g : |gw x| = gw x := abs_of_pos (Real.exp_pos _)
    rw [mono_eq, abs_mul, g, abs_prod]
    simp only [abs_pow]
  rw [f]
  exact (integrable_mono1 _).abs

/-- **The weight of a set of families** is small if the set is small for the uniform law. -/
theorem sum_conf_le (E : Finset (Fam N t k σ)) (hk : 0 < k) (hσ : 0 < σ) (hN : 0 < N) (hs : 3 ≤ k * σ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4) (h : 640 * ((k * σ : ℕ) : ℝ) ^ 3 * r ≤ 1) :
    ∑ π ∈ E, ((confF π).card : ℝ) ≤ Kf N k σ ^ t *
      ((E.card : ℝ) / (k * σ)! ^ (t * N) * Real.exp (2 * N * (k * σ : ℕ) * r * t)
        + t * ((∫ y : Mat k, Dom N σ r y) * (1 + ∫ y : Mat k, Dom N σ r y) ^ (t - 1))) := by
  set D := ∫ y : Mat k, Dom N σ r y with hD
  have D0 : 0 ≤ D := integral_nonneg fun y => Dom_nonneg _ _
  set c := cs N k σ with hc
  have c0 : 0 < c := cs_pos hk hσ hN
  set S := Real.sqrt (2 * Real.pi) ^ (k * k) with hS
  have S0 : 0 < S := pow_pos (Real.sqrt_pos.2 (by positivity)) _
  -- the sets in the Gaussian variables
  set A : Set (Mat k) := (fun x => c⁻¹ • x) ⁻¹' Nr k r with hA
  have mA : MeasurableSet A := (measurableSet_Nr r).preimage (measurable_const_smul _)
  set g1 : Mat k → ℝ := A.indicator gw with hg1
  set g2 : Mat k → ℝ := Aᶜ.indicator (ha N σ) with hg2
  have gwi : Integrable (gw (k := k)) := by
    have := integrable_mono1 (k := k) fun _ => 0
    simpa using this
  have i1 : Integrable g1 := gwi.indicator mA
  have i2 : Integrable g2 := (integrable_ha hk hσ hN).indicator mA.compl
  have hai := integrable_ha (k := k) (σ := σ) hk hσ hN
  have g10 : ∀ x, 0 ≤ g1 x := fun x => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) x
  have g20 : ∀ x, 0 ≤ g2 x := fun x => Set.indicator_nonneg (fun _ _ => ha_nonneg _) x
  -- the three integrals
  have sc : ∀ (f : Mat k → ℝ) (x : Mat k), c⁻¹ • (c • x) = x := fun _ x => inv_smul_smul₀ c0.ne' x
  have I2 : ∫ x, g2 x ≤ Kf N k σ * S * D := by
    obtain ⟨wi, wle⟩ := integrableOn_Nr_compl (N := N) hs hk hσ hN hr h
    rw [integral_cs g2 c0, ← integral_const_mul]
    have e : (fun y : Mat k => c ^ (k * k) * g2 (c • y))
        = (Nr k r)ᶜ.indicator fun y => Kf N k σ * S * Wa N σ y := by
      funext y
      have m : (c • y) ∈ Aᶜ ↔ y ∈ (Nr k r)ᶜ := by
        rw [hA, Set.mem_compl_iff, Set.mem_preimage, sc g2, Set.mem_compl_iff]
      by_cases hy : y ∈ (Nr k r)ᶜ
      · rw [hg2, Set.indicator_of_mem (m.2 hy), Set.indicator_of_mem hy, hc, ha_cs hk hσ hN]
      · rw [hg2, Set.indicator_of_notMem (fun h => hy (m.1 h)), Set.indicator_of_notMem hy, mul_zero]
    rw [e, integral_indicator (measurableSet_Nr r).compl, integral_const_mul]
    exact mul_le_mul_of_nonneg_left wle (mul_nonneg (Kf_pos hk hσ hN).le S0.le)
  have Iall : ∫ x, ha (k := k) N σ x ≤ Kf N k σ * S * (1 + D) := by
    obtain ⟨wi, wle⟩ := integrableOn_Nr_compl (N := N) hs hk hσ hN hr h
    have win : IntegrableOn (Wa (k := k) N σ) (Nr k r) := by
      have fin : volume (Nr k r) ≠ ⊤ := by
        unfold Nr
        rw [volume_pi_pi]
        refine ENNReal.prod_ne_top fun _ _ => ?_
        refine ((measure_mono (t := Set.Icc (-(1 + r)) (1 + r)) fun u hu => ?_).trans_lt
          measure_Icc_lt_top).ne
        exact abs_le.1 hu.2
      refine Measure.integrableOn_of_bounded (M := 1) fin continuous_Wa.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Wa_nonneg _)]
      exact Wa_le_one hs y
    have wint : Integrable (Wa (k := k) N σ) := by
      have := win.union wi
      rwa [Set.union_compl_self, integrableOn_univ] at this
    rw [integral_cs (ha N σ) c0, ← integral_const_mul]
    have e : (fun y : Mat k => c ^ (k * k) * ha N σ (c • y)) = fun y => Kf N k σ * S * Wa N σ y :=
      funext fun y => ha_cs hk hσ hN y
    rw [e, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Kf_pos hk hσ hN).le S0.le)
    rw [← integral_add_compl (measurableSet_Nr r) wint]
    refine add_le_add ?_ wle
    have := setIntegral_mono_on win (integrableOn_const (C := (1 : ℝ)) (by
      unfold Nr
      rw [volume_pi_pi]
      refine ENNReal.prod_ne_top fun _ _ => ?_
      refine ((measure_mono (t := Set.Icc (-(1 + r)) (1 + r)) fun u hu => ?_).trans_lt
        measure_Icc_lt_top).ne
      exact abs_le.1 hu.2)) (measurableSet_Nr r) fun y _ => Wa_le_one hs y
    refine this.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one]
    exact volume_Nr_le hr.le hr1
  -- near one
  set V : ℝ := c ^ (k * σ * N) * (1 + r) ^ (k * σ * N) with hV
  have V0 : 0 ≤ V := mul_nonneg (pow_nonneg c0.le _) (pow_nonneg (by linarith) _)
  have monoA : ∀ (ρ : Fin N → Perm (Fin k × Fin σ)) (x : Mat k), x ∈ A → mono (fun p => |x p|) ρ ≤ V := by
    intro ρ x hx
    have hx' : ∀ p, |x p| ≤ c * (1 + r) := by
      intro p
      have h1 := (hx p (Set.mem_univ _)).2
      change |c⁻¹ * x p| ≤ 1 + r at h1
      rw [abs_mul, abs_of_pos (inv_pos.2 c0), inv_mul_le_iff₀ c0] at h1
      exact h1
    unfold mono
    refine (Finset.prod_le_prod₀ (fun v _ => prod_nonneg fun p _ => abs_nonneg _) fun v _ =>
      Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) fun p _ => hx' _).trans (le_of_eq ?_)
    rw [hV, ← mul_pow]
    simp only [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [← pow_mul]
  have I1 : (V * ∫ x, g1 x) ≤ Kf N k σ * S * (Real.exp (2 * N * (k * σ : ℕ) * r) / (k * σ)! ^ N) := by
    have h1 : ∫ x, g1 x ≤ c ^ (k * k) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2 * (1 - r) ^ 2)) := by
      rw [integral_cs g1 c0]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg c0.le _)
      have e : (fun y : Mat k => g1 (c • y)) = (Nr k r).indicator fun y => gw (c • y) := by
        funext y
        have m : (c • y) ∈ A ↔ y ∈ Nr k r := by rw [hA, Set.mem_preimage, sc g1]
        by_cases hy : y ∈ Nr k r
        · rw [hg1, Set.indicator_of_mem (m.2 hy), Set.indicator_of_mem hy]
        · rw [hg1, Set.indicator_of_notMem (fun h => hy (m.1 h)), Set.indicator_of_notMem hy]
      rw [e, integral_indicator (measurableSet_Nr r)]
      have fin : volume (Nr k r) ≠ ⊤ := by
        unfold Nr
        rw [volume_pi_pi]
        refine ENNReal.prod_ne_top fun _ _ => ?_
        refine ((measure_mono (t := Set.Icc (-(1 + r)) (1 + r)) fun u hu => ?_).trans_lt
          measure_Icc_lt_top).ne
        exact abs_le.1 hu.2
      have bd : ∀ y ∈ Nr k r, gw (c • y) ≤ Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2 * (1 - r) ^ 2)) := by
        intro y hy
        unfold gw
        refine Real.exp_le_exp.2 ?_
        rw [sq_smul]
        have h2 : (k : ℝ) * k * (1 - r) ^ 2 ≤ sqF y := by
          have : ∀ p : Fin k × Fin k, (1 - r) ^ 2 ≤ y p ^ 2 := by
            intro p
            have h3 := (hy p (Set.mem_univ _)).1
            have := pow_le_pow_left₀ (by linarith) h3 2
            rwa [sq_abs] at this
          refine le_trans (le_of_eq ?_) (sum_le_sum fun p (_ : p ∈ univ) => this p)
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        have NR : (0 : ℝ) < N := by exact_mod_cast hN
        have kR : (0 : ℝ) < k := by exact_mod_cast hk
        have σR : (0 : ℝ) < σ := by exact_mod_cast hσ
        have c2 : c ^ 2 = σ * N / k := by
          rw [hc]
          unfold cs
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          push_cast
          field_simp
        have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
        have e4 : c ^ 2 * ((k : ℝ) * k * (1 - r) ^ 2) = (N : ℝ) * (k * σ : ℕ) * (1 - r) ^ 2 := by
          rw [c2]; push_cast; field_simp
        rw [e4] at h4
        linarith
      refine (setIntegral_mono_on (Measure.integrableOn_of_bounded (M := 1) fin
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_sq.comp (continuous_const_smul c)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)) (integrableOn_const fin) (measurableSet_Nr r) bd).trans ?_
      · change ‖gw (c • y)‖ ≤ 1
        rw [Real.norm_eq_abs]
        unfold gw
        rw [Real.abs_exp]
        exact Real.exp_le_one_iff.2 (by have := sq_nonneg' (c • y); linarith)
      · rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (Real.exp_nonneg _) (volume_Nr_le hr.le hr1)
    refine (mul_le_mul_of_nonneg_left h1 V0).trans ?_
    have e := cs_identity (N := N) hk hσ hN
    rw [← hc, ← hS, pow_add, div_eq_iff S0.ne'] at e
    have expo : (1 + r) ^ (k * σ * N) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2 * (1 - r) ^ 2))
        ≤ Real.exp (2 * N * (k * σ : ℕ) * r) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2)) := by
      have h2 : (1 + r) ^ (k * σ * N) ≤ Real.exp (((k * σ * N : ℕ) : ℝ) * r) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) _
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have p : 0 ≤ (N : ℝ) * (k * σ : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have q := mul_nonneg p (sq_nonneg r)
      have : (((k * σ * N : ℕ) : ℝ)) = (N : ℝ) * (k * σ : ℕ) := by push_cast; ring
      rw [this]
      nlinarith
    calc V * (c ^ (k * k) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2 * (1 - r) ^ 2)))
        = c ^ (k * k) * c ^ (k * σ * N)
          * ((1 + r) ^ (k * σ * N) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2 * (1 - r) ^ 2))) := by
          rw [hV]; ring
      _ ≤ c ^ (k * k) * c ^ (k * σ * N)
          * (Real.exp (2 * N * (k * σ : ℕ) * r) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2))) :=
          mul_le_mul_of_nonneg_left expo (mul_nonneg (pow_nonneg c0.le _) (pow_nonneg c0.le _))
      _ = (c ^ (k * k) * c ^ (k * σ * N) * Real.exp (-((N : ℝ) * (k * σ : ℕ) / 2)))
          * Real.exp (2 * N * (k * σ : ℕ) * r) := by ring
      _ = Kf N k σ * S * (Real.exp (2 * N * (k * σ : ℕ) * r) / (k * σ)! ^ N) := by
          rw [e]; ring
  -- assembly over the blocks
  have KF := Kf_pos (N := N) hk hσ hN
  have prodint : ∀ F : Fin t → Mat k → ℝ, (∀ ι, Integrable (F ι)) →
      Integrable (fun X : Fin t → Mat k => ∏ ι, F ι (X ι)) ∧
        ∫ X : Fin t → Mat k, ∏ ι, F ι (X ι) = ∏ ι, ∫ x, F ι x := fun F hF =>
    ⟨Integrable.fintype_prod (μ := fun _ => (volume : Measure (Mat k))) hF,
      integral_fintype_prod_volume_eq_prod F⟩
  set mi : Fam N t k σ → Fin t → Mat k → ℝ := fun π ι x => mono (fun p => |x p|) (blk π ι) * gw x with hmi
  have mii : ∀ π ι, Integrable (mi π ι) := fun π ι => integrable_mono_abs _
  have mi0 : ∀ π ι x, 0 ≤ mi π ι x := fun π ι x =>
    mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _) (Real.exp_nonneg _)
  set hh : Fin t → Fin t → Mat k → ℝ := fun j ι => if ι = j then g2 else ha N σ with hhh
  have hhi : ∀ j ι, Integrable (hh j ι) := fun j ι => by
    simp only [hhh]; split_ifs
    exacts [i2, hai]
  have hh0 : ∀ j ι x, 0 ≤ hh j ι x := fun j ι x => by
    simp only [hhh]; split_ifs
    exacts [g20 x, ha_nonneg x]
  have pt : ∀ X : Fin t → Mat k, ∑ π ∈ E, ∏ ι, mi π ι (X ι)
      ≤ (E.card : ℝ) * (∏ ι, V * g1 (X ι)) + ∑ j, ∏ ι, hh j ι (X ι) := by
    intro X
    have s0 : 0 ≤ ∑ j, ∏ ι, hh j ι (X ι) := sum_nonneg fun j _ => prod_nonneg fun ι _ => hh0 _ _ _
    have n0 : 0 ≤ (E.card : ℝ) * ∏ ι, V * g1 (X ι) :=
      mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => mul_nonneg V0 (g10 _))
    by_cases hall : ∀ ι, X ι ∈ A
    · refine le_add_of_le_of_nonneg ?_ s0
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun π _ => Finset.prod_le_prod₀ (fun ι _ => mi0 _ _ _) fun ι _ => ?_
      rw [hmi, hg1]
      simp only [Set.indicator_of_mem (hall ι)]
      exact mul_le_mul_of_nonneg_right (monoA _ _ (hall ι)) (Real.exp_nonneg _)
    · obtain ⟨j, hj⟩ := not_forall.1 hall
      refine le_add_of_nonneg_of_le n0 ?_
      refine le_trans ?_ (single_le_sum (f := fun j => ∏ ι, hh j ι (X ι))
        (fun j _ => prod_nonneg fun ι _ => hh0 _ _ _) (mem_univ j))
      have e : ∀ ι, hh j ι (X ι) = ha N σ (X ι) := by
        intro ι
        simp only [hhh]
        split_ifs with h
        · subst h
          rw [hg2, Set.indicator_of_mem (s := Aᶜ) hj]
        · rfl
      simp_rw [e]
      have all : ∑ π : Fam N t k σ, ∏ ι, mi π ι (X ι) = ∏ ι, ha N σ (X ι) := by
        have e2 : ∀ ι, ha N σ (X ι) = ∑ ρ : Fin N → Perm (Fin k × Fin σ), mono (fun p => |X ι p|) ρ * gw (X ι) := by
          intro ι
          unfold ha
          rw [pY_pow, sum_mul]
        simp_rw [e2]
        rw [prod_univ_sum, Fintype.piFinset_univ]
        exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin N) (_ : Fin t) => Perm (Fin k × Fin σ)) _ _
          fun π => rfl
      exact (sum_le_univ_sum_of_nonneg fun π => prod_nonneg fun ι _ => mi0 _ _ _).trans_eq all
  -- integrate
  have L : ∑ π ∈ E, ((confF π).card : ℝ) ≤ S⁻¹ ^ t * ∫ X : Fin t → Mat k, ∑ π ∈ E, ∏ ι, mi π ι (X ι) := by
    rw [integral_finsetSum _ fun π _ => (prodint _ (mii π)).1, mul_sum]
    refine sum_le_sum fun π _ => ?_
    rw [card_confF, (prodint _ (mii π)).2, ← Fin.prod_const, ← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => w1_nonneg _) fun ι _ => w1_le _
  have v1 : ∀ ι : Fin t, Integrable fun x => V * g1 x := fun _ => i1.const_mul V
  have R : ∫ X : Fin t → Mat k, ∑ π ∈ E, ∏ ι, mi π ι (X ι)
      ≤ (E.card : ℝ) * (V * ∫ x, g1 x) ^ t + ∑ j : Fin t, ∏ ι, ∫ x, hh j ι x := by
    have a1 : Integrable fun X : Fin t → Mat k => (E.card : ℝ) * ∏ ι, V * g1 (X ι) :=
      ((prodint _ v1).1).const_mul _
    have a2 : Integrable fun X : Fin t → Mat k => ∑ j, ∏ ι, hh j ι (X ι) :=
      integrable_finsetSum _ fun j _ => (prodint _ (hhi j)).1
    refine (integral_mono (integrable_finsetSum _ fun π _ => (prodint _ (mii π)).1) (a1.add a2) pt).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add a1 a2, integral_const_mul, (prodint _ v1).2, integral_finsetSum _ fun j _ => (prodint _ (hhi j)).1,
      Fin.prod_const, integral_const_mul]
    exact congrArg₂ _ rfl (sum_congr rfl fun j _ => (prodint _ (hhi j)).2)
  have H : ∀ j : Fin t, ∏ ι, ∫ x, hh j ι x ≤ (Kf N k σ * S) ^ t * (D * (1 + D) ^ (t - 1)) := by
    intro j
    rw [← mul_prod_erase univ _ (mem_univ j)]
    have e1 : ∫ x, hh j j x = ∫ x, g2 x := by simp [hhh]
    have e2 : ∏ ι ∈ univ.erase j, ∫ x, hh j ι x = (∫ x, ha (k := k) N σ x) ^ (t - 1) := by
      have : ∀ ι ∈ univ.erase j, ∫ x, hh j ι x = ∫ x, ha (k := k) N σ x := fun ι hι => by
        simp [hhh, (mem_erase.1 hι).1]
      rw [prod_congr rfl this, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [e1, e2]
    have t1 : 1 ≤ t := j.pos
    refine (mul_le_mul I2 (pow_le_pow_left₀ (integral_nonneg fun x => ha_nonneg x) Iall (t - 1))
      (pow_nonneg (integral_nonneg fun x => ha_nonneg x) _)
      (mul_nonneg (mul_nonneg KF.le S0.le) D0)).trans_eq ?_
    obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hu, Nat.add_sub_cancel, mul_pow, pow_succ, mul_pow]
    ring
  have N1 : (V * ∫ x, g1 x) ^ t
      ≤ (Kf N k σ * S) ^ t * (Real.exp (2 * N * (k * σ : ℕ) * r * t) / (k * σ)! ^ (t * N)) := by
    refine (pow_le_pow_left₀ (mul_nonneg V0 (integral_nonneg g10)) I1 t).trans_eq ?_
    rw [mul_pow, div_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm N t]
    congr 3
    ring
  refine L.trans ((mul_le_mul_of_nonneg_left (R.trans (add_le_add
    (mul_le_mul_of_nonneg_left N1 (Nat.cast_nonneg _)) (sum_le_sum fun j _ => H j)))
    (pow_nonneg (inv_nonneg.2 S0.le) _)).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, inv_pow]
  have : S ^ t ≠ 0 := pow_ne_zero _ S0.ne'
  field_simp

end

end BoundedDegree.Blocks
