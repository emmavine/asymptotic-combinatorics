module

public import HamRows.All.Law
public import HamRows.MomentTools

/-!
# From the distribution functions and the uniform square integrability to the moments

* `weak_of_cdf`: convergence of the distribution functions to a continuous one gives the convergence of the means of bounded continuous
  functions (the half-open intervals are a π-system with small neighbourhoods);
* `moment_lim`: with uniformly integrable squares, also for continuous functions of quadratic growth.
-/

@[expose] public section

namespace HamRows.Moments

open Finset Equiv Intercalates Filter MeasureTheory ProbabilityTheory
open Intercalates.Assembly (EU lawU integral_lawU lawU_real)
open Variance.BlockUI (ovr ovr_nonneg EU_mono EU_add EU_mul)
open scoped Topology NNReal BoundedContinuousFunction

noncomputable section

local instance instMeas'' {n : ℕ} : MeasurableSpace (Fin n → Perm (Fin n)) := ⊤

variable {X : ∀ n, (Fin n → Perm (Fin n)) → ℝ} {v : ℝ≥0}

theorem weak_of_cdf (h : ∀ x : ℝ, Tendsto (fun n => prob n fun F => X n F ≤ x) atTop (𝓝 ((gaussianReal 0 v).real (Set.Iic x))))
    (f : ℝ →ᵇ ℝ) : Tendsto (fun n => EU n fun F => f (X n F)) atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 v))) := by
  have hmeas : ∀ n, Measurable (X n) := fun n _ _ => trivial
  let μ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨(lawU n).map (X n), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  have cdf : ∀ x : ℝ, Tendsto (fun n => ((μ n : Measure ℝ)).real (Set.Iic x)) atTop (𝓝 ((ν : Measure ℝ).real (Set.Iic x))) := by
    intro x
    refine (h x).congr fun n => ?_
    rw [← lawU_real]
    change _ = ((lawU n).map (X n)).real (Set.Iic x)
    rw [map_measureReal_apply (hmeas n) measurableSet_Iic]; rfl
  have ioc : ∀ (m : ProbabilityMeasure ℝ) {a b : ℝ}, a ≤ b → (m : Measure ℝ).real (Set.Ioc a b) =
      (m : Measure ℝ).real (Set.Iic b) - (m : Measure ℝ).real (Set.Iic a) := by
    intro m a b hab
    have e : Set.Ioc a b = Set.Iic b \ Set.Iic a := by ext y; simp [and_comm]
    rw [e, measureReal_diff (Set.Iic_subset_Iic.2 hab) measurableSet_Iic]
  have lim : Tendsto μ atTop (𝓝 ν) := by
    refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem (isPiSystem_Ioc (id : ℝ → ℝ) id) ?_ ?_ ?_
    · rintro s ⟨a, b, -, rfl⟩; exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hu x hx
      refine ⟨Set.Ioc (x - ε / 2) (x + ε / 2), ⟨x - ε / 2, x + ε / 2, by simp only [id]; linarith, rfl⟩,
        Ioc_mem_nhds (by linarith) (by linarith), fun y hy => hε ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · rintro s ⟨a, b, hab, rfl⟩
      have hab : a ≤ b := hab.le
      have r := (cdf b).sub (cdf a)
      rw [← ioc ν hab] at r
      refine (NNReal.tendsto_coe.1 (r.congr fun n => ?_))
      rw [← ioc (μ n) hab]; rfl
  have k := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim) f
  refine k.congr fun n => ?_
  change ∫ x, f x ∂((lawU n).map (X n)) = _
  rw [integral_map (hmeas n).aemeasurable f.continuous.aestronglyMeasurable, integral_lawU]

/-! ## Truncation of the argument -/

def clip (N : ℕ) (x : ℝ) : ℝ := max (-(N : ℝ)) (min N x)

theorem clip_of_le {N : ℕ} {x : ℝ} (h : |x| ≤ N) : clip N x = x := by
  have := abs_le.1 h
  unfold clip; rw [min_eq_right this.2, max_eq_right this.1]

theorem abs_clip (N : ℕ) (x : ℝ) : |clip N x| ≤ N := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold clip
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_sq_le (N : ℕ) (x : ℝ) : clip N x ^ 2 ≤ x ^ 2 := by
  rcases le_total |x| N with h | h
  · rw [clip_of_le h]
  · rw [← sq_abs, ← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_clip N x).trans h) 2

/-- `φ ∘ clip N`, bounded and continuous. -/
def trf (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ y, |φ y| ≤ 1 + y ^ 2) (N : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => φ (clip N x)) (hφ.comp (by unfold clip; fun_prop)) (1 + (N : ℝ) ^ 2) fun x => by
    rw [Real.norm_eq_abs]
    refine (hb _).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_clip N x) 2
    rw [sq_abs] at this; linarith

theorem trf_apply (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ y, |φ y| ≤ 1 + y ^ 2) (N : ℕ) (x : ℝ) : trf φ hφ hb N x = φ (clip N x) := rfl

theorem gauss_trf (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ y, |φ y| ≤ 1 + y ^ 2) :
    Tendsto (fun N : ℕ => ∫ x, trf φ hφ hb N x ∂(gaussianReal 0 v)) atTop (𝓝 (∫ x, φ x ∂(gaussianReal 0 v))) := by
  have int : Integrable (fun x : ℝ => 1 + x ^ 2) (gaussianReal 0 v) :=
    (integrable_const 1).add (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  refine tendsto_integral_of_dominated_convergence (fun x => 1 + x ^ 2) (fun N => (trf φ hφ hb N).continuous.aestronglyMeasurable)
    int (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [trf_apply, Real.norm_eq_abs]
    exact (hb _).trans (by linarith [clip_sq_le N x])
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [trf_apply, clip_of_le (hN.trans (by exact_mod_cast hM))]

/-- Uniformly integrable squares. -/
def UI (X : ∀ n, (Fin n → Perm (Fin n)) → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ L' ≥ L, ∀ᶠ n : ℕ in atTop, EU n (fun F => ovr L' (X n F)) ≤ ε

theorem moment_lim (h : ∀ x : ℝ, Tendsto (fun n => prob n fun F => X n F ≤ x) atTop (𝓝 ((gaussianReal 0 v).real (Set.Iic x))))
    (ui : UI X) (φ : ℝ → ℝ) (hφ : Continuous φ) (hb : ∀ y, |φ y| ≤ 1 + y ^ 2)
    (hc : ∀ N : ℕ, 1 ≤ N → ∀ x, |φ x - φ (clip N x)| ≤ ovr N x) :
    Tendsto (fun n => EU n fun F => φ (X n F)) atTop (𝓝 (∫ x, φ x ∂(gaussianReal 0 v))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, hL⟩ := ui (ε / 4) (by linarith)
  obtain ⟨N, N1, hN1, hN2⟩ : ∃ N : ℕ, 1 ≤ N ∧ L ≤ N ∧ |∫ x, trf φ hφ hb N x ∂(gaussianReal 0 v) - ∫ x, φ x ∂(gaussianReal 0 v)| < ε / 4 := by
    have a := (Metric.tendsto_nhds.1 (gauss_trf (v := v) φ hφ hb)) (ε / 4) (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_ge L
    obtain ⟨N, h1, h2⟩ := (a.and (eventually_ge_atTop (max M 1))).exists
    exact ⟨N, (le_max_right _ _).trans h2, hM.trans (by exact_mod_cast (le_max_left _ _).trans h2), by rwa [Real.dist_eq] at h1⟩
  have w := (Metric.tendsto_nhds.1 (weak_of_cdf h (trf φ hφ hb N))) (ε / 4) (by linarith)
  filter_upwards [hL N hN1, w] with n u1 u2
  rw [Real.dist_eq] at u2 ⊢
  set E : ℝ := EU n fun F => trf φ hφ hb N (X n F) with hE
  have d : ∀ F, |φ (X n F) - trf φ hφ hb N (X n F)| ≤ ovr N (X n F) := fun F => hc N N1 _
  have s1 : (EU n fun F => φ (X n F)) ≤ E + EU n fun F => ovr N (X n F) := by
    rw [hE, ← EU_add]
    exact EU_mono fun F => by linarith [(abs_le.1 (d F)).2]
  have s2 : E ≤ (EU n fun F => φ (X n F)) + EU n fun F => ovr N (X n F) := by
    rw [hE, ← EU_add]
    exact EU_mono fun F => by linarith [(abs_le.1 (d F)).1]
  have b1 := abs_lt.1 u2
  have b2 := abs_lt.1 hN2
  rw [abs_lt]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- The second moment. -/
theorem second_lim (h : ∀ x : ℝ, Tendsto (fun n => prob n fun F => X n F ≤ x) atTop (𝓝 ((gaussianReal 0 v).real (Set.Iic x))))
    (ui : UI X) : Tendsto (fun n => EU n fun F => X n F ^ 2) atTop (𝓝 (v : ℝ)) := by
  have g : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have q := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rwa [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at q
  have m := moment_lim h ui (fun x => x ^ 2) (by fun_prop) (fun y => by rw [abs_of_nonneg (sq_nonneg y)]; linarith) fun N _ x => by
    unfold ovr
    split_ifs with q
    · rw [abs_le]; constructor <;> nlinarith [clip_sq_le N x, sq_nonneg (clip N x)]
    · rw [clip_of_le (not_lt.1 q), sub_self, abs_zero]
  rwa [g] at m

/-- The mean. -/
theorem first_lim (h : ∀ x : ℝ, Tendsto (fun n => prob n fun F => X n F ≤ x) atTop (𝓝 ((gaussianReal 0 v).real (Set.Iic x))))
    (ui : UI X) : Tendsto (fun n => EU n fun F => X n F) atTop (𝓝 0) := by
  have g : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have m := moment_lim h ui (fun x => x) continuous_id (fun y => by
      rw [← sq_abs]; nlinarith [abs_nonneg y, sq_nonneg (|y| - 1)]) fun N N1 x => by
    unfold ovr
    split_ifs with q
    · have n1 : (1 : ℝ) ≤ N := by exact_mod_cast N1
      have a : |x - clip N x| ≤ |x| := by
        unfold clip
        rcases le_total 0 x with p | p
        · rw [abs_of_nonneg p] at q ⊢
          rw [min_eq_left q.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos p] at q ⊢
          rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith
      refine a.trans ?_
      rw [← sq_abs]; nlinarith
    · rw [clip_of_le (not_lt.1 q), sub_self, abs_zero]
  rwa [g] at m

end

end HamRows.Moments
