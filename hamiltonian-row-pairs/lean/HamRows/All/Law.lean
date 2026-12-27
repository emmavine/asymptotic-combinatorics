module

public import HamRows.First.Main
public import Intercalates.Assembly.Main

/-!
# Characteristic functions and laws under the uniform Latin square

* `cdf_of_exp`: convergence of the characteristic functions to the Gaussian one gives convergence of the distribution functions;
* `exp_scale`: if `Z_n` converges to the standard Gaussian and `t_n → t`, then `E exp (i t_n Z_n) → exp (- t² / 2)` (by tightness).
-/

@[expose] public section

namespace HamRows.All

open Finset Equiv Intercalates Filter MeasureTheory ProbabilityTheory
open Intercalates.Assembly (EU lawU integral_lawU lawU_real)
open scoped Topology NNReal

noncomputable section

local instance instMeas {n : ℕ} : MeasurableSpace (Fin n → Perm (Fin n)) := ⊤

local instance instSing {n : ℕ} : MeasurableSingletonClass (Fin n → Perm (Fin n)) := ⟨fun _ => trivial⟩

theorem card_filter_inst {α : Type*} (s : Finset α) (p : α → Prop) (i j : DecidablePred p) :
    (@filter _ p i s).card = (@filter _ p j s).card := by rw [Subsingleton.elim i j]

variable {Z : ∀ n, (Fin n → Perm (Fin n)) → ℝ}

theorem charFun_law (n : ℕ) (f : (Fin n → Perm (Fin n)) → ℝ) (t : ℝ) :
    charFun ((lawU n).map f) t = EU n fun F => Complex.exp (Complex.I * (t * f F : ℝ)) := by
  have hm : Measurable f := fun _ _ => trivial
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), ← integral_lawU]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only; congr 1; push_cast; ring

theorem cdf_of_exp {v : ℝ≥0} (hv : v ≠ 0)
    (h : ∀ u : ℝ, Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (u * Z n F : ℝ))) atTop
      (𝓝 (Complex.exp (-((u ^ 2 * v / 2 : ℝ) : ℂ))))) (x : ℝ) :
    Tendsto (fun n => prob n fun F => Z n F ≤ x) atTop (𝓝 ((gaussianReal 0 v).real (Set.Iic x))) := by
  have hmeas : ∀ n, Measurable (Z n) := fun n _ _ => trivial
  have hd : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun n => lawU n) (gaussianReal 0 v) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n => (hmeas n).aemeasurable) aemeasurable_id fun t => ?_
    have h1 := h t
    rw [← Schedules.Limit.integral_exp_gaussian v t] at h1
    have e2 : charFun ((gaussianReal 0 v).map id) t = ∫ x, Complex.exp (Complex.I * (t * x : ℝ)) ∂(gaussianReal 0 v) := by
      rw [Measure.map_id, charFun_apply_real]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; congr 1; push_cast; ring
    simp only [charFun_law, e2]
    exact h1
  have hna := noAtoms_gaussianReal (μ := 0) (v := v) hv
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hd.tendsto (E := Set.Iic x) (by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, frontier_Iic]
    exact measure_singleton x)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 v) (Set.Iic x))).comp h1
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, Measure.map_apply (hmeas n) measurableSet_Iic]
  exact lawU_real fun F => Z n F ≤ x

/-- Tightness: `|Z_n| ≤ A` except with small probability, for all `n`. -/
theorem tight_of_exp (h : ∀ u : ℝ, Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (u * Z n F : ℝ))) atTop
      (𝓝 (Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))))) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, prob n (fun F => ¬|Z n F| ≤ A) ≤ ε := by
  have hmeas : ∀ n, Measurable (Z n) := fun n _ _ => trivial
  have pm : ∀ n, IsProbabilityMeasure ((lawU n).map (Z n)) := fun n => inferInstance
  have tight := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (lawU n).map (Z n))
    (f := fun u : ℝ => Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) (by fun_prop) fun t => by simp only [charFun_law]; exact h t
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at tight
  obtain ⟨K, hK, H⟩ := tight (ENNReal.ofReal ε) (by positivity)
  obtain ⟨A, hA⟩ := hK.isBounded.exists_norm_le
  refine ⟨max A 0, le_max_right _ _, fun n => ?_⟩
  have h1 := H _ ⟨n, rfl⟩
  rw [Measure.map_apply (hmeas n) hK.measurableSet.compl] at h1
  rw [← lawU_real]
  have sub : {F | ¬|Z n F| ≤ max A 0} ⊆ Z n ⁻¹' Kᶜ := fun F hF hZ => hF ((hA _ hZ).trans (le_max_left _ _))
  exact ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono sub).trans h1)

theorem exp_scale (h : ∀ u : ℝ, Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (u * Z n F : ℝ))) atTop
      (𝓝 (Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))))) {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => EU n fun F => Complex.exp (Complex.I * (t n * Z n F : ℝ))) atTop (𝓝 (Complex.exp (-((t₀ ^ 2 / 2 : ℝ) : ℂ)))) := by
  classical
  suffices diff : Tendsto (fun n => (EU n fun F => Complex.exp (Complex.I * (t n * Z n F : ℝ))) -
      EU n fun F => Complex.exp (Complex.I * (t₀ * Z n F : ℝ))) atTop (𝓝 0) by
    have := diff.add (h t₀)
    simpa only [sub_add_cancel, zero_add] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, A0, HA⟩ := tight_of_exp h (show 0 < ε / 8 by positivity)
  obtain ⟨N, HN⟩ := (Metric.tendsto_atTop.1 ht) (ε / (4 * (A + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have d := HN n hn
  rw [Real.dist_eq] at d
  rw [dist_zero_right]
  refine lt_of_le_of_lt (First.norm_EU_diff _ _) ?_
  have pt : EU n (fun F => ‖Complex.exp (Complex.I * (t n * Z n F : ℝ)) - Complex.exp (Complex.I * (t₀ * Z n F : ℝ))‖) ≤
      EU n (fun F => ε / 4 + 2 * if ¬|Z n F| ≤ A then (1 : ℝ) else 0) := by
    refine Intercalates.Mean.EU_mono fun F _ => ?_
    refine (Schedules.Limit.norm_exp_sub_exp_le _ _).trans ?_
    split_ifs with q
    · refine (min_le_right _ _).trans ?_
      rw [← sub_mul, abs_mul]
      have : |t n - t₀| * |Z n F| ≤ ε / (4 * (A + 1)) * A := mul_le_mul d.le q (abs_nonneg _) (by positivity)
      have e : ε / (4 * (A + 1)) * A ≤ ε / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    · exact (min_le_left _ _).trans (by linarith)
  refine lt_of_le_of_lt pt ?_
  have e : EU n (fun F => ε / 4 + 2 * if ¬|Z n F| ≤ A then (1 : ℝ) else 0) = ε / 4 + 2 * prob n fun F => ¬|Z n F| ≤ A := by
    have a : (fun F : Fin n → Perm (Fin n) => ε / 4 + 2 * if ¬|Z n F| ≤ A then (1 : ℝ) else 0) =
        fun F => ε / 4 - (-2) * if ¬|Z n F| ≤ A then (1 : ℝ) else 0 := funext fun F => by ring
    rw [a, Intercalates.Mean.EU_sub, Intercalates.Mean.EU_const_mul, Intercalates.Assembly.EU_const]
    have p : EU n (fun F => if ¬|Z n F| ≤ A then (1 : ℝ) else 0) = prob n fun F => ¬|Z n F| ≤ A := by
      unfold EU prob
      rw [sum_boole, smul_eq_mul, inv_mul_eq_div]
      exact congrArg (fun k : ℕ => (k : ℝ) / _) (card_filter_inst _ _ _ _)
    rw [p]; ring
  rw [e]
  have := HA n
  linarith

end

end HamRows.All
