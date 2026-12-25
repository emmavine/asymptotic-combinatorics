module

public import Mathlib

/-!
# The bounded differences inequality

For a function of finitely many independent variables which changes by at most `c`
when one variable changes (not available in Mathlib).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Tours

lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by simpa using h x)

/-- Changing one coordinate changes `f` by at most `c`. -/
def BoundedDiff {ι : Type*} {α : ι → Type*} (f : (∀ i, α i) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : ι) (x y : ∀ i, α i), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c

lemma BoundedDiff.abs_sub_le {ι : Type*} [Fintype ι] {α : ι → Type*} {f : (∀ i, α i) → ℝ}
    {c : ℝ} (h : BoundedDiff f c) (x y : ∀ i, α i) : |f x - f y| ≤ Fintype.card ι * c := by
  classical
  have key : ∀ s : Finset ι, |f x - f (s.piecewise y x)| ≤ s.card * c := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have h1 : |f (s.piecewise y x) - f ((insert a s).piecewise y x)| ≤ c := by
        refine h a _ _ fun j hj => ?_
        simp [Finset.piecewise, hj]
      rw [Finset.card_insert_of_notMem ha]
      push_cast
      have := _root_.abs_sub_le (f x) (f (s.piecewise y x)) (f ((insert a s).piecewise y x))
      linarith
  simpa using key Finset.univ

/-- The exponential moment bound behind McDiarmid's inequality. -/
lemma mgf_le_of_boundedDiff {N : ℕ} : ∀ {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, α i) → ℝ),
    Measurable f → ∀ c : ℝ, 0 ≤ c → BoundedDiff f c → ∀ t : ℝ,
      ∫ x, exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ
        ≤ exp (N * c ^ 2 * t ^ 2 / 8) := by
  induction N with
  | zero =>
    intro α _ μ _ f hf c _ _ t
    have hconst : ∀ x, f x = f isEmptyElim := fun x => congrArg f (Subsingleton.elim _ _)
    simp [hconst]
  | succ N ih =>
    intro α _ μ _ f hf c hc hbd t
    set e := MeasurableEquiv.piFinSuccAbove α 0 with he
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm e
    set ν := Measure.pi fun j : Fin N => μ (Fin.succAbove 0 j)
    have hFm : Measurable fun p => f (e.symm p) := hf.comp e.symm.measurable
    -- `f` is bounded
    have hne : Nonempty (∀ i, α i) := by
      have : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
      infer_instance
    obtain ⟨x₀⟩ := hne
    set C := |f x₀| + Fintype.card (Fin (N + 1)) * c with hC
    have hfC : ∀ x, |f x| ≤ C := by
      intro x
      have h1 := hbd.abs_sub_le x x₀
      have h2 := abs_sub_abs_le_abs_sub (f x) (f x₀)
      linarith
    set g : (∀ j : Fin N, α (Fin.succAbove 0 j)) → ℝ := fun r => ∫ a, f (e.symm (a, r)) ∂μ 0
    have hgm : Measurable g :=
      (hFm.stronglyMeasurable.integral_prod_left' (μ := μ 0)).measurable
    have hint : ∀ r, Integrable (fun a => f (e.symm (a, r))) (μ 0) := fun r =>
      integrable_of_abs_le (hFm.comp measurable_prodMk_right) C fun a => hfC _
    have hgC : ∀ r, |g r| ≤ C := by
      intro r
      have := norm_integral_le_of_norm_le_const (μ := μ 0) (C := C)
        (ae_of_all _ fun a => show ‖f (e.symm (a, r))‖ ≤ C by simpa using hfC _)
      simpa [g] using this
    have hgbd : BoundedDiff g c := by
      intro i r r' h
      have hpt : ∀ a, |f (e.symm (a, r)) - f (e.symm (a, r'))| ≤ c := by
        intro a
        refine hbd (Fin.succAbove 0 i) _ _ fun j hj => ?_
        rcases Fin.eq_self_or_eq_succAbove 0 j with rfl | ⟨k, rfl⟩
        · change Fin.insertNth 0 a r 0 = Fin.insertNth 0 a r' 0
          simp
        · have hk : k ≠ i := fun hk => hj (by rw [hk])
          change Fin.insertNth 0 a r ((0 : Fin (N+1)).succAbove k)
            = Fin.insertNth 0 a r' ((0 : Fin (N+1)).succAbove k)
          simpa only [Fin.insertNth_apply_succAbove] using h k hk
      have : |∫ a, (f (e.symm (a, r)) - f (e.symm (a, r'))) ∂μ 0| ≤ c := by
        have := norm_integral_le_of_norm_le_const (μ := μ 0) (C := c)
          (ae_of_all _ fun a => show ‖f (e.symm (a, r)) - f (e.symm (a, r'))‖ ≤ c by
            simpa using hpt a)
        simpa using this
      rwa [integral_sub (hint r) (hint r')] at this
    set m := ∫ y, f y ∂Measure.pi μ with hm
    have hmg : m = ∫ r, g r ∂ν := by
      rw [hm, ← hmp.integral_comp' f]
      exact integral_prod_symm _ (integrable_of_abs_le hFm C fun p => hfC _)
    have hexpm : Measurable fun x => exp (t * (f x - m)) := by fun_prop
    have hexpC : ∀ x, |exp (t * (f x - m))| ≤ exp (|t| * (C + |m|)) := by
      intro x
      rw [abs_exp, exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hfC x])) (abs_nonneg _)
    have hinner : ∀ r, ∫ a, exp (t * (f (e.symm (a, r)) - m)) ∂μ 0
        ≤ exp (c ^ 2 * t ^ 2 / 8) * exp (t * (g r - m)) := by
      intro r
      set h := fun a => f (e.symm (a, r)) with hh
      have hhm : Measurable h := hFm.comp measurable_prodMk_right
      have hbelow : BddBelow (Set.range h) :=
        ⟨-C, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (hfC _)).1⟩
      have : Nonempty (α 0) := nonempty_of_isProbabilityMeasure (μ 0)
      have hmem : ∀ a, h a ∈ Set.Icc (⨅ b, h b) ((⨅ b, h b) + c) := by
        intro a
        refine ⟨ciInf_le hbelow a, ?_⟩
        have : h a - c ≤ ⨅ b, h b := by
          refine le_ciInf fun b => ?_
          have : |h a - h b| ≤ c := by
            refine hbd 0 _ _ fun j hj => ?_
            obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
            change Fin.insertNth 0 a r ((0 : Fin (N+1)).succAbove k)
              = Fin.insertNth 0 b r ((0 : Fin (N+1)).succAbove k)
            simp only [Fin.insertNth_apply_succAbove]
          linarith [(abs_le.1 this).2]
        linarith
      have hsg := hasSubgaussianMGF_of_mem_Icc (μ := μ 0) hhm.aemeasurable (ae_of_all _ hmem)
      have hmgf := hsg.mgf_le t
      have hcoe : (((‖(⨅ b, h b) + c - ⨅ b, h b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = (c / 2) ^ 2 := by
        push_cast
        rw [add_sub_cancel_left, Real.norm_of_nonneg hc]
      rw [hcoe] at hmgf
      have hsplit : ∀ a, exp (t * (h a - m))
          = exp (t * (g r - m)) * exp (t * (h a - ∫ b, h b ∂μ 0)) := by
        intro a
        rw [← exp_add]
        congr 1
        show t * (h a - m) = t * (g r - m) + t * (h a - g r)
        ring
      change ∫ a, exp (t * (h a - m)) ∂μ 0 ≤ _
      simp_rw [hsplit]
      rw [integral_const_mul, mul_comm (exp (c ^ 2 * t ^ 2 / 8))]
      refine mul_le_mul_of_nonneg_left (hmgf.trans_eq ?_) (exp_pos _).le
      congr 1
      ring
    have hih := ih (fun j => μ (Fin.succAbove 0 j)) g hgm c hc hgbd t
    rw [← hmg] at hih
    have hprodint : Integrable (fun p => exp (t * (f (e.symm p) - m))) ((μ 0).prod ν) :=
      integrable_of_abs_le (by fun_prop) _ fun p => hexpC _
    have hgint : Integrable (fun r => exp (t * (g r - m))) ν := by
      refine integrable_of_abs_le (by fun_prop) (exp (|t| * (C + |m|))) fun r => ?_
      rw [abs_exp, exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hgC r])) (abs_nonneg _)
    calc ∫ x, exp (t * (f x - m)) ∂Measure.pi μ
        = ∫ p, exp (t * (f (e.symm p) - m)) ∂(μ 0).prod ν :=
          (hmp.integral_comp' fun x => exp (t * (f x - m))).symm
      _ = ∫ r, ∫ a, exp (t * (f (e.symm (a, r)) - m)) ∂μ 0 ∂ν := integral_prod_symm _ hprodint
      _ ≤ ∫ r, exp (c ^ 2 * t ^ 2 / 8) * exp (t * (g r - m)) ∂ν :=
          integral_mono hprodint.integral_prod_right (hgint.const_mul _) hinner
      _ = exp (c ^ 2 * t ^ 2 / 8) * ∫ r, exp (t * (g r - m)) ∂ν := integral_const_mul _ _
      _ ≤ exp (c ^ 2 * t ^ 2 / 8) * exp (N * c ^ 2 * t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hih (exp_pos _).le
      _ = exp ((N + 1 : ℕ) * c ^ 2 * t ^ 2 / 8) := by
          rw [← exp_add]; congr 1; push_cast; ring

/-- McDiarmid's inequality, upper tail. -/
theorem mcdiarmid {N : ℕ} {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, α i) → ℝ)
    (hf : Measurable f) (c : ℝ) (hc : 0 < c) (hN : 0 < N) (hbd : BoundedDiff f c)
    (a : ℝ) (ha : 0 ≤ a) :
    (Measure.pi μ).real {x | a ≤ f x - ∫ y, f y ∂Measure.pi μ}
      ≤ exp (-(2 * a ^ 2) / (N * c ^ 2)) := by
  set m := ∫ y, f y ∂Measure.pi μ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set t := 4 * a / (N * c ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨x₀⟩ : Nonempty (∀ i, α i) := by
    have : ∀ i, Nonempty (α i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
    infer_instance
  have hint : Integrable (fun x => exp (t * (f x - m))) (Measure.pi μ) := by
    refine integrable_of_abs_le (by fun_prop)
      (exp (t * (|f x₀| + Fintype.card (Fin N) * c + |m|))) fun x => ?_
    rw [abs_exp, exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    have h1 := (abs_le.1 (hbd.abs_sub_le x x₀)).2
    linarith [le_abs_self (f x₀), neg_le_abs m]
  have h := measure_ge_le_exp_mul_mgf (μ := Measure.pi μ) (X := fun x => f x - m) a ht0 hint
  refine h.trans ?_
  have h2 := mgf_le_of_boundedDiff μ f hf c hc.le hbd t
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  rw [ht]
  field_simp
  ring

end Tours
