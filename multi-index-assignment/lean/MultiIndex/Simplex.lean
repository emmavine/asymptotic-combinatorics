module

public import MultiIndex.Split

/-!
# Volumes of simplices for exponential variables

`ψ m x = x₊^m / m!`. The identity `∫ ψ m (x - S) e^S = ψ (m + #S) x`, for the sum `S` of independent
exponential variables, gives an upper bound (drop `e^S ≥ 1`) and a lower bound (`e^S ≤ e^x`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MultiIndex

/-- `x₊^m / m!`. -/
noncomputable def psi (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then ENNReal.ofReal (x ^ m / m.factorial) else 0

lemma measurable_psi (m : ℕ) : Measurable (psi m) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma measurable_psi_comp {α : Type*} [MeasurableSpace α] (m : ℕ) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x => psi m (f x) := (measurable_psi m).comp hf

lemma meas_pe {α : Type*} [MeasurableSpace α] (m : ℕ) {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => psi m (f x) * ENNReal.ofReal (Real.exp (g x)) :=
  (measurable_psi_comp m hf).mul (by fun_prop)

lemma one_var (m : ℕ) (x : ℝ) :
    ∫⁻ y, psi m (x - y) * ENNReal.ofReal (Real.exp y) ∂expMeasure 1 = psi (m + 1) x := by
  rw [lintegral_exp _ (meas_pe (f := fun y => x - y) (g := fun y => y) m (by fun_prop)
    (by fun_prop))]
  have h : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-y)) * (psi m (x - y) * ENNReal.ofReal (Real.exp y))
      = psi m (x - y) := fun y => by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  simp_rw [h]
  by_cases hx : 0 ≤ x
  · have h1 : ∫⁻ y in Set.Ioi 0, psi m (x - y)
        = ∫⁻ y in Set.Ioc 0 x, ENNReal.ofReal ((x - y) ^ m / m.factorial) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun y => ?_
      by_cases h0 : 0 < y
      · by_cases h1 : y ≤ x
        · simp [Set.indicator, h0, h1, psi]
        · simp [Set.indicator, h0, h1, psi]
      · simp [Set.indicator, h0]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun y => y ^ m) x, integral_pow]
      unfold psi
      rw [ite_eq_left hx]
      congr 1
      rw [Nat.factorial_succ]; push_cast
      simp; field_simp
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
      have : 0 ≤ x - y := by linarith [hy.2]
      positivity
  · have h1 : ∀ y ∈ Set.Ioi (0:ℝ), psi m (x - y) = 0 := by
      intro y (hy : 0 < y)
      unfold psi; rw [ite_eq_right]; linarith [not_le.1 hx]
    rw [setLIntegral_eq_zero measurableSet_Ioi h1]
    unfold psi; rw [ite_eq_right hx]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The law of the coordinates. -/
local notation "ex" => fun _ : E => expMeasure 1

omit [Fintype E] [DecidableEq E] in
lemma measurable_sum' (s : Finset E) : Measurable fun ω : E → ℝ => ∑ i ∈ s, ω i := by fun_prop

lemma multi (s : Finset E) : ∀ (m : ℕ) (x : ℝ) (ω : E → ℝ),
    (∫⋯∫⁻_s, (fun ω => psi m (x - ∑ i ∈ s, ω i) * ENNReal.ofReal (Real.exp (∑ i ∈ s, ω i))) ∂ex) ω
      = psi (m + #s) x := by
  induction s using Finset.induction_on with
  | empty => intro m x ω; simp
  | insert i s hi ih =>
    intro m x ω
    have hme : Measurable fun ω : E → ℝ => psi m (x - ∑ i ∈ insert i s, ω i) *
        ENNReal.ofReal (Real.exp (∑ i ∈ insert i s, ω i)) :=
      (measurable_psi_comp m (by fun_prop)).mul (by fun_prop)
    rw [lmarginal_insert' _ hme hi]
    have h1 : ∀ ω : E → ℝ, ∫⁻ y, psi m (x - ∑ j ∈ insert i s, Function.update ω i y j) *
        ENNReal.ofReal (Real.exp (∑ j ∈ insert i s, Function.update ω i y j)) ∂expMeasure 1
        = psi (m + 1) (x - ∑ j ∈ s, ω j) * ENNReal.ofReal (Real.exp (∑ j ∈ s, ω j)) := by
      intro ω
      have h2 : ∀ y, ∑ j ∈ insert i s, Function.update ω i y j = y + ∑ j ∈ s, ω j := by
        intro y
        rw [sum_insert hi, Function.update_self]
        congr 1
        exact sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      simp_rw [h2]
      rw [← one_var, ← lintegral_mul_const _
        (meas_pe (f := fun y => x - ∑ j ∈ s, ω j - y) (g := fun y => y) m (by fun_prop)
          (by fun_prop))]
      refine lintegral_congr fun y => ?_
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      congr 2; ring
    simp_rw [h1]
    rw [ih, card_insert_of_notMem hi]
    congr 1; ring

lemma lmarg_le (s : Finset E) {F F' : (E → ℝ) → ℝ≥0∞} (ω : E → ℝ)
    (h : ∀ ω' : E → ℝ, (∀ i ∉ s, ω' i = ω i) → (∀ i ∈ s, 0 ≤ ω' i) → F ω' ≤ F' ω') :
    (∫⋯∫⁻_s, F ∂ex) ω ≤ (∫⋯∫⁻_s, F' ∂ex) ω := by
  unfold lmarginal
  refine lintegral_mono_ae ?_
  filter_upwards [pi_ae_pos (E := s)] with y hy
  refine h _ (fun i hi => ?_) fun i hi => ?_
  · simp [Function.updateFinset, hi]
  · simp only [Function.updateFinset, hi, dite_true]; exact (hy ⟨i, hi⟩).le

/-- `X` does not depend on the coordinates in `s`. -/
def Free (s : Finset E) {α : Type*} (X : (E → ℝ) → α) : Prop :=
  ∀ ω ω' : E → ℝ, (∀ i ∉ s, ω i = ω' i) → X ω = X ω'

omit [Fintype E] in
lemma free_const (s : Finset E) {α : Type*} (c : α) : Free s fun _ : E → ℝ => c :=
  fun _ _ _ => rfl

omit [Fintype E] in
lemma free_sum {s t : Finset E} (h : Disjoint s t) : Free s fun ω : E → ℝ => ∑ i ∈ t, ω i :=
  fun _ _ hω => sum_congr rfl fun i hi => hω i fun his => disjoint_left.1 h his hi

omit [Fintype E] in
lemma Free.map₂ {s : Finset E} {α β γ : Type*} {X : (E → ℝ) → α} {Y : (E → ℝ) → β}
    (hX : Free s X) (hY : Free s Y) (f : α → β → γ) : Free s fun ω => f (X ω) (Y ω) :=
  fun ω ω' h => by simp only [hX ω ω' h, hY ω ω' h]

lemma lmarg_free (s : Finset E) {F : (E → ℝ) → ℝ≥0∞} (hF : Free s F) (ω : E → ℝ) :
    (∫⋯∫⁻_s, F ∂ex) ω = F ω := by
  unfold lmarginal
  have : ∀ y : s → ℝ, F (Function.updateFinset ω s y) = F ω := fun y =>
    hF _ _ fun i hi => by simp [Function.updateFinset, hi]
  simp [this]

/-- Integrating out the variables of `s`. -/
lemma peel (s : Finset E) (m : ℕ) {X : (E → ℝ) → ℝ} {H : (E → ℝ) → ℝ≥0∞} (hXm : Measurable X)
    (hHm : Measurable H) (hX : Free s X) (hH : Free s H) :
    ∫⁻ ω, psi m (X ω - ∑ i ∈ s, ω i) * H ω ∂expPi E ≤ ∫⁻ ω, psi (m + #s) (X ω) * H ω ∂expPi E := by
  have hm1 : Measurable fun ω : E → ℝ => psi m (X ω - ∑ i ∈ s, ω i) * H ω :=
    (measurable_psi_comp m (by fun_prop)).mul hHm
  have hm2 : Measurable fun ω : E → ℝ => psi (m + #s) (X ω) * H ω :=
    (measurable_psi_comp _ hXm).mul hHm
  refine lintegral_le_of_lmarginal_le s hm1 hm2 fun ω => ?_
  rw [lmarg_free s ((hX.map₂ hX fun a _ => psi (m + #s) a).map₂ hH (· * ·))]
  have h1 : (∫⋯∫⁻_s, (fun ω => psi m (X ω - ∑ i ∈ s, ω i) * H ω) ∂ex) ω
      ≤ (∫⋯∫⁻_s, (fun ω' => psi m (X ω - ∑ i ∈ s, ω' i) *
        ENNReal.ofReal (Real.exp (∑ i ∈ s, ω' i)) * H ω) ∂ex) ω := by
    refine lmarg_le s ω fun ω' h1 h2 => ?_
    rw [hX ω' ω h1, hH ω' ω h1]
    refine mul_le_mul_left ?_ _
    refine le_mul_of_one_le_right zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (sum_nonneg h2))
  refine h1.trans (le_of_eq ?_)
  rw [← multi s m (X ω) ω]
  unfold lmarginal
  rw [lintegral_mul_const]
  exact (meas_pe m (measurable_const.sub (measurable_sum' s)) (measurable_sum' s)).comp
    measurable_updateFinset

/-- Lower bound for the volume of a simplex. -/
lemma simplex_lower (s : Finset E) (b : ℝ) :
    psi #s b ≤ ENNReal.ofReal (Real.exp b) * expPi E {ω | ∑ i ∈ s, ω i ≤ b} := by
  have hm : Measurable fun ω : E → ℝ => psi 0 (b - ∑ i ∈ s, ω i) *
      ENNReal.ofReal (Real.exp (∑ i ∈ s, ω i)) :=
    (measurable_psi_comp 0 (by fun_prop)).mul (by fun_prop)
  have h1 : ∫⁻ ω, psi 0 (b - ∑ i ∈ s, ω i) * ENNReal.ofReal (Real.exp (∑ i ∈ s, ω i)) ∂expPi E
      = ∫⁻ _ω, psi #s b ∂expPi E := by
    refine lintegral_eq_of_lmarginal_eq s hm measurable_const ?_
    ext ω
    rw [multi s 0 b ω, lmarg_free s (free_const s _), zero_add]
  rw [lintegral_const, measure_univ, mul_one] at h1
  have hset : MeasurableSet {ω : E → ℝ | ∑ i ∈ s, ω i ≤ b} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← h1, ← lintegral_indicator_one hset, ← lintegral_const_mul _ (measurable_one.indicator hset)]
  refine lintegral_mono fun ω => ?_
  by_cases h : ∑ i ∈ s, ω i ≤ b
  · simp only [psi, sub_nonneg, h, ite_true, Set.indicator, Set.mem_ofPred_eq]
    simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
  · simp [psi, h]

/-- Upper bound for two simplices with a common face. -/
lemma simplex_pair {J A B : Finset E} (hJA : Disjoint J A) (hJB : Disjoint J B) (hAB : Disjoint A B)
    {a : ℕ} (hA : #A = a) (hB : #B = a) (b : ℝ) :
    expPi E {ω | ∑ i ∈ J, ω i + ∑ i ∈ A, ω i ≤ b ∧ ∑ i ∈ J, ω i + ∑ i ∈ B, ω i ≤ b}
      ≤ ((2 * a).choose a : ℝ≥0∞) * psi (2 * a + #J) b := by
  have hset : MeasurableSet {ω : E → ℝ | ∑ i ∈ J, ω i + ∑ i ∈ A, ω i ≤ b ∧
      ∑ i ∈ J, ω i + ∑ i ∈ B, ω i ≤ b} :=
    (measurableSet_le ((measurable_sum' J).add (measurable_sum' A)) measurable_const).inter
      (measurableSet_le ((measurable_sum' J).add (measurable_sum' B)) measurable_const)
  have e0 : expPi E {ω | ∑ i ∈ J, ω i + ∑ i ∈ A, ω i ≤ b ∧ ∑ i ∈ J, ω i + ∑ i ∈ B, ω i ≤ b}
      = ∫⁻ ω, psi 0 ((b - ∑ i ∈ J, ω i) - ∑ i ∈ B, ω i) * psi 0 ((b - ∑ i ∈ J, ω i) - ∑ i ∈ A, ω i)
        ∂expPi E := by
    rw [← lintegral_indicator_one hset]
    refine lintegral_congr fun ω => ?_
    have h1 : 0 ≤ (b - ∑ i ∈ J, ω i) - ∑ i ∈ B, ω i ↔ ∑ i ∈ J, ω i + ∑ i ∈ B, ω i ≤ b := by
      constructor <;> intro h <;> linarith
    have h2 : 0 ≤ (b - ∑ i ∈ J, ω i) - ∑ i ∈ A, ω i ↔ ∑ i ∈ J, ω i + ∑ i ∈ A, ω i ≤ b := by
      constructor <;> intro h <;> linarith
    simp only [psi, h1, h2, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  rw [e0]
  refine (peel B 0 (X := fun ω => b - ∑ i ∈ J, ω i)
    (H := fun ω => psi 0 ((b - ∑ i ∈ J, ω i) - ∑ i ∈ A, ω i)) (by fun_prop)
    (measurable_psi_comp 0 (by fun_prop)) ((free_const B b).map₂ (free_sum hJB.symm) (· - ·))
    (((free_const B b).map₂ (free_sum hJB.symm) (· - ·)).map₂ (free_sum hAB.symm)
      fun x y => psi 0 (x - y))).trans ?_
  have c1 : ∀ ω : E → ℝ, psi (0 + #B) (b - ∑ i ∈ J, ω i) * psi 0 ((b - ∑ i ∈ J, ω i) - ∑ i ∈ A, ω i)
      = psi 0 ((b - ∑ i ∈ J, ω i) - ∑ i ∈ A, ω i) * psi a (b - ∑ i ∈ J, ω i) := fun ω => by
    rw [zero_add, hB, mul_comm]
  simp_rw [c1]
  refine (peel A 0 (X := fun ω => b - ∑ i ∈ J, ω i)
    (H := fun ω => psi a (b - ∑ i ∈ J, ω i)) (by fun_prop)
    (measurable_psi_comp a (by fun_prop)) ((free_const A b).map₂ (free_sum hJA.symm) (· - ·))
    ((free_const A b).map₂ (free_sum hJA.symm) fun x y => psi a (x - y))).trans ?_
  have c2 : ∀ ω : E → ℝ, psi (0 + #A) (b - ∑ i ∈ J, ω i) * psi a (b - ∑ i ∈ J, ω i)
      = psi (2 * a) (b - ∑ i ∈ J, ω i) * ((2 * a).choose a : ℝ≥0∞) := fun ω => by
    rw [zero_add, hA]
    unfold psi
    split_ifs with h
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
      rw [show 2 * a - a = a by omega] at this
      rw [← this]; push_cast
      have h0 : ((2 * a).choose a : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show a ≤ 2 * a by omega)).ne'
      field_simp
      ring
    · simp
  simp_rw [c2]
  refine (peel J (2 * a) (X := fun _ => b) (H := fun _ => ((2 * a).choose a : ℝ≥0∞))
    measurable_const measurable_const (free_const J b) (free_const J _)).trans (le_of_eq ?_)
  rw [lintegral_const, measure_univ, mul_one, mul_comm]

end MultiIndex
