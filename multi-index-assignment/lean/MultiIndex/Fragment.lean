module

public import MultiIndex.Count

/-!
# The fragmentation lemma

`Bad G T r' b σ` is the event that no `σ'` in the family has `#(T σ' ∩ T σ) ≤ r'` and a cheap
difference `T σ' \ T σ`. On average over `σ ∈ G` its probability is at most `2 ζ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace MultiIndex

section indep
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Events which depend on disjoint sets of coordinates are independent. -/
lemma indep_sets (s : Finset E) {A B : Set (E → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAs : ∀ w w' : E → ℝ, (∀ i ∈ s, w i = w' i) → w ∈ A → w' ∈ A)
    (hBs : ∀ w w' : E → ℝ, (∀ i ∉ s, w i = w' i) → w ∈ B → w' ∈ B) :
    (expPi E).real (A ∩ B) = (expPi E).real A * (expPi E).real B := by
  let ext : ∀ t : Finset E, (t → ℝ) → E → ℝ := fun t x i => if h : i ∈ t then x ⟨i, h⟩ else 0
  have hext : ∀ t, Measurable (ext t) := fun t => measurable_pi_iff.2 fun i => by
    by_cases h : i ∈ t
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  have hI : iIndepFun (fun (i : E) (w : E → ℝ) => w i) (expPi E) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => measurable_id.aemeasurable
  have hF := hI.indepFun_finset s sᶜ disjoint_compl_right fun i => measurable_pi_apply i
  have h := hF.measure_inter_preimage_eq_mul _ _ (hext s hA) (hext sᶜ hB)
  have eA : (fun (a : E → ℝ) (i : s) => a i) ⁻¹' (ext s ⁻¹' A) = A := by
    ext w
    have : ∀ i ∈ s, ext s (fun i : s => w i) i = w i := fun i hi => by simp [ext, hi]
    exact ⟨hAs _ _ this, hAs _ _ fun i hi => (this i hi).symm⟩
  have eB : (fun (a : E → ℝ) (i : (sᶜ : Finset E)) => a i) ⁻¹' (ext sᶜ ⁻¹' B) = B := by
    ext w
    have : ∀ i ∉ s, ext sᶜ (fun i : (sᶜ : Finset E) => w i) i = w i := fun i hi => by simp [ext, hi]
    exact ⟨hBs _ _ this, hBs _ _ fun i hi => (this i hi).symm⟩
  rw [eA, eB] at h
  rw [measureReal_def, h, ENNReal.toReal_mul]; rfl

lemma psi_toReal {m : ℕ} {b : ℝ} (hb : 0 ≤ b) : (psi m b).toReal = b ^ m / m.factorial := by
  unfold psi; rw [ite_eq_left hb, ENNReal.toReal_ofReal (by positivity)]

lemma simplex_lower_real (s : Finset E) {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-b) * (b ^ #s / (#s).factorial) ≤ (expPi E).real {w | ∑ i ∈ s, w i ≤ b} := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (simplex_lower s b)
  rw [psi_toReal hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

lemma simplex_pair_real {S S' : Finset E} {r j : ℕ} (hS : #S = r) (hS' : #S' = r)
    (hj : #(S' ∩ S) = j) {b : ℝ} (hb : 0 ≤ b) :
    (expPi E).real ({w | ∑ i ∈ S, w i ≤ b} ∩ {w | ∑ i ∈ S', w i ≤ b})
      ≤ ((2 * (r - j)).choose (r - j) : ℝ) * (b ^ (2 * (r - j) + j) / (2 * (r - j) + j).factorial) := by
  have hA : #(S \ S') = r - j := by
    rw [card_sdiff, hS, hj]
  have hB : #(S' \ S) = r - j := by
    rw [card_sdiff, inter_comm, hS', hj]
  have h := simplex_pair (J := S' ∩ S) (A := S \ S') (B := S' \ S)
    (disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).1)
    (disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2)
    (disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1) hA hB b
  have e : ({w : E → ℝ | ∑ i ∈ S, w i ≤ b} ∩ {w | ∑ i ∈ S', w i ≤ b})
      = {w | ∑ i ∈ S' ∩ S, w i + ∑ i ∈ S \ S', w i ≤ b ∧
          ∑ i ∈ S' ∩ S, w i + ∑ i ∈ S' \ S, w i ≤ b} := by
    ext w
    have e1 : ∑ i ∈ S' ∩ S, w i + ∑ i ∈ S \ S', w i = ∑ i ∈ S, w i := by
      rw [inter_comm]; exact sum_inter_add_sum_sdiff S S' w
    have e2 : ∑ i ∈ S' ∩ S, w i + ∑ i ∈ S' \ S, w i = ∑ i ∈ S', w i :=
      sum_inter_add_sum_sdiff S' S w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, e1, e2]
  rw [e]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by
    unfold psi; rw [ite_eq_left hb]; exact ENNReal.ofReal_ne_top)) h
  rw [ENNReal.toReal_mul, psi_toReal hb, ENNReal.toReal_natCast, hj] at h2
  exact h2

end indep

variable {k n : ℕ}

/-- No `σ'` in the family replaces most of `T σ` at a small cost. -/
def Bad (G : Finset (Assignment k n)) (T : Assignment k n → Finset (Cell k n)) (r' : ℕ) (b : ℝ)
    (σ : Assignment k n) : Set (Cell k n → ℝ) :=
  {w | ∀ σ' ∈ G, #(T σ' ∩ T σ) ≤ r' → b < ∑ e ∈ T σ' \ T σ, w e}

/-- The event that `T σ` is cheap. -/
def Low (T : Assignment k n → Finset (Cell k n)) (b : ℝ) (σ : Assignment k n) :
    Set (Cell k n → ℝ) := {w | ∑ e ∈ T σ, w e ≤ b}

variable {G : Finset (Assignment k n)} {T : Assignment k n → Finset (Cell k n)} {r r' : ℕ} {b : ℝ}

lemma measurableSet_Low (σ : Assignment k n) : MeasurableSet (Low T b σ) :=
  measurableSet_le (measurable_sum' _) measurable_const

lemma measurableSet_Bad (σ : Assignment k n) : MeasurableSet (Bad G T r' b σ) := by
  have : Bad G T r' b σ = ⋂ σ' ∈ G.filter fun σ' => #(T σ' ∩ T σ) ≤ r',
      {w | b < ∑ e ∈ T σ' \ T σ, w e} := by
    ext w; simp [Bad]
  rw [this]
  exact Finset.measurableSet_biInter _ fun σ' _ =>
    measurableSet_lt measurable_const (measurable_sum' _)

lemma Bad_inter_Low (σ : Assignment k n) :
    (costLaw k n).real (Low T b σ ∩ Bad G T r' b σ)
      = (costLaw k n).real (Low T b σ) * (costLaw k n).real (Bad G T r' b σ) := by
  refine indep_sets (T σ) (measurableSet_Low σ) (measurableSet_Bad σ) (fun w w' h hw => ?_)
    fun w w' h hw σ' hσ' hc => ?_
  · change ∑ e ∈ T σ, w' e ≤ b
    rw [← sum_congr rfl h]; exact hw
  · rw [← sum_congr rfl fun e he => h e (mem_sdiff.1 he).2]
    exact hw σ' hσ' hc

lemma pair_ratio (hb : 0 < b) {j : ℕ} (hj : j ≤ r) :
    ((2 * (r - j)).choose (r - j) : ℝ) * (b ^ (2 * (r - j) + j) / (2 * (r - j) + j).factorial) /
      (Real.exp (-b) * (b ^ r / r.factorial)) ^ 2
      = Real.exp (2 * b) * ((b ^ j)⁻¹ * ((r.factorial : ℝ) ^ 2 * (2 * r - 2 * j).factorial /
        (((r - j).factorial : ℝ) ^ 2 * (2 * r - j).factorial))) := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + j := ⟨r - j, by omega⟩
  rw [show a + j - j = a by omega, show 2 * (a + j) - 2 * j = 2 * a by omega,
    show 2 * (a + j) - j = 2 * a + j by omega]
  have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
  rw [show 2 * a - a = a by omega] at h
  have h' : ((2 * a).factorial : ℝ) = (2 * a).choose a * a.factorial * a.factorial := by
    rw [← h]; push_cast; ring
  rw [h']
  have he : Real.exp (2 * b) = (Real.exp (-b) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [he]
  have : Real.exp (-b) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-- The conditional second moment. -/
lemma second_moment (hb : 0 < b) (hT : ∀ σ ∈ G, T σ ⊆ cells σ) (hr : ∀ σ ∈ G, #(T σ) = r)
    {σ : Assignment k n} (hσ : σ ∈ G) :
    ∑ σ' ∈ G with r' < #(T σ' ∩ T σ), (costLaw k n).real (Low T b σ ∩ Low T b σ') /
        ((costLaw k n).real (Low T b σ) * (costLaw k n).real (Low T b σ'))
      ≤ Real.exp (2 * b) * (n.factorial : ℝ) ^ (k - 1) * Sfrag k n r r' b := by
  set q : ℝ := Real.exp (-b) * (b ^ r / r.factorial) with hq
  have hq0 : 0 < q := by positivity
  have hlow : ∀ σ ∈ G, q ≤ (costLaw k n).real (Low T b σ) := fun σ hσ => by
    have := simplex_lower_real (T σ) hb.le
    rw [hr σ hσ] at this; exact this
  set f : ℕ → ℝ := fun j => ((2 * (r - j)).choose (r - j) : ℝ) *
    (b ^ (2 * (r - j) + j) / (2 * (r - j) + j).factorial) / q ^ 2 with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  have h1 : ∀ σ' ∈ G.filter (fun σ' => r' < #(T σ' ∩ T σ)),
      (costLaw k n).real (Low T b σ ∩ Low T b σ') /
        ((costLaw k n).real (Low T b σ) * (costLaw k n).real (Low T b σ'))
        ≤ f #(T σ' ∩ T σ) := by
    intro σ' h
    have hσ' := (mem_filter.1 h).1
    refine div_le_div₀ (by positivity) (simplex_pair_real (hr σ hσ) (hr σ' hσ') rfl hb.le)
      (by positivity) ?_
    rw [sq]
    exact mul_le_mul (hlow σ hσ) (hlow σ' hσ') hq0.le (hq0.le.trans (hlow σ hσ))
  refine (sum_le_sum h1).trans ?_
  have hmap : ∀ σ' ∈ G.filter (fun σ' => r' < #(T σ' ∩ T σ)), #(T σ' ∩ T σ) ∈ Ioc r' r := by
    intro σ' h
    rw [mem_Ioc]
    exact ⟨(mem_filter.1 h).2, (card_le_card inter_subset_right).trans (hr σ hσ).le⟩
  rw [← sum_fiberwise_of_maps_to hmap, Sfrag, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hjr := (mem_Ioc.1 hj).2
  calc ∑ σ' ∈ (G.filter fun σ' => r' < #(T σ' ∩ T σ)) with #(T σ' ∩ T σ) = j, f #(T σ' ∩ T σ)
      = ∑ σ' ∈ (G.filter fun σ' => r' < #(T σ' ∩ T σ)) with #(T σ' ∩ T σ) = j, f j :=
        sum_congr rfl fun σ' h => by rw [(mem_filter.1 h).2]
    _ = #((G.filter fun σ' => r' < #(T σ' ∩ T σ)).filter fun σ' => #(T σ' ∩ T σ) = j) * f j := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((r.choose j * (n - j).factorial ^ (k - 1) : ℕ) : ℝ) * f j := by
        refine mul_le_mul_of_nonneg_right ?_ (hf0 j)
        have h2 := card_overlap hT hσ (hr σ hσ) j
        refine Nat.cast_le.2 (le_trans (card_le_card ?_) h2)
        exact filter_subset_filter _ (filter_subset _ _)
    _ = Real.exp (2 * b) * (n.factorial : ℝ) ^ (k - 1) * term k n r b j := by
        rw [hf]
        simp only []
        rw [hq, pair_ratio hb hjr, term, div_pow]
        have : (n.factorial : ℝ) ^ (k - 1) ≠ 0 := by positivity
        push_cast
        field_simp

/-- The indicator function with real values. -/
noncomputable def ind {α : Type*} (S : Set α) (w : α) : ℝ := S.indicator (fun _ => 1) w

lemma ind_of_mem {α : Type*} {S : Set α} {w : α} (h : w ∈ S) : ind S w = 1 :=
  Set.indicator_of_mem h _

lemma ind_of_notMem {α : Type*} {S : Set α} {w : α} (h : w ∉ S) : ind S w = 0 :=
  Set.indicator_of_notMem h _

lemma ind_nonneg {α : Type*} (S : Set α) (w : α) : 0 ≤ ind S w :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma ind_inter {α : Type*} (S S' : Set α) (w : α) : ind (S ∩ S') w = ind S w * ind S' w := by
  by_cases h : w ∈ S <;> by_cases h' : w ∈ S' <;>
    simp [ind, Set.indicator, h, h']

/-- Sum of the normalised indicators of the partial assignments. -/
lemma avg_pointwise {θ : ℝ} (hθ : 0 < θ) {p : Assignment k n → ℝ} (hp : ∀ σ, 0 ≤ p σ)
    {w : Cell k n → ℝ} (hw : ∀ e, 0 ≤ w e) :
    ∑ σ ∈ G, (p σ)⁻¹ * ind (Low T b σ ∩ Bad G T r' b σ) w ≤
      θ + θ⁻¹ * ∑ σ ∈ G, ∑ σ' ∈ G with r' < #(T σ' ∩ T σ),
        ((p σ * p σ')⁻¹ * ind (Low T b σ ∩ Low T b σ') w) := by
  classical
  let i : Assignment k n → ℝ := fun σ => (p σ)⁻¹ * ind (Low T b σ) w
  have hi0 : ∀ σ, 0 ≤ i σ := fun σ =>
    mul_nonneg (inv_nonneg.2 (hp σ)) (ind_nonneg _ _)
  have e1 : ∀ σ σ', (p σ * p σ')⁻¹ * ind (Low T b σ ∩ Low T b σ') w
      = i σ * i σ' := fun σ σ' => by
    simp only [i, ind_inter, mul_inv]
    ring
  simp only [e1]
  have hR : 0 ≤ θ⁻¹ * ∑ σ ∈ G, ∑ σ' ∈ G with r' < #(T σ' ∩ T σ), i σ * i σ' :=
    mul_nonneg (inv_nonneg.2 hθ.le) (sum_nonneg fun σ _ => sum_nonneg fun σ' _ =>
      mul_nonneg (hi0 σ) (hi0 σ'))
  have e2 : ∀ σ, (p σ)⁻¹ * ind (Low T b σ ∩ Bad G T r' b σ) w ≤ i σ := fun σ => by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hp σ))
    exact Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le_one) _
  rcases le_or_gt (∑ σ ∈ G, i σ) θ with h | h
  · refine (sum_le_sum fun σ _ => e2 σ).trans (h.trans ?_)
    linarith
  · refine le_trans ?_ (le_add_of_nonneg_left hθ.le)
    rw [mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    by_cases hB : w ∈ Low T b σ ∩ Bad G T r' b σ
    · have hz : ∑ σ' ∈ G with ¬ r' < #(T σ' ∩ T σ), i σ' = 0 := by
        refine sum_eq_zero fun σ' h' => ?_
        rw [mem_filter, not_lt] at h'
        have hb' := hB.2 σ' h'.1 h'.2
        have : w ∉ Low T b σ' := fun hl => by
          have hl' : ∑ e ∈ T σ', w e ≤ b := hl
          have := sum_le_sum_of_subset_of_nonneg (f := w) (sdiff_subset (s := T σ') (t := T σ))
            fun e _ _ => hw e
          linarith
        simp [i, ind_of_notMem this]
      have hs : ∑ σ' ∈ G with r' < #(T σ' ∩ T σ), i σ' = ∑ σ' ∈ G, i σ' := by
        rw [← sum_filter_add_sum_filter_not G fun σ' => r' < #(T σ' ∩ T σ), hz, add_zero]
      rw [← mul_sum, hs]
      refine (e2 σ).trans ?_
      calc i σ = θ⁻¹ * (i σ * θ) := by field_simp
        _ ≤ θ⁻¹ * (i σ * ∑ σ' ∈ G, i σ') := by
          have := hi0 σ
          gcongr
    · rw [ind_of_notMem hB, mul_zero]
      exact mul_nonneg (inv_nonneg.2 hθ.le) (sum_nonneg fun σ' _ => mul_nonneg (hi0 σ) (hi0 σ'))

lemma ae_nonneg : ∀ᵐ w ∂costLaw k n, ∀ e, 0 ≤ w e :=
  (pi_ae_pos (E := Cell k n)).mono fun _ h e => (h e).le

lemma integrable_ind {S : Set (Cell k n → ℝ)} (hS : MeasurableSet S) (c : ℝ) :
    Integrable (fun w => c * ind S w) (costLaw k n) :=
  ((integrable_const (1 : ℝ)).indicator hS).const_mul c

lemma integral_ind {S : Set (Cell k n → ℝ)} (hS : MeasurableSet S) (c : ℝ) :
    ∫ w, c * ind S w ∂costLaw k n = c * (costLaw k n).real S := by
  rw [integral_const_mul]
  congr 1
  exact integral_indicator_one hS

lemma integral_left {p : Assignment k n → ℝ} (hp : ∀ σ, p σ = (costLaw k n).real (Low T b σ))
    (hp0 : ∀ σ, 0 < p σ) :
    ∫ w, ∑ σ ∈ G, (p σ)⁻¹ * ind (Low T b σ ∩ Bad G T r' b σ) w ∂costLaw k n
      = ∑ σ ∈ G, (costLaw k n).real (Bad G T r' b σ) := by
  have hI : ∀ σ ∈ G, Integrable (fun w => (p σ)⁻¹ * ind (Low T b σ ∩ Bad G T r' b σ) w)
      (costLaw k n) := fun σ _ =>
    integrable_ind ((measurableSet_Low σ).inter (measurableSet_Bad σ)) _
  rw [integral_finsetSum G hI]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_ind ((measurableSet_Low σ).inter (measurableSet_Bad σ)), Bad_inter_Low, ← hp]
  exact inv_mul_cancel_left₀ (hp0 σ).ne' _

lemma integrable_inner (p : Assignment k n → ℝ) (σ : Assignment k n) :
    Integrable (fun w => ∑ σ' ∈ G with r' < #(T σ' ∩ T σ),
      ((p σ * p σ')⁻¹ * ind (Low T b σ ∩ Low T b σ') w)) (costLaw k n) :=
  integrable_finsetSum _ fun σ' _ =>
    integrable_ind ((measurableSet_Low σ).inter (measurableSet_Low σ')) _

lemma integral_right {p : Assignment k n → ℝ} (hp : ∀ σ, p σ = (costLaw k n).real (Low T b σ))
    {θ B : ℝ} (hθ : 0 < θ)
    (hB : ∀ σ ∈ G, ∑ σ' ∈ G with r' < #(T σ' ∩ T σ), (costLaw k n).real (Low T b σ ∩ Low T b σ') /
        ((costLaw k n).real (Low T b σ) * (costLaw k n).real (Low T b σ')) ≤ B) :
    ∫ w, (θ + θ⁻¹ * ∑ σ ∈ G, ∑ σ' ∈ G with r' < #(T σ' ∩ T σ),
        ((p σ * p σ')⁻¹ * ind (Low T b σ ∩ Low T b σ') w)) ∂costLaw k n
      ≤ θ + θ⁻¹ * (#G * B) := by
  have hI : ∀ σ ∈ G, Integrable (fun w => ∑ σ' ∈ G with r' < #(T σ' ∩ T σ),
      ((p σ * p σ')⁻¹ * ind (Low T b σ ∩ Low T b σ') w)) (costLaw k n) :=
    fun σ _ => integrable_inner p σ
  rw [integral_add (integrable_const _) ((integrable_finsetSum G hI).const_mul _),
    integral_const, integral_const_mul, integral_finsetSum G hI, probReal_univ, one_smul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hθ.le))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun σ hσ => le_trans (le_of_eq ?_) (hB σ hσ)
  rw [integral_finsetSum _ fun σ' _ =>
    integrable_ind ((measurableSet_Low σ).inter (measurableSet_Low σ')) _]
  refine sum_congr rfl fun σ' _ => ?_
  rw [integral_ind ((measurableSet_Low σ).inter (measurableSet_Low σ')), div_eq_inv_mul, hp, hp]

/-- **The fragmentation lemma**, averaged over the family. -/
lemma frag_avg {ζ : ℝ} (hb : 0 < b) (hζ : 0 < ζ) (hG : G.Nonempty) (hT : ∀ σ ∈ G, T σ ⊆ cells σ)
    (hr : ∀ σ ∈ G, #(T σ) = r)
    (hS : Real.exp (2 * b) * (n.factorial : ℝ) ^ (k - 1) * Sfrag k n r r' b ≤ ζ ^ 2 * #G) :
    ∑ σ ∈ G, (costLaw k n).real (Bad G T r' b σ) ≤ 2 * ζ * #G := by
  have hG0 : (0:ℝ) < #G := by exact_mod_cast hG.card_pos
  have hθ0 : 0 < ζ * #G := mul_pos hζ hG0
  have hp0 : ∀ σ, 0 < (costLaw k n).real (Low T b σ) := fun σ => by
    refine lt_of_lt_of_le ?_ (simplex_lower_real (T σ) hb.le)
    have := Real.exp_pos (-b)
    positivity
  have h1 := integral_left (G := G) (T := T) (r' := r') (b := b) (fun σ => rfl) hp0
  have h2 := integral_right (G := G) (T := T) (r' := r') (b := b) (fun σ => rfl) hθ0
    fun σ hσ => (second_moment (r' := r') hb hT hr hσ).trans hS
  have e5 : (ζ * #G)⁻¹ * (#G * (ζ ^ 2 * #G)) = ζ * #G := by field_simp
  rw [e5] at h2
  rw [← h1]
  refine (integral_mono_ae ?_ ?_ ?_).trans (h2.trans (le_of_eq (by ring)))
  · exact integrable_finsetSum _ fun σ _ =>
      integrable_ind ((measurableSet_Low σ).inter (measurableSet_Bad σ)) _
  · exact (integrable_const _).add
      ((integrable_finsetSum G fun σ _ =>
        integrable_inner (fun σ => (costLaw k n).real (Low T b σ)) σ).const_mul _)
  · filter_upwards [ae_nonneg] with w hw
    exact avg_pointwise hθ0 (fun σ => (hp0 σ).le) hw

/-- The members of the family which can be fragmented. -/
noncomputable def goodPart (G : Finset (Assignment k n)) (T : Assignment k n → Finset (Cell k n))
    (r' : ℕ) (b : ℝ) (w : Cell k n → ℝ) : Finset (Assignment k n) := by
  classical exact G.filter fun σ => w ∉ Bad G T r' b σ

/-- Markov: with probability at least `1 - η`, a proportion `1 - η` of the family remains. -/
lemma goodPart_prob {η : ℝ} (hb : 0 < b) (hη : 0 < η) (hG : G.Nonempty)
    (hT : ∀ σ ∈ G, T σ ⊆ cells σ) (hr : ∀ σ ∈ G, #(T σ) = r)
    (hS : Real.exp (2 * b) * (n.factorial : ℝ) ^ (k - 1) * Sfrag k n r r' b ≤ η ^ 4 / 4 * #G) :
    (costLaw k n).real {w | (#(goodPart G T r' b w) : ℝ) < (1 - η) * #G} ≤ η := by
  classical
  have hG0 : (0:ℝ) < #G := by exact_mod_cast hG.card_pos
  have h := frag_avg (ζ := η ^ 2 / 2) hb (by positivity) hG hT hr (hS.trans (le_of_eq (by ring)))
  set f : (Cell k n → ℝ) → ℝ := fun w => ∑ σ ∈ G, 1 * ind (Bad G T r' b σ) w
    with hf
  have hfi : Integrable f (costLaw k n) :=
    integrable_finsetSum _ fun σ _ => integrable_ind (measurableSet_Bad σ) 1
  have hf0 : ∀ w, 0 ≤ f w := fun w => sum_nonneg fun σ _ =>
    mul_nonneg zero_le_one (ind_nonneg _ _)
  have hfint : ∫ w, f w ∂costLaw k n = ∑ σ ∈ G, (costLaw k n).real (Bad G T r' b σ) := by
    rw [hf, integral_finsetSum _ fun σ _ => integrable_ind (measurableSet_Bad σ) 1]
    exact sum_congr rfl fun σ _ => by rw [integral_ind (measurableSet_Bad σ), one_mul]
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf0) hfi (η * #G)
  rw [hfint] at hM
  have hsub : {w | (#(goodPart G T r' b w) : ℝ) < (1 - η) * #G} ⊆ {w | η * #G ≤ f w} := by
    intro w hw
    have hw' : (#(goodPart G T r' b w) : ℝ) < (1 - η) * #G := hw
    have e : f w = #G - #(goodPart G T r' b w) := by
      have h1 : f w = #(G.filter fun σ => w ∈ Bad G T r' b σ) := by
        rw [hf, card_filter]; push_cast
        refine sum_congr rfl fun σ _ => ?_
        simp [ind, Set.indicator]
      have h2 := card_filter_add_card_filter_not (s := G) fun σ => w ∈ Bad G T r' b σ
      have h3 : goodPart G T r' b w = G.filter fun σ => ¬ w ∈ Bad G T r' b σ := by
        unfold goodPart; congr
      rw [h1, h3, ← h2]; push_cast; ring
    change η * #G ≤ f w
    rw [e]; linarith
  refine (measureReal_mono hsub).trans ?_
  have hpos : 0 < η * #G := by positivity
  refine le_of_mul_le_mul_left (hM.trans (h.trans (le_of_eq ?_))) hpos
  ring

end MultiIndex
