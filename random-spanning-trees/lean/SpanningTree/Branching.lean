module

public import SpanningTree.Statement

/-!
# The generating function of the branching process with types

`genF G m s o = E s^|T|` satisfies `F o = s * exp (-m * ∑_{w ~ o} (1 - F w))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal

namespace SpanningTree

universe u
variable {V : Type u} [Fintype V]

/-! ## Decomposition at the first individual -/

/-- The process below the child `c` of the first individual. -/
def sub (c : V × ℕ) (ξ : List (V × ℕ) → V → ℕ) : List (V × ℕ) → V → ℕ := fun a => ξ (a ++ [c])

lemma typeOf_append (o : V) (a : List (V × ℕ)) (c : V × ℕ) :
    typeOf o (a ++ [c]) = typeOf c.1 a := by
  cases a with
  | nil => rfl
  | cons b a => rfl

lemma born_append (G : SimpleGraph V) (o : V) (ξ : List (V × ℕ) → V → ℕ) (c : V × ℕ)
    (a : List (V × ℕ)) :
    Born G o ξ (a ++ [c]) ↔ (G.Adj o c.1 ∧ c.2 < ξ [] c.1) ∧ Born G c.1 (sub c ξ) a := by
  induction a with
  | nil => obtain ⟨w, i⟩ := c; simp [Born, typeOf]
  | cons b a ih =>
    obtain ⟨w, i⟩ := b
    rw [List.cons_append]
    simp only [Born]
    rw [ih, typeOf_append]
    simp only [sub]
    tauto

/-- Children of the first individual. -/
noncomputable def kids (G : SimpleGraph V) (o : V) (k : V → ℕ) : Finset (V × ℕ) :=
  ((Finset.univ.filter (G.Adj o)).sigma fun w => Finset.range (k w)).map
    (Equiv.sigmaEquivProd V ℕ).toEmbedding

lemma mem_kids {G : SimpleGraph V} {o : V} {k : V → ℕ} {c : V × ℕ} :
    c ∈ kids G o k ↔ G.Adj o c.1 ∧ c.2 < k c.1 := by
  unfold kids
  rw [Finset.mem_map_equiv]
  simp

lemma prod_kids (G : SimpleGraph V) (o : V) (k : V → ℕ) (f : V → ℝ) :
    ∏ c ∈ kids G o k, f c.1 = ∏ w, if G.Adj o w then f w ^ k w else 1 := by
  unfold kids
  rw [Finset.prod_map, Finset.prod_sigma, Finset.prod_filter]
  refine Finset.prod_congr rfl fun w _ => ?_
  split_ifs
  · simp
  · rfl

lemma born_set (G : SimpleGraph V) (o : V) (ξ : List (V × ℕ) → V → ℕ) :
    {a | Born G o ξ a} = {[]} ∪ ⋃ c ∈ kids G o (ξ []),
      (fun a => a ++ [c]) '' {a | Born G c.1 (sub c ξ) a} := by
  ext a
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image,
    exists_prop]
  rcases List.eq_nil_or_concat a with rfl | ⟨b, c, rfl⟩
  · simp [Born]
  · simp only [List.concat_eq_append]
    rw [born_append]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨c, mem_kids.2 h1, b, h2, rfl⟩
    · rintro (h | ⟨c', h1, b', h2, h3⟩)
      · simp at h
      · obtain ⟨rfl, h4⟩ := List.append_inj' h3 rfl
        obtain rfl : c' = c := by simpa using h4
        exact ⟨mem_kids.1 h1, h2⟩

/-- `s ^ n`, with value `0` at `n = ∞`. -/
noncomputable def pw (s : ℝ) (n : ℕ∞) : ℝ := if n = ⊤ then 0 else s ^ n.toNat

lemma pw_add (s : ℝ) (a b : ℕ∞) : pw s (a + b) = pw s a * pw s b := by
  unfold pw
  by_cases ha : a = ⊤
  · simp [ha]
  · by_cases hb : b = ⊤
    · simp [hb]
    · have : a + b ≠ ⊤ := by simp [ha, hb]
      simp only [ha, hb, this, if_false, ENat.toNat_add ha hb, pow_add]

lemma pw_nonneg {s : ℝ} (h0 : 0 ≤ s) (n : ℕ∞) : 0 ≤ pw s n := by unfold pw; split_ifs <;> positivity

lemma pw_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℕ∞) : pw s n ≤ 1 := by
  unfold pw; split_ifs
  · exact zero_le_one
  · exact pow_le_one₀ h0 h1

lemma pw_biUnion {α ι : Type*} (s : ℝ) (K : Finset ι) (S : ι → Set α)
    (hS : (K : Set ι).PairwiseDisjoint S) :
    pw s (⋃ c ∈ K, S c).encard = ∏ c ∈ K, pw s (S c).encard := by
  induction K using Finset.induction_on with
  | empty => simp [pw]
  | insert c K hc ih =>
    rw [Finset.prod_insert hc, Finset.set_biUnion_insert, Set.encard_union_eq, pw_add,
      ih (hS.subset (by simp))]
    refine Set.disjoint_iUnion₂_right.2 fun c' hc' => ?_
    exact hS (by simp) (by simp [hc']) fun h => hc (h ▸ hc')

lemma pw_totalSize (G : SimpleGraph V) (o : V) (ξ : List (V × ℕ) → V → ℕ) (s : ℝ) :
    pw s (totalSize G o ξ)
      = s * ∏ c ∈ kids G o (ξ []), pw s (totalSize G c.1 (sub c ξ)) := by
  have hinj : ∀ c : V × ℕ, Function.Injective fun a : List (V × ℕ) => a ++ [c] :=
    fun c => List.append_left_injective [c]
  unfold totalSize
  rw [born_set, Set.encard_union_eq, pw_add, Set.encard_singleton, pw_biUnion]
  · congr 1
    · simp [pw]
    · exact Finset.prod_congr rfl fun c _ => by rw [(hinj c).encard_image]
  · intro c _ c' _ hcc'
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    have := (List.append_inj' h rfl).2
    exact hcc' (by simpa using this.symm)
  · refine Set.disjoint_left.2 ?_
    rintro a ha h
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp at h

/-! ## Laws -/

/-- Law of the numbers of children of one individual. -/
noncomputable def oneLaw (V : Type u) [Fintype V] (m : ℝ≥0) : Measure (V → ℕ) :=
  Measure.pi fun _ => poissonMeasure m

instance (m : ℝ≥0) : IsProbabilityMeasure (oneLaw V m) := by unfold oneLaw; infer_instance

lemma childLaw_eq (m : ℝ≥0) :
    childLaw V m = Measure.infinitePi fun _ : List (V × ℕ) => oneLaw V m := rfl

instance (m : ℝ≥0) : IsProbabilityMeasure (childLaw V m) := by rw [childLaw_eq]; infer_instance

lemma measurable_sub (c : V × ℕ) : Measurable (sub (V := V) c) :=
  measurable_pi_iff.2 fun a => measurable_pi_apply (a ++ [c])

lemma map_subs (m : ℝ≥0) : (childLaw V m).map (fun ξ (c : V × ℕ) => sub c ξ)
    = Measure.infinitePi fun _ : V × ℕ => childLaw V m := by
  let f : (V × ℕ) × List (V × ℕ) → List (V × ℕ) := fun p => p.2 ++ [p.1]
  have hf : Function.Injective f := by
    rintro ⟨c, a⟩ ⟨c', a'⟩ h
    have h := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.2 h.1
  have h1 := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : List (V × ℕ) => oneLaw V m) hf
  have h2 := Measure.infinitePi_map_curry (ι := V × ℕ) (κ := List (V × ℕ)) (X := V → ℕ)
    (μ := fun _ _ => oneLaw V m)
  have h3 : (fun (ξ : List (V × ℕ) → V → ℕ) (c : V × ℕ) => sub c ξ)
      = (MeasurableEquiv.curry (V × ℕ) (List (V × ℕ)) (V → ℕ)) ∘ fun ξ i => ξ (f i) := by
    funext ξ c a; rfl
  have hm : Measurable fun (ξ : List (V × ℕ) → V → ℕ) (i : (V × ℕ) × List (V × ℕ)) => ξ (f i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h4 := Measure.map_map (μ := childLaw V m)
    (MeasurableEquiv.measurable (MeasurableEquiv.curry (V × ℕ) (List (V × ℕ)) (V → ℕ))) hm
  rw [h3]
  refine h4.symm.trans ?_
  rw [childLaw_eq, h1]
  exact h2

lemma measurable_family {Ω : Type*} [MeasurableSpace Ω] (X : List (V × ℕ) → Ω → V → ℕ)
    (h : ∀ a, a ≠ [] → Measurable (X a)) :
    Measurable fun ω (c : V × ℕ) (a : List (V × ℕ)) => X (a ++ [c]) ω :=
  measurable_pi_iff.2 fun c => measurable_pi_iff.2 fun a => h _ (by simp)

lemma indep_root (m : ℝ≥0) :
    IndepFun (fun ξ : List (V × ℕ) → V → ℕ => ξ []) (fun ξ (c : V × ℕ) => sub c ξ)
      (childLaw V m) := by
  have h1 : iIndepFun (fun (a : List (V × ℕ)) (ξ : List (V × ℕ) → V → ℕ) => ξ a) (childLaw V m) :=
    iIndepFun_infinitePi (P := fun _ : List (V × ℕ) => oneLaw V m) (X := fun _ x => x)
      (fun _ => measurable_id)
  have h2 := indep_iSup_of_disjoint (fun a => (measurable_pi_apply a).comap_le) h1
    (S := {[]}) (T := {[]}ᶜ) disjoint_compl_right
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h2 ?_) ?_
  · exact le_iSup₂_of_le [] (Set.mem_singleton _) le_rfl
  · rw [← measurable_iff_comap_le]
    refine @measurable_family V _ _ (_) (fun a (ξ : List (V × ℕ) → V → ℕ) => ξ a) fun a ha => ?_
    rw [measurable_iff_comap_le]
    exact le_iSup₂_of_le a (by simpa using ha) le_rfl

lemma measurable_totalSize (G : SimpleGraph V) (o : V) : Measurable (totalSize G o) := by
  refine measurable_encard.comp (measurable_set_iff.2 fun a => ?_)
  have : MeasurableSet {ξ : List (V × ℕ) → V → ℕ | Born G o ξ a} := by
    induction a with
    | nil => simp [Born]
    | cons b a ih =>
      obtain ⟨w, i⟩ := b
      simp only [Born]
      change MeasurableSet ({ξ : List (V × ℕ) → V → ℕ | Born G o ξ a} ∩
        ({_ξ | G.Adj (typeOf o a) w} ∩ {ξ | i < ξ a w}))
      refine ih.inter ((MeasurableSet.const _).inter ?_)
      exact measurableSet_lt measurable_const ((measurable_pi_apply w).comp (measurable_pi_apply a))
  exact measurable_mem.2 this

/-- `E s^|T|`. -/
noncomputable def genF (G : SimpleGraph V) (m : ℝ≥0) (s : ℝ) (o : V) : ℝ :=
  ∫ ξ, pw s (totalSize G o ξ) ∂(childLaw V m)

lemma measurable_pw_size (G : SimpleGraph V) (s : ℝ) (o : V) :
    Measurable fun ξ => pw s (totalSize G o ξ) :=
  (Measurable.of_discrete (f := pw s)).comp (measurable_totalSize G o)

lemma integrable_pw_size (G : SimpleGraph V) (m : ℝ≥0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (o : V) :
    Integrable (fun ξ => pw s (totalSize G o ξ)) (childLaw V m) :=
  Integrable.of_bound (measurable_pw_size G s o).aestronglyMeasurable 1 (ae_of_all _ fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pw_nonneg h0 _)]; exact pw_le_one h0 h1 _)

lemma genF_nonneg (G : SimpleGraph V) (m : ℝ≥0) {s : ℝ} (h0 : 0 ≤ s) (o : V) :
    0 ≤ genF G m s o := integral_nonneg fun _ => pw_nonneg h0 _

lemma genF_le_one (G : SimpleGraph V) (m : ℝ≥0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (o : V) :
    genF G m s o ≤ 1 := by
  have := integral_mono (integrable_pw_size G m h0 h1 o) (integrable_const 1)
    fun ξ => pw_le_one h0 h1 (totalSize G o ξ)
  simpa [genF] using this

lemma poisson_pgf (m : ℝ≥0) (z : ℝ) : ∫ n, z ^ n ∂(poissonMeasure m) = Real.exp (-(m * (1 - z))) := by
  rw [integral_poissonMeasure]
  have h1 : ∀ n : ℕ, (Real.exp (-m) * (m : ℝ) ^ n / (n.factorial : ℝ)) • z ^ n
      = Real.exp (-m) * ((m * z) ^ n / n.factorial) := by
    intro n; rw [smul_eq_mul, mul_pow]; ring
  simp_rw [h1]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((m : ℝ) * z)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1; ring

lemma integral_prod_kids (m : ℝ≥0) (K : Finset (V × ℕ))
    (h : V × ℕ → (List (V × ℕ) → V → ℕ) → ℝ) (hm : ∀ c, Measurable (h c)) :
    ∫ θ, ∏ c ∈ K, h c (θ c) ∂(Measure.infinitePi fun _ : V × ℕ => childLaw V m)
      = ∏ c ∈ K, ∫ ξ, h c ξ ∂(childLaw V m) := by
  have h1 : ∀ θ : V × ℕ → List (V × ℕ) → V → ℕ, ∏ c ∈ K, h c (θ c)
      = (fun y : K → List (V × ℕ) → V → ℕ => ∏ c : K, h c (y c)) (K.restrict θ) := by
    intro θ
    simp only [Finset.restrict]
    exact (Finset.prod_coe_sort K fun c => h c (θ c)).symm
  simp_rw [h1]
  have hmm : Measurable fun y : K → List (V × ℕ) → V → ℕ => ∏ c : K, h c (y c) :=
    Finset.measurable_fun_prod _ fun c _ => (hm c).comp (measurable_pi_apply c)
  rw [integral_restrict_infinitePi (μ := fun _ : V × ℕ => childLaw V m) hmm.aestronglyMeasurable,
    integral_fintype_prod_eq_prod (fun (c : K) => h c)]
  exact Finset.prod_coe_sort K fun c => ∫ ξ, h c ξ ∂(childLaw V m)

/-- The equation of the branching process. -/
theorem genF_eq (G : SimpleGraph V) (m : ℝ≥0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (o : V) :
    genF G m s o = s * Real.exp (-(m * ∑ w, if G.Adj o w then 1 - genF G m s w else 0)) := by
  let Θ := V × ℕ → List (V × ℕ) → V → ℕ
  let H : (V → ℕ) × Θ → ℝ := fun q => s * ∏ c ∈ kids G o q.1, pw s (totalSize G c.1 (q.2 c))
  have hH : Measurable H := by
    refine measurable_from_prod_countable_right fun k => ?_
    change Measurable fun θ : Θ => s * ∏ c ∈ kids G o k, pw s (totalSize G c.1 (θ c))
    refine measurable_const.mul (Finset.measurable_fun_prod _ fun c _ => ?_)
    exact (measurable_pw_size G s c.1).comp (measurable_pi_apply c)
  have hbd : ∀ q, ‖H q‖ ≤ 1 := by
    intro q
    have a1 : 0 ≤ ∏ c ∈ kids G o q.1, pw s (totalSize G c.1 (q.2 c)) :=
      Finset.prod_nonneg fun c _ => pw_nonneg h0 _
    have a2 : ∏ c ∈ kids G o q.1, pw s (totalSize G c.1 (q.2 c)) ≤ 1 :=
      Finset.prod_le_one₀ (fun c _ => pw_nonneg h0 _) fun c _ => pw_le_one h0 h1 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 a1)]
    exact mul_le_one₀ h1 a1 a2
  have hmap : (childLaw V m).map (fun ξ => ((ξ [], fun c => sub c ξ) : (V → ℕ) × Θ))
      = (oneLaw V m).prod (Measure.infinitePi fun _ : V × ℕ => childLaw V m) := by
    have mr : Measurable fun ξ : List (V × ℕ) → V → ℕ => ξ [] := measurable_pi_apply _
    have ms : Measurable fun (ξ : List (V × ℕ) → V → ℕ) (c : V × ℕ) => sub c ξ :=
      measurable_pi_iff.2 fun c => measurable_sub c
    rw [(indepFun_iff_map_prod_eq_prod_map_map mr.aemeasurable ms.aemeasurable).1 (indep_root m),
      map_subs]
    congr 1
    exact Measure.infinitePi_map_eval (fun _ : List (V × ℕ) => oneLaw V m) []
  have e1 : genF G m s o = ∫ q, H q
      ∂((oneLaw V m).prod (Measure.infinitePi fun _ : V × ℕ => childLaw V m)) := by
    rw [← hmap, integral_map]
    · unfold genF
      exact integral_congr_ae (ae_of_all _ fun ξ => pw_totalSize G o ξ s)
    · exact ((measurable_pi_apply _).prodMk
        (measurable_pi_iff.2 fun c => measurable_sub c)).aemeasurable
    · exact hH.aestronglyMeasurable
  have hint : Integrable H
      ((oneLaw V m).prod (Measure.infinitePi fun _ : V × ℕ => childLaw V m)) :=
    Integrable.of_bound hH.aestronglyMeasurable 1 (ae_of_all _ hbd)
  rw [e1, integral_prod _ hint]
  have e2 : ∀ k : V → ℕ, ∫ θ, H (k, θ) ∂(Measure.infinitePi fun _ : V × ℕ => childLaw V m)
      = s * ∏ w, if G.Adj o w then genF G m s w ^ k w else 1 := by
    intro k
    change ∫ θ : Θ, s * ∏ c ∈ kids G o k, pw s (totalSize G c.1 (θ c)) ∂_ = _
    rw [integral_const_mul, integral_prod_kids m (kids G o k)
      (fun c ξ => pw s (totalSize G c.1 ξ)) (fun c => measurable_pw_size G s c.1),
      ← prod_kids G o k (genF G m s)]
    rfl
  refine (integral_congr_ae (ae_of_all _ e2)).trans ?_
  rw [integral_const_mul]
  congr 1
  unfold oneLaw
  rw [integral_fintype_prod_eq_prod
    (fun (w : V) (k : ℕ) => if G.Adj o w then genF G m s w ^ k else 1), Finset.mul_sum,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  split_ifs
  · exact poisson_pgf m _
  · simp

/-! ## Comparison principle -/

/-- A subsolution is below a supersolution. -/
lemma comparison (G : SimpleGraph V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {y : ℝ} (hy : 0 ≤ y)
    {U W : V → ℝ} (hU1 : ∀ v, U v ≤ 1) (hW1 : ∀ v, W v < 1)
    (hU : ∀ v, U v ≤ s * Real.exp (-(y * ∑ w, if G.Adj v w then 1 - U w else 0)))
    (hW : ∀ v, s * Real.exp (-(y * ∑ w, if G.Adj v w then 1 - W w else 0)) ≤ W v) (v : V) :
    U v ≤ W v := by
  have : Nonempty V := ⟨v⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_max fun v => (U v - W v) / (1 - W v)
  set r := (U v₀ - W v₀) / (1 - W v₀) with hr
  have hle : ∀ w, U w - W w ≤ r * (1 - W w) := fun w =>
    (div_le_iff₀ (sub_pos.2 (hW1 w))).1 (hv₀ w)
  by_contra hcon
  push Not at hcon
  have hr0 : 0 < r := by
    have : 0 < (U v - W v) / (1 - W v) := div_pos (by linarith) (sub_pos.2 (hW1 v))
    exact this.trans_le (hv₀ v)
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (sub_pos.2 (hW1 v₀))]; linarith [hU1 v₀]
  set X := ∑ w, if G.Adj v₀ w then 1 - W w else 0 with hX
  have a1 : (1 - r) * X ≤ ∑ w, if G.Adj v₀ w then 1 - U w else 0 := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · linarith [hle w]
    · simp
  have a2 : Real.exp (-(y * ∑ w, if G.Adj v₀ w then 1 - U w else 0))
      ≤ (1 - r) * Real.exp (-(y * X)) + r := by
    have c1 := convexOn_exp.2 (Set.mem_univ (-(y * X))) (Set.mem_univ 0) (sub_nonneg.2 hr1) hr0.le
      (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at c1
    refine le_trans (Real.exp_le_exp.2 ?_) c1
    nlinarith [mul_le_mul_of_nonneg_left a1 hy]
  have a3 := (hU v₀).trans (mul_le_mul_of_nonneg_left a2 h0)
  have a4 := mul_le_mul_of_nonneg_left (hW v₀) (sub_nonneg.2 hr1)
  have a5 : U v₀ - W v₀ = r * (1 - W v₀) := by
    rw [hr]; have := (sub_pos.2 (hW1 v₀)).ne'; field_simp
  have a6 : r * s < r * 1 := mul_lt_mul_of_pos_left h1 hr0
  nlinarith

end SpanningTree
