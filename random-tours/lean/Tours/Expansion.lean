module

public import Tours.Symmetry

/-!
# Expansion of the cheapest arcs (Lemma 5.1, first part)

The array has `k` layers, and `J` contains the cheapest arcs of every row and column in every
layer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Tours

/-! ## The position of the minimum -/

/-- All the positions of the minimum lie in `T`. -/
def minIn {n : ℕ} (T : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {z | ∀ v, (∀ v', z v ≤ z v') → v ∈ T}

lemma measurableSet_minIn {n : ℕ} (T : Finset (Fin n)) : MeasurableSet (minIn T) := by
  have : minIn T = ⋂ v, (if v ∈ T then Set.univ else (⋂ v', {z | z v ≤ z v'})ᶜ) := by
    ext z
    simp only [minIn, Set.mem_setOf_eq, Set.mem_iInter]
    refine forall_congr' fun v => ?_
    by_cases h : v ∈ T
    · simp [h]
    · simp [h]
  rw [this]
  refine MeasurableSet.iInter fun v => ?_
  split_ifs
  · exact MeasurableSet.univ
  · refine MeasurableSet.compl (MeasurableSet.iInter fun v' => ?_)
    exact measurableSet_le (measurable_pi_apply v) (measurable_pi_apply v')

lemma minIn_prob {n : ℕ} (hn : 0 < n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (T : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => ν).real (minIn T) ≤ (#T : ℝ) / n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  set P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => ν
  -- translates of `T`
  set E : Fin n → Set (Fin n → ℝ) := fun i => (fun z v => z (v + i)) ⁻¹' minIn T with hE
  have hmp : ∀ i, MeasurePreserving (fun (z : Fin n → ℝ) v => z (v + i)) P P := fun i =>
    mp_inj ν (add_left_injective i)
  have hEm : ∀ i, MeasurableSet (E i) := fun i => (hmp i).measurable (measurableSet_minIn T)
  have hEp : ∀ i, P.real (E i) = P.real (minIn T) := fun i => by
    rw [measureReal_def, measureReal_def,
      (hmp i).measure_preimage (measurableSet_minIn T).nullMeasurableSet]
  have hpt : ∀ z, ∑ i, (E i).indicator (fun _ => (1:ℝ)) z ≤ #T := by
    intro z
    obtain ⟨v₀, -, hv₀⟩ := exists_min_image univ z univ_nonempty
    have h1 : ∀ i, (E i).indicator (fun _ => (1:ℝ)) z ≤ if v₀ - i ∈ T then 1 else 0 := by
      intro i
      refine indicator_const_le (fun h => ?_) (by split_ifs <;> norm_num)
      have := h (v₀ - i) fun v' => by simp only [sub_add_cancel]; exact hv₀ _ (mem_univ _)
      rw [if_pos this]
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [sum_boole]
    have : #{i | v₀ - i ∈ T} ≤ #T :=
      card_le_card_of_injOn (fun i => v₀ - i) (fun i hi => by simpa using hi)
        (sub_right_injective (b := v₀)).injOn
    exact_mod_cast this
  have h2 : ∑ i, P.real (E i) ≤ #T := by
    have h3 : ∀ i, P.real (E i) = ∫ z, (E i).indicator (fun _ => (1:ℝ)) z ∂P := fun i => by
      rw [integral_indicator_const _ (hEm i)]; simp
    simp_rw [h3]
    rw [← integral_finsetSum _ fun i _ => (integrable_const _).indicator (hEm i)]
    refine (integral_mono (integrable_finsetSum _ fun i _ =>
      (integrable_const _).indicator (hEm i)) (integrable_const (#T : ℝ)) hpt).trans ?_
    simp
  simp_rw [hEp] at h2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn', mul_comm]; exact h2

variable {n k : ℕ}

/-- For the rows in `R`, all the minima in all the layers lie in `T`. -/
def rowsIn (k : ℕ) (R T : Finset (Fin n)) : Set (Fin k × Fin n × Fin n → ℝ) :=
  {y | ∀ ℓ, ∀ u ∈ R, (fun v => y (ℓ, u, v)) ∈ minIn T}

def colsIn (k : ℕ) (R T : Finset (Fin n)) : Set (Fin k × Fin n × Fin n → ℝ) :=
  {y | ∀ ℓ, ∀ u ∈ R, (fun v => y (ℓ, v, u)) ∈ minIn T}

lemma mp_curry {A B : Type*} [Fintype A] [Fintype B] (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (x : A → B → ℝ) (e : A × B) => x e.1 e.2)
      (Measure.pi fun _ => Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hm : Measurable fun (x : A → B → ℝ) (e : A × B) => x e.1 e.2 := by fun_prop
  refine ⟨hm, (Measure.pi_eq (μ := fun _ : A × B => ν) fun s hs => ?_).symm⟩
  have hpre : (fun (x : A → B → ℝ) (e : A × B) => x e.1 e.2) ⁻¹' Set.pi Set.univ s
      = Set.pi Set.univ fun i => Set.pi Set.univ fun j => s (i, j) := by ext x; simp [Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

lemma measurableSet_rowsIn (R T : Finset (Fin n)) : MeasurableSet (rowsIn k R T) := by
  have : rowsIn k R T = ⋂ ℓ, ⋂ u ∈ R, {y | (fun v => y (ℓ, u, v)) ∈ minIn T} := by
    ext y; simp [rowsIn]
  rw [this]
  refine MeasurableSet.iInter fun ℓ => Finset.measurableSet_biInter _ fun u _ => ?_
  have hm : Measurable fun (y : Fin k × Fin n × Fin n → ℝ) (v : Fin n) => y (ℓ, u, v) := by
    fun_prop
  exact hm (measurableSet_minIn T)

lemma rowsIn_prob (hn : 0 < n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (R T : Finset (Fin n)) :
    (Measure.pi fun _ : Fin k × Fin n × Fin n => ν).real (rowsIn k R T)
      ≤ ((#T : ℝ) / n) ^ (k * #R) := by
  classical
  -- regroup the entries by rows
  have h1 : MeasurePreserving (fun (x : (Fin k × Fin n) × Fin n → ℝ) (e : Fin k × Fin n × Fin n) =>
      x ((e.1, e.2.1), e.2.2)) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
    mp_inj ν (g := fun e : Fin k × Fin n × Fin n => ((e.1, e.2.1), e.2.2)) (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1 h2 h3; rfl)
  have hmp := h1.comp (mp_curry (A := Fin k × Fin n) (B := Fin n) ν)
  rw [measureReal_def, ← hmp.measure_preimage (measurableSet_rowsIn R T).nullMeasurableSet]
  have hpre : ((fun (x : (Fin k × Fin n) × Fin n → ℝ) (e : Fin k × Fin n × Fin n) =>
      x ((e.1, e.2.1), e.2.2)) ∘ fun (x : (Fin k × Fin n) → Fin n → ℝ) e => x e.1 e.2) ⁻¹'
        rowsIn k R T
      = Set.pi Set.univ fun i : Fin k × Fin n => if i.2 ∈ R then minIn T else Set.univ := by
    ext x
    simp only [Set.mem_preimage, rowsIn, Set.mem_setOf_eq, Function.comp_apply, Set.mem_univ_pi,
      Prod.forall]
    refine forall_congr' fun ℓ => forall_congr' fun u => ?_
    by_cases h : u ∈ R
    · simp only [h, forall_true_left, if_true]
    · simp [h]
  rw [hpre, Measure.pi_pi, ENNReal.toReal_prod]
  have h2 : ∀ i : Fin k × Fin n,
      ((Measure.pi fun _ : Fin n => ν) (if i.2 ∈ R then minIn T else Set.univ)).toReal
        ≤ if i.2 ∈ R then (#T : ℝ) / n else 1 := by
    intro i
    split_ifs
    · exact minIn_prob hn ν T
    · simp
  refine (prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => h2 i).trans (le_of_eq ?_)
  rw [Fintype.prod_prod_type]
  simp only [prod_ite_mem, univ_inter, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

lemma colsIn_prob (hn : 0 < n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (R T : Finset (Fin n)) :
    (Measure.pi fun _ : Fin k × Fin n × Fin n => ν).real (colsIn k R T)
      ≤ ((#T : ℝ) / n) ^ (k * #R) := by
  have hmp : MeasurePreserving (fun (y : Fin k × Fin n × Fin n → ℝ)
      (e : Fin k × Fin n × Fin n) => y (e.1, e.2.2, e.2.1)) (Measure.pi fun _ => ν)
      (Measure.pi fun _ => ν) :=
    mp_inj ν (g := fun e : Fin k × Fin n × Fin n => (e.1, e.2.2, e.2.1)) (by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3; rfl)
  have h1 := rowsIn_prob (k := k) hn ν R T
  rw [measureReal_def, ← hmp.measure_preimage (measurableSet_rowsIn R T).nullMeasurableSet] at h1
  exact h1

/-! ## The union bound -/

lemma choose_le_exp (n j : ℕ) (hj : 0 < j) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * n / j) ^ j := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have h1 : (n.choose j : ℝ) ≤ (n:ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j n
  have h2 := Real.pow_div_factorial_le_exp (j:ℝ) hj'.le j
  have h3 : (1:ℝ) / (j.factorial : ℝ) ≤ Real.exp 1 ^ j / (j:ℝ) ^ j := by
    rw [le_div_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one]
    calc _ = (j:ℝ) ^ j / (j.factorial : ℝ) := by ring
      _ ≤ _ := h2
  calc (n.choose j : ℝ) ≤ (n:ℝ) ^ j * (1 / (j.factorial : ℝ)) := by rw [mul_one_div]; exact h1
    _ ≤ (n:ℝ) ^ j * (Real.exp 1 ^ j / (j:ℝ) ^ j) := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; ring

/-- `(j/n)^j ≤ 1/n` for `1 ≤ j ≤ n/2`. -/
lemma ratio_pow_le {n j : ℕ} (hj : 1 ≤ j) (hjn : 2 * j ≤ n) : ((j:ℝ) / n) ^ j ≤ 1 / n := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (j:ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn' (by norm_num)]; exact_mod_cast (by omega : j * 2 ≤ 1 * n)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h2 : (((i+1 : ℕ):ℝ) / n) ^ i ≤ (1/2) ^ i := pow_le_pow_left₀ (by positivity) h1 i
  have h3 : ((i+1 : ℕ):ℝ) * (1/2:ℝ) ^ i ≤ 1 := by
    have h4 : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
    have h5 : ((i+1 : ℕ):ℝ) ≤ 2 ^ i := by exact_mod_cast h4
    calc _ ≤ (2:ℝ) ^ i * (1/2:ℝ) ^ i := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  rw [pow_succ]
  calc _ ≤ (1/2:ℝ) ^ i * (((i+1 : ℕ):ℝ) / n) := by gcongr
    _ = ((i+1 : ℕ):ℝ) * (1/2:ℝ) ^ i / n := by ring
    _ ≤ _ := by gcongr

/-- The term of the union bound, with `k = 5 + 2K` layers. -/
lemma union_term {n j K : ℕ} (hj : 1 ≤ j) (hjn : 100 * j ≤ n) (hK : 8 ≤ K) :
    (n.choose j : ℝ) * (n.choose (4 * j) : ℝ) * (((4 * j : ℕ):ℝ) / n) ^ ((5 + 2 * K) * j)
      ≤ (1/2) ^ j * (1 / (n:ℝ)) ^ K := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x : ℝ := (j:ℝ) / n with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1/100 := by
    rw [hx, div_le_div_iff₀ hn' (by norm_num)]; exact_mod_cast (by omega : j * 100 ≤ 1 * n)
  have e1 : (n.choose j : ℝ) ≤ (Real.exp 1 * x⁻¹) ^ j := by
    refine (choose_le_exp n j hj).trans_eq ?_
    rw [hx, inv_div, mul_div_assoc]
  have e2 : (n.choose (4 * j) : ℝ) ≤ ((Real.exp 1 * x⁻¹) ^ 4) ^ j := by
    refine (choose_le_exp n (4*j) (by omega)).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [hx, inv_div, mul_div_assoc]
    push_cast
    gcongr
    linarith
  have e3 : ((4 * j : ℕ):ℝ) / n = 4 * x := by rw [hx]; push_cast; ring
  rw [e3, pow_mul]
  have he : Real.exp 1 ^ 5 ≤ 3 ^ 5 := by
    have := Real.exp_one_lt_d9
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 5
  have hbase : (Real.exp 1 * x⁻¹) * (Real.exp 1 * x⁻¹) ^ 4 * (4 * x) ^ (5 + 2 * K)
      ≤ 1/2 * x ^ K := by
    have h1 : (Real.exp 1 * x⁻¹) * (Real.exp 1 * x⁻¹) ^ 4 * (4 * x) ^ (5 + 2 * K)
        = Real.exp 1 ^ 5 * 4 ^ 5 * (16 * x) ^ K * x ^ K := by
      rw [pow_add (4 * x), pow_mul (4 * x)]
      have : (4 * x) ^ 2 = 16 * x * x := by ring
      rw [this, mul_pow (16 * x) x]
      field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : (16 * x) ^ K ≤ (16/100:ℝ) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h3 : (16/100:ℝ) ^ K ≤ (16/100:ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
    calc _ ≤ 3 ^ 5 * 4 ^ 5 * (16/100:ℝ) ^ 8 := by gcongr; exact h2.trans h3
      _ ≤ 1/2 := by norm_num
  calc _ ≤ (Real.exp 1 * x⁻¹) ^ j * ((Real.exp 1 * x⁻¹) ^ 4) ^ j * ((4 * x) ^ (5 + 2 * K)) ^ j := by
        gcongr
    _ = ((Real.exp 1 * x⁻¹) * (Real.exp 1 * x⁻¹) ^ 4 * (4 * x) ^ (5 + 2 * K)) ^ j := by
        rw [mul_pow (_ * _) (_ ^ (5 + 2 * K)) j, mul_pow (Real.exp 1 * x⁻¹) (_ ^ 4) j]
    _ ≤ (1/2 * x ^ K) ^ j := pow_le_pow_left₀ (by positivity) hbase _
    _ = (1/2) ^ j * (x ^ j) ^ K := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K j]
    _ ≤ _ := by
        gcongr
        exact ratio_pow_le hj (by omega)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma small_sets {n K : ℕ} (hK : 8 ≤ K)
    {A : Finset (Fin n) → Finset (Fin n) → Set (Fin (5 + 2*K) × Fin n × Fin n → ℝ)}
    (hA : ∀ R T, (Measure.pi fun _ => ν).real (A R T) ≤ ((#T : ℝ) / n) ^ ((5 + 2*K) * #R)) :
    (Measure.pi fun _ => ν).real (⋃ j ∈ Icc 1 (n/100),
      ⋃ R ∈ (univ : Finset (Fin n)).powersetCard j,
        ⋃ T ∈ (univ : Finset (Fin n)).powersetCard (4*j), A R T) ≤ (1 / (n:ℝ)) ^ K := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ j ∈ Icc 1 (n/100), (Measure.pi fun _ => ν).real
      (⋃ R ∈ (univ : Finset (Fin n)).powersetCard j,
        ⋃ T ∈ (univ : Finset (Fin n)).powersetCard (4*j), A R T)
      ≤ (1/2) ^ j * (1 / (n:ℝ)) ^ K := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have h2 : ∀ R ∈ (univ : Finset (Fin n)).powersetCard j, (Measure.pi fun _ => ν).real
        (⋃ T ∈ (univ : Finset (Fin n)).powersetCard (4*j), A R T)
        ≤ (n.choose (4*j) : ℝ) * (((4*j : ℕ):ℝ) / n) ^ ((5 + 2*K) * j) := by
      intro R hR
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ => (((4*j : ℕ):ℝ) / n) ^ ((5 + 2*K) * j))
        fun T hT => ?_).trans (le_of_eq ?_)
      · have := hA R T
        rwa [(mem_powersetCard.1 hR).2, (mem_powersetCard.1 hT).2] at this
      · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h2).trans ?_)
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact union_term hj1 (by omega) hK
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left (by positivity) ?_
  have h3 : ∀ N : ℕ, ∑ j ∈ Icc 1 N, (1/2:ℝ) ^ j ≤ 1 - (1/2) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_Icc_succ_top (by omega)]; rw [pow_succ]; linarith
  have : (0:ℝ) ≤ (1/2) ^ (n/100) := by positivity
  linarith [h3 (n/100)]

lemma Jar_of_row {n k : ℕ} {y : Fin k × Fin n × Fin n → ℝ} {R T : Finset (Fin n)}
    (h : ∀ u ∈ R, ∀ v, Jar y u v → v ∈ T) : y ∈ rowsIn k R T :=
  fun ℓ u hu v hv => h u hu v ⟨ℓ, Or.inl hv⟩

lemma Jar_of_col {n k : ℕ} {y : Fin k × Fin n × Fin n → ℝ} {R T : Finset (Fin n)}
    (h : ∀ v ∈ R, ∀ u, Jar y u v → u ∈ T) : y ∈ colsIn k R T :=
  fun ℓ v hv u hu => h v hv u ⟨ℓ, Or.inr hu⟩

lemma rowsIn_mono {n k : ℕ} {R T T' : Finset (Fin n)} (h : T ⊆ T') :
    rowsIn k R T ⊆ rowsIn k R T' := fun _ hy ℓ u hu v hv => h (hy ℓ u hu v hv)

lemma colsIn_mono {n k : ℕ} {R T T' : Finset (Fin n)} (h : T ⊆ T') :
    colsIn k R T ⊆ colsIn k R T' := fun _ hy ℓ u hu v hv => h (hy ℓ u hu v hv)

/-- **Expansion** holds with high probability. -/
theorem expand_prob {n K : ℕ} (hn : 0 < n) (hK : 10400 ≤ K) :
    (Measure.pi fun _ : Fin (5 + 2*K) × Fin n × Fin n => ν).real
      {y | ¬ Expand (Jar y) ((n:ℝ) / 100)} ≤ 2 * (1 / (n:ℝ)) ^ K + (1/2) ^ n := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set P : Measure (Fin (5 + 2*K) × Fin n × Fin n → ℝ) := Measure.pi fun _ => ν with hP
  set U1 := ⋃ j ∈ Icc 1 (n/100), ⋃ R ∈ (univ : Finset (Fin n)).powersetCard j,
        ⋃ T ∈ (univ : Finset (Fin n)).powersetCard (4*j), rowsIn (5 + 2*K) R T with hU1
  set U2 := ⋃ j ∈ Icc 1 (n/100), ⋃ R ∈ (univ : Finset (Fin n)).powersetCard j,
        ⋃ T ∈ (univ : Finset (Fin n)).powersetCard (4*j), colsIn (5 + 2*K) R T with hU2
  set Pr : Finset (Finset (Fin n) × Finset (Fin n)) :=
    {p | (n:ℝ) / 100 < #p.1 ∧ (n:ℝ) / 100 < #p.2} with hPr
  set U3 := ⋃ p ∈ Pr, rowsIn (5 + 2*K) p.1 p.2ᶜ with hU3
  have hsmall : ∀ R T : Finset (Fin n), (#R : ℝ) ≤ (n:ℝ) / 100 → #T < 4 * #R →
      ∃ j ∈ Icc 1 (n/100), R ∈ (univ : Finset (Fin n)).powersetCard j ∧
        ∃ T' ∈ (univ : Finset (Fin n)).powersetCard (4*j), T ⊆ T' := by
    intro R T hR hT
    have h1 : 100 * #R ≤ n := by
      rw [le_div_iff₀ (by norm_num)] at hR
      exact_mod_cast (by linarith : (100:ℝ) * #R ≤ n)
    obtain ⟨T', hT', hc⟩ := exists_superset_card_eq (s := T) (n := 4 * #R) hT.le
      (by rw [Fintype.card_fin]; omega)
    exact ⟨#R, mem_Icc.2 ⟨by omega, by omega⟩, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, T',
      mem_powersetCard.2 ⟨subset_univ _, hc⟩, hT'⟩
  have hsub : {y | ¬ Expand (Jar y) ((n:ℝ) / 100)} ⊆ (U1 ∪ U2) ∪ U3 := by
    intro y hy
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine hy ⟨fun R hR T hT => ?_, fun R hR T hT => ?_, fun R T hR hT => ?_⟩
    · by_contra hlt
      obtain ⟨j, hj, hRj, T', hT', hTT⟩ := hsmall R T hR (not_le.1 hlt)
      exact h1 (Set.mem_iUnion₂.2 ⟨j, hj, Set.mem_iUnion₂.2 ⟨R, hRj, Set.mem_iUnion₂.2
        ⟨T', hT', rowsIn_mono hTT (Jar_of_row hT)⟩⟩⟩)
    · by_contra hlt
      obtain ⟨j, hj, hRj, T', hT', hTT⟩ := hsmall R T hR (not_le.1 hlt)
      exact h2 (Set.mem_iUnion₂.2 ⟨j, hj, Set.mem_iUnion₂.2 ⟨R, hRj, Set.mem_iUnion₂.2
        ⟨T', hT', colsIn_mono hTT (Jar_of_col hT)⟩⟩⟩)
    · by_contra hcon
      push Not at hcon
      exact h3 (Set.mem_iUnion₂.2 ⟨(R, T), mem_filter.2 ⟨mem_univ _, hR, hT⟩,
        Jar_of_row fun u hu v hJ => mem_compl.2 fun hv => hcon u hu v hv hJ⟩)
  have b1 : P.real U1 ≤ (1 / (n:ℝ)) ^ K := small_sets ν (by omega) fun R T => rowsIn_prob hn ν R T
  have b2 : P.real U2 ≤ (1 / (n:ℝ)) ^ K := small_sets ν (by omega) fun R T => colsIn_prob hn ν R T
  have b3 : P.real U3 ≤ (1/2) ^ n := by
    have h1 : ∀ p ∈ Pr, P.real (rowsIn (5 + 2*K) p.1 p.2ᶜ) ≤ (1/8 : ℝ) ^ n := by
      intro p hp
      obtain ⟨-, hp1, hp2⟩ := mem_filter.1 hp
      refine (rowsIn_prob hn ν _ _).trans ?_
      have h2 : ((#p.2ᶜ : ℕ) : ℝ) / n ≤ 99/100 := by
        rw [card_compl, Fintype.card_fin, Nat.cast_sub (by
          simpa using card_le_univ p.2), div_le_iff₀ hn']
        linarith
      have h3 : 208 * n ≤ (5 + 2*K) * #p.1 := by
        have h4 : n ≤ 100 * #p.1 := by
          have : (n:ℝ) ≤ 100 * #p.1 := by linarith
          exact_mod_cast this
        calc 208 * n ≤ 208 * (100 * #p.1) := Nat.mul_le_mul_left _ h4
          _ = 20800 * #p.1 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc _ ≤ (99/100:ℝ) ^ ((5 + 2*K) * #p.1) := pow_le_pow_left₀ (by positivity) h2 _
        _ ≤ (99/100:ℝ) ^ (208 * n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
        _ = ((99/100:ℝ) ^ 208) ^ n := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h1).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have h5 : (#Pr : ℝ) ≤ 4 ^ n := by
      have h6 : #Pr ≤ 2 ^ n * 2 ^ n := by
        refine (card_le_univ _).trans_eq ?_
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      calc (#Pr : ℝ) ≤ 2 ^ n * 2 ^ n := by exact_mod_cast h6
        _ = 4 ^ n := by rw [← mul_pow]; norm_num
    calc _ ≤ (4:ℝ) ^ n * (1/8) ^ n := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_union_le (μ := P) U1 U2]

end Tours
