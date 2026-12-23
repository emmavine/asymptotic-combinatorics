module

public import Tours.PathCover
public import Tours.Concentration

/-! # The number of closed paths -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Tours

variable {n : ℕ}

/-- The cycles of length `j + 3` with edges in `O`, as injective functions. -/
def cycSet (O : Finset (Sym2 (Fin n))) (j : ℕ) : Finset (Fin (j+3) → Fin n) :=
  {f | Function.Injective f ∧ ∀ i, s(f i, f (i+1)) ∈ O}

lemma prs_getElem {V : Type*} : ∀ (l : List V) (i : ℕ) (h : i + 1 < l.length),
    (l[i]'(by omega), l[i+1]) ∈ prs l
  | [], i, h => by simp at h
  | [_], i, h => by simp at h
  | a :: b :: l, 0, _ => by simp [prs]
  | a :: b :: l, i+1, h => by
    have := prs_getElem (b :: l) i (by simpa using h)
    simp only [prs, List.mem_cons]
    exact Or.inr this

/-- Closed paths are short cycles, or few. -/
lemma closed_count {M O : Finset (Sym2 (Fin n))} (hMO : M ⊆ O) {C : List (List (Fin n))}
    (hC : PathFam M C) [DecidablePred (IsClosed M)] {j₀ : ℕ} (hj₀ : 0 < j₀) :
    ((C.filter fun c => IsClosed M c).length : ℝ)
      ≤ ∑ j ∈ range j₀, (#(cycSet O j) : ℝ) + n / j₀ := by
  classical
  have hnd := hC.cov.nodup
  have hcnd : ∀ c ∈ C, c.Nodup := fun c hc => (List.nodup_flatten.1 hnd).1 c hc
  have hCnd : C.Nodup := by
    refine List.nodup_iff_count_le_one.2 fun c => ?_
    by_contra hcount
    rw [not_le] at hcount
    have hcC : c ∈ C := List.count_pos_iff.1 (by omega)
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (hC.cov.ne c hcC)
    have hp1 := List.perm_cons_erase hcC
    have h2 : (a :: l) ∈ C.erase (a :: l) := List.count_pos_iff.1 (by
      rw [List.count_erase_self]; omega)
    have h3 := (List.Perm.flatten hp1).nodup_iff.1 hnd
    rw [List.flatten_cons, List.nodup_append] at h3
    exact h3.2.2 a (by simp) a (List.mem_flatten.2 ⟨_, h2, by simp⟩) rfl
  rw [← List.toFinset_card_of_nodup (hCnd.filter _)]
  set A := (C.filter fun c => IsClosed M c).toFinset with hA
  have hmemA : ∀ c ∈ A, c ∈ C ∧ IsClosed M c := fun c hc => by
    rw [hA, List.mem_toFinset, List.mem_filter] at hc; simpa using hc
  -- the function of a list
  have hshort : ∀ j, #{c ∈ A | c.length = j + 3} ≤ #(cycSet O j) := by
    intro j
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : ({c ∈ A | c.length = j + 3} : Finset (List (Fin 0))) = ∅ := by
        refine filter_eq_empty_iff.2 fun c _ h => ?_
        cases c with
        | nil => simp at h
        | cons a _ => exact a.elim0
      rw [this]; simp
    haveI : NeZero n := ⟨hn.ne'⟩
    refine card_le_card_of_injOn (fun c i => c.getD i.1 0) ?_ ?_
    · intro c hc
      obtain ⟨hcA, hlen⟩ := mem_filter.1 (mem_coe.1 hc)
      obtain ⟨hcC, -, a, b, ha, hb, hba⟩ := hmemA c hcA
      have hget : ∀ i : Fin (j+3), c.getD i.1 0 = (c)[i.1]'(by omega) := fun i =>
        List.getD_eq_getElem _ _ (by omega)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i i' h => ?_, fun i => ?_⟩)
      · simp only [hget] at h
        exact Fin.ext ((List.Nodup.getElem_inj_iff (hcnd c hcC)).1 h)
      · simp only [hget]
        by_cases hi : i.1 + 1 < j + 3
        · have h1 : (i + 1).1 = i.1 + 1 := by
            rw [Fin.val_add, show ((1 : Fin (j+3)) : ℕ) = 1 from Fin.val_one (j+1),
              Nat.mod_eq_of_lt hi]
          simp only [h1]
          exact hMO (hC.edge c hcC _ (prs_getElem c i.1 (by omega)))
        · have h1 : (i + 1).1 = 0 := by
            have : i.1 = j + 2 := by omega
            rw [Fin.val_add, show ((1 : Fin (j+3)) : ℕ) = 1 from Fin.val_one (j+1), this]
            simp
          simp only [h1]
          have h2 : (c)[0]'(by omega) = a := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
            exact Option.some.inj ha
          have h3 : (c)[i.1]'(by omega) = b := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
            rw [← Option.some.inj hb]; congr 1; omega
          rw [h2, h3]; exact hMO hba
    · intro c hc c' hc' h
      have h1 := (mem_filter.1 (mem_coe.1 hc)).2
      have h2 := (mem_filter.1 (mem_coe.1 hc')).2
      refine List.ext_getElem (h1.trans h2.symm) fun i hi hi' => ?_
      have := congrFun h ⟨i, by omega⟩
      simp only at this
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
  have hlong : (#{c ∈ A | ¬ c.length < j₀ + 3} : ℝ) ≤ n / j₀ := by
    rw [le_div_iff₀ (by exact_mod_cast hj₀)]
    have h1 : #{c ∈ A | ¬ c.length < j₀ + 3} * j₀ ≤ n := by
      have h2 : ∑ c ∈ A, c.length ≤ n := by
        have h3 : ∑ c ∈ A, c.length ≤ ∑ c ∈ C.toFinset, c.length :=
          sum_le_sum_of_subset fun c hc => List.mem_toFinset.2 (hmemA c hc).1
        rw [List.sum_toFinset _ hCnd, ← List.length_flatten, hC.cov.flatten_length] at h3
        exact h3
      refine le_trans ?_ h2
      rw [← smul_eq_mul, ← sum_const]
      refine (sum_le_sum fun c hc => ?_).trans
        (sum_le_sum_of_subset (filter_subset (fun c => ¬ c.length < j₀ + 3) A))
      have := (mem_filter.1 hc).2; omega
    exact_mod_cast h1
  have hsplit : #{c ∈ A | c.length < j₀ + 3} ≤ ∑ j ∈ range j₀, #(cycSet O j) := by
    refine le_trans ?_ (sum_le_sum fun j _ => hshort j)
    refine (card_le_card (t := (range j₀).biUnion fun j => {c ∈ A | c.length = j + 3})
      fun c hc => ?_).trans card_biUnion_le
    obtain ⟨h1, h2⟩ := mem_filter.1 hc
    have h3 := (hmemA c h1).2.1
    exact mem_biUnion.2 ⟨c.length - 3, mem_range.2 (by omega), mem_filter.2 ⟨h1, by omega⟩⟩
  have h1 := card_filter_add_card_filter_not (s := A) (fun c => c.length < j₀ + 3)
  have h2 : (#A : ℝ) = #{c ∈ A | c.length < j₀ + 3} + #{c ∈ A | ¬ c.length < j₀ + 3} := by
    exact_mod_cast h1.symm
  have h3 : (#{c ∈ A | c.length < j₀ + 3} : ℝ) ≤ ∑ j ∈ range j₀, (#(cycSet O j) : ℝ) := by
    exact_mod_cast hsplit
  rw [h2]; linarith

/-! ## The expected number of short cycles -/

/-- The open edges. -/
noncomputable def openE (t : ℝ) (W : Sym2 (Fin n) → ℝ) : Finset (Sym2 (Fin n)) := {e | W e ≤ t}

lemma cyc_edges_inj {j : ℕ} {f : Fin (j+3) → Fin n} (hf : Function.Injective f) :
    Function.Injective fun i => s(f i, f (i+1)) := by
  intro i i' h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hf h1
  · exfalso
    have h3 := hf h1; have h4 := hf h2
    rw [h3, add_assoc] at h4
    have h5 : (1 + 1 : Fin (j+3)) = 0 := by simpa using h4
    have h6 := congrArg Fin.val h5
    rw [Fin.val_add, show ((1 : Fin (j+3)) : ℕ) = 1 from Fin.val_one (j+1),
      Nat.mod_eq_of_lt (by omega)] at h6
    simp at h6

lemma cyc_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (j : ℕ) :
    ∫ W, (#(cycSet (openE t W) j) : ℝ) ∂(Measure.pi fun _ : Sym2 (Fin n) => μ)
      ≤ ((n:ℝ) * μ.real (Set.Iic t)) ^ (j+3) := by
  classical
  set P : Measure (Sym2 (Fin n) → ℝ) := Measure.pi fun _ => μ with hP
  have hPp : IsProbabilityMeasure P := by unfold P; infer_instance
  set I : Finset (Fin (j+3) → Fin n) := {f | Function.Injective f} with hI
  have h1 : ∀ W : Sym2 (Fin n) → ℝ, (#(cycSet (openE t W) j) : ℝ)
      = ∑ f ∈ I, {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t}.indicator (fun _ => (1:ℝ)) W := by
    intro W
    have : cycSet (openE t W) j = I.filter fun f => ∀ i, W s(f i, f (i+1)) ≤ t := by
      ext f; simp [cycSet, hI, openE]
    rw [this, card_filter]; push_cast
    refine sum_congr rfl fun f _ => ?_
    by_cases h : ∀ i, W s(f i, f (i+1)) ≤ t
    · rw [if_pos h, Set.indicator_of_mem 
        (s := {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t}) h]
    · rw [if_neg h, Set.indicator_of_notMem 
        (s := {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t}) h]
  have hm : ∀ f : Fin (j+3) → Fin n,
      MeasurableSet {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t} := fun f => by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  simp_rw [h1]
  rw [integral_finsetSum _ fun f _ => (integrable_const _).indicator (hm f)]
  have h2 : ∀ f ∈ I, ∫ W, {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t}.indicator
      (fun _ => (1:ℝ)) W ∂P = μ.real (Set.Iic t) ^ (j+3) := by
    intro f hf
    have hf' : Function.Injective f := (mem_filter.1 hf).2
    rw [integral_indicator_const _ (hm f), smul_eq_mul, mul_one]
    set A : Finset (Sym2 (Fin n)) := univ.image fun i => s(f i, f (i+1)) with hA
    have hAc : #A = j + 3 := by
      rw [hA, card_image_of_injective _ (cyc_edges_inj hf'), card_univ, Fintype.card_fin]
    have h3 : {W : Sym2 (Fin n) → ℝ | ∀ i, W s(f i, f (i+1)) ≤ t}
        = Set.pi Set.univ fun e => if e ∈ A then Set.Iic t else Set.univ := by
      ext W
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
      constructor
      · intro h e
        split_ifs with he
        · obtain ⟨i, -, rfl⟩ := mem_image.1 he; exact h i
        · trivial
      · intro h i
        have := h s(f i, f (i+1))
        rwa [if_pos (mem_image_of_mem _ (mem_univ i))] at this
    rw [h3, measureReal_def, hP, Measure.pi_pi, ENNReal.toReal_prod]
    have h4 : ∀ e, (μ (if e ∈ A then Set.Iic t else Set.univ)).toReal
        = if e ∈ A then μ.real (Set.Iic t) else 1 := by
      intro e; split_ifs
      · rfl
      · rw [measure_univ, ENNReal.toReal_one]
    simp_rw [h4]
    rw [prod_ite_mem, univ_inter, prod_const, hAc]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : #I ≤ n ^ (j+3) := (card_le_univ _).trans_eq (by simp)
  exact_mod_cast this

end Tours
