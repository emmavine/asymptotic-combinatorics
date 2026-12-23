module

public import Tours.Merge

/-!
# Sparse random graphs: expansion, and the random closings (Lemma 5.2)

A random graph is a function `Sym2 V → Bool` with independent values.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Tours

variable {n : ℕ}

/-- The graph of a configuration. -/
def Jb (ω : Sym2 (Fin n) → Bool) (x y : Fin n) : Prop := x ≠ y ∧ ω s(x, y) = true

variable (κ : Measure Bool) [IsProbabilityMeasure κ]

/-- The law of the random graph. -/
noncomputable def gLaw (n : ℕ) : Measure (Sym2 (Fin n) → Bool) := Measure.pi fun _ => κ

instance : IsProbabilityMeasure (gLaw κ n) := by unfold gLaw; infer_instance

variable {κ} {p : ℝ}

/-- The probability that no edge of `A` is present. -/
lemma noedge_prob (hp : κ.real {false} ≤ Real.exp (-p)) (A : Finset (Sym2 (Fin n))) :
    (gLaw κ n).real {ω | ∀ e ∈ A, ω e = false} ≤ Real.exp (-(p * #A)) := by
  classical
  have h1 : {ω : Sym2 (Fin n) → Bool | ∀ e ∈ A, ω e = false}
      = Set.pi Set.univ fun e => if e ∈ A then {false} else Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    refine forall_congr' fun e => ?_
    by_cases h : e ∈ A <;> simp [h]
  rw [h1, measureReal_def, gLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have h2 : ∀ e, (κ (if e ∈ A then {false} else Set.univ)).toReal
      = if e ∈ A then κ.real {false} else 1 := by
    intro e; split_ifs
    · rfl
    · rw [measure_univ, ENNReal.toReal_one]
  simp_rw [h2]
  rw [prod_ite_mem, univ_inter, prod_const]
  refine (pow_le_pow_left₀ measureReal_nonneg hp _).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- The edges given by a set of pairs. -/
lemma card_pairs (Pr : Finset (Fin n × Fin n)) :
    #Pr ≤ 2 * #(Pr.image fun q => s(q.1, q.2)) := by
  classical
  refine card_le_mul_card_image _ _ fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    refine (card_le_card (t := {(a, b), (b, a)}) fun q hq => ?_).trans card_le_two
    have := (mem_filter.1 hq).2
    rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 h2)))

/-- The probability of missing all the pairs of a set. -/
lemma miss_prob (hp0 : 0 ≤ p) (hp : κ.real {false} ≤ Real.exp (-p)) {Pr : Finset (Fin n × Fin n)}
    {H : ℝ} (hH : H ≤ #Pr) (hne : ∀ q ∈ Pr, q.1 ≠ q.2) :
    (gLaw κ n).real {ω | ∀ q ∈ Pr, ¬ Jb ω q.1 q.2} ≤ Real.exp (-(p * (H / 2))) := by
  classical
  refine (measureReal_mono fun ω hω => ?_).trans
    ((noedge_prob hp (Pr.image fun q => s(q.1, q.2))).trans ?_)
  · intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    have := hω q hq
    unfold Jb at this
    rw [not_and] at this
    simpa using this (hne q hq)
  · have h1 : (#Pr : ℝ) ≤ 2 * #(Pr.image fun q => s(q.1, q.2)) := by exact_mod_cast card_pairs Pr
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) hp0

/-! ## Expansion -/

theorem expand0_prob (hn : 40000 ≤ n) {K : ℕ} (hp : κ.real {false} ≤ Real.exp (-p))
    (hp1 : 100000 ≤ p * n) (hp2 : Real.exp (-(p * n / 2)) ≤ (1 / (n:ℝ)) ^ (14 + K)) :
    (gLaw κ n).real {ω | ¬ Expand0 (Jb ω) ((n:ℝ) / 100)} ≤ (1 / (n:ℝ)) ^ K + (1/2) ^ n := by
  classical
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hp0 : 0 ≤ p := by
    by_contra h
    have : p * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le hn'.le
    linarith
  -- first property
  set A : Finset (Fin n) → Finset (Fin n) → Finset (Sym2 (Fin n)) := fun R T =>
    (R ×ˢ (R ∪ T)ᶜ).image fun q => s(q.1, q.2) with hA
  have hAc : ∀ R T, #(A R T) = #R * #(R ∪ T)ᶜ := by
    intro R T
    simp only [hA]
    rw [card_image_of_injOn, card_product]
    rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
    obtain ⟨h1, h2⟩ := mem_product.1 h
    obtain ⟨h3, h4⟩ := mem_product.1 h'
    simp only [mem_compl, mem_union, not_or] at h2 h4
    rcases Sym2.eq_iff.1 heq with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Prod.ext h5 h6
    · simp only at h1 h2 h3 h4 h5 h6
      exact absurd (h5 ▸ h1) h4.1
  set U1 := ⋃ j ∈ Icc 1 (n/100), ⋃ R ∈ (univ : Finset (Fin n)).powersetCard j,
        ⋃ T ∈ (univ : Finset (Fin n)).powersetCard (12*j),
          {ω : Sym2 (Fin n) → Bool | ∀ e ∈ A R T, ω e = false} with hU1
  set Pr : Finset (Finset (Fin n) × Finset (Fin n)) :=
    {q | (n:ℝ) / 100 < #q.1 ∧ (n:ℝ) / 100 < #q.2} with hPr
  set U2 := ⋃ q ∈ Pr, {ω : Sym2 (Fin n) → Bool | ∀ r ∈ (q.1 ×ˢ q.2).filter (fun r => r.1 ≠ r.2),
      ¬ Jb ω r.1 r.2} with hU2
  have hsub : {ω | ¬ Expand0 (Jb ω) ((n:ℝ) / 100)} ⊆ U1 ∪ U2 := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    refine hω ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩,
      fun a h => h.1 rfl, fun R hR T hT => ?_, fun R T hR hT => ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      have h3 : 100 * #R ≤ n := by
        rw [le_div_iff₀ (by norm_num)] at hR
        exact_mod_cast (by linarith : (100:ℝ) * #R ≤ n)
      obtain ⟨T', hT', hc⟩ := exists_superset_card_eq (s := T) (n := 12 * #R) hlt.le
        (by rw [Fintype.card_fin]; omega)
      refine h1 (Set.mem_iUnion₂.2 ⟨#R, mem_Icc.2 ⟨by omega, by omega⟩, Set.mem_iUnion₂.2
        ⟨R, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, Set.mem_iUnion₂.2
          ⟨T', mem_powersetCard.2 ⟨subset_univ _, hc⟩, fun e he => ?_⟩⟩⟩)
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 he
      obtain ⟨hu, hv⟩ := mem_product.1 huv
      simp only [mem_compl, mem_union, not_or] at hu hv
      by_contra hne
      exact hv.2 (hT' (hT u hu v ⟨fun h => hv.1 (h ▸ hu), by simpa using hne⟩))
    · by_contra hcon
      push Not at hcon
      refine h2 (Set.mem_iUnion₂.2 ⟨(R, T), mem_filter.2 ⟨mem_univ _, hR, hT⟩, fun r hr => ?_⟩)
      obtain ⟨h3, -⟩ := mem_filter.1 hr
      obtain ⟨h4, h5⟩ := mem_product.1 h3
      exact hcon _ h4 _ h5
  have b1 : (gLaw κ n).real U1 ≤ (1 / (n:ℝ)) ^ K := by
    have h1 : ∀ j ∈ Icc 1 (n/100), (gLaw κ n).real
        (⋃ R ∈ (univ : Finset (Fin n)).powersetCard j,
          ⋃ T ∈ (univ : Finset (Fin n)).powersetCard (12*j),
            {ω : Sym2 (Fin n) → Bool | ∀ e ∈ A R T, ω e = false}) ≤ (1 / (n:ℝ)) ^ (1 + K) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
      have hj3 : 100 * j ≤ n := by omega
      have h2 : ∀ R ∈ (univ : Finset (Fin n)).powersetCard j,
          ∀ T ∈ (univ : Finset (Fin n)).powersetCard (12*j),
          (gLaw κ n).real {ω : Sym2 (Fin n) → Bool | ∀ e ∈ A R T, ω e = false}
            ≤ ((1 / (n:ℝ)) ^ (14 + K)) ^ j := by
        intro R hR T hT
        have hRc := (mem_powersetCard.1 hR).2
        have hTc := (mem_powersetCard.1 hT).2
        refine (noedge_prob hp _).trans ?_
        refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hp2 j)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h3 : n ≤ 2 * #(R ∪ T)ᶜ := by
          have := card_union_le R T
          rw [card_compl, Fintype.card_fin]; omega
        have h4 : (n:ℝ) ≤ 2 * #(R ∪ T)ᶜ := by exact_mod_cast h3
        rw [hAc, hRc]
        push_cast
        have h5 : p * n / 2 ≤ p * #(R ∪ T)ᶜ := by nlinarith
        have h6 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun R hR =>
        (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun T hT => h2 R hR T hT)).trans ?_)
      simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have c1 : (n.choose j : ℝ) ≤ (n:ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
      have c2 : (n.choose (12*j) : ℝ) ≤ (n:ℝ) ^ (12*j) := by exact_mod_cast Nat.choose_le_pow n _
      calc _ ≤ (n:ℝ) ^ j * ((n:ℝ) ^ (12*j) * ((1 / (n:ℝ)) ^ (14 + K)) ^ j) := by gcongr
        _ = ((1 / (n:ℝ)) ^ (1 + K)) ^ j := by
            rw [pow_mul, ← mul_pow, ← mul_pow]
            congr 1
            have : (14 + K) = 13 + (1 + K) := by ring
            rw [this, pow_add (1/(n:ℝ)) 13]
            field_simp
        _ ≤ (1 / (n:ℝ)) ^ (1 + K) := by
            have h7 : (1 / (n:ℝ)) ^ (1 + K) ≤ 1 := by
              refine pow_le_one₀ (by positivity) ?_
              rw [div_le_one hn']; exact_mod_cast hn0
            exact pow_le_of_le_one (by positivity) h7 (by omega)
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum h1).trans ?_)
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    have h3 : ((n/100 + 1 - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n/100 + 1 - 1 ≤ n)
    calc _ ≤ (n:ℝ) * (1 / (n:ℝ)) ^ (1 + K) := by gcongr
      _ = _ := by rw [pow_add, pow_one]; field_simp
  have b2 : (gLaw κ n).real U2 ≤ (1/2) ^ n := by
    have h1 : ∀ q ∈ Pr, (gLaw κ n).real {ω : Sym2 (Fin n) → Bool |
        ∀ r ∈ (q.1 ×ˢ q.2).filter (fun r => r.1 ≠ r.2), ¬ Jb ω r.1 r.2} ≤ (1/8) ^ n := by
      intro q hq
      obtain ⟨-, hq1, hq2⟩ := mem_filter.1 hq
      have hcard : (n:ℝ)^2 / 20000 ≤ #((q.1 ×ˢ q.2).filter fun r => r.1 ≠ r.2) := by
        have h2 : #(q.1 ×ˢ q.2) ≤ #((q.1 ×ˢ q.2).filter fun r => r.1 ≠ r.2) + n := by
          rw [← card_filter_add_card_filter_not (s := q.1 ×ˢ q.2) (fun r => r.1 ≠ r.2)]
          refine Nat.add_le_add_left ?_ _
          refine (card_le_card_of_injOn (t := (univ : Finset (Fin n))) (fun r => r.1)
            (fun _ _ => mem_coe.2 (mem_univ _)) ?_).trans (by simp)
          rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
          have h3 := (mem_filter.1 h).2; have h4 := (mem_filter.1 h').2
          simp only [not_not] at h3 h4 heq
          subst h3 h4 heq; rfl
        rw [card_product] at h2
        have h3 : (#q.1 : ℝ) * #q.2 ≤ #((q.1 ×ˢ q.2).filter fun r => r.1 ≠ r.2) + n := by
          exact_mod_cast h2
        have h4 : (n:ℝ)/100 * ((n:ℝ)/100) ≤ #q.1 * #q.2 := by gcongr
        have h5 : (40000:ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      refine (miss_prob hp0 hp hcard fun r hr => (mem_filter.1 hr).2).trans ?_
      have h6 : p * ((n:ℝ)^2 / 20000 / 2) = (n:ℝ) * (p * n / 40000) := by ring
      rw [h6, ← mul_neg, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      have h7 : Real.exp (-(p * n / 40000)) ≤ Real.exp (-(5/2)) :=
        Real.exp_le_exp.2 (by linarith)
      refine h7.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h8 := Real.exp_one_gt_d9
      have h9 : Real.exp (5/2) = Real.exp 1 ^ 2 * Real.exp (1/2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h10 : 1/2 + 1 ≤ Real.exp (1/2) := Real.add_one_le_exp _
      rw [h9]
      nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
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
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add b1 b2))

/-! ## The closings -/

/-- A single cycle through all the vertices, at a controlled cost. -/
def Closed (J : Fin n → Fin n → Prop) (i₀ M m : ℕ) (C : List (List (Fin n)))
    (ω : Fin m → Sym2 (Fin n) → Bool) : Prop :=
  ∃ C', Cov C' ∧ C'.length = 1 ∧ ∀ ℓ B₀, CostOK J ℓ B₀ →
    (∀ j x y, Jb (ω j) x y → ℓ x y ≤ B₀) →
    scost ℓ C' ≤ scost ℓ C + m * ((M * (2 * i₀ + 1) + 1) * B₀)

lemma Cov.length_pos (hn : 0 < n) {C : List (List (Fin n))} (hC : Cov C) : 0 < C.length := by
  rcases C with _ | ⟨c, C⟩
  · have := hC.cover ⟨0, hn⟩; simp at this
  · simp

/-- **Lemma 5.2.** -/
theorem closing_prob (hn : 100 ≤ n) (hp0 : 0 ≤ p) (hp : κ.real {false} ≤ Real.exp (-p))
    {J : Fin n → Fin n → Prop} (hJ : Expand0 J ((n:ℝ)/100)) {i₀ : ℕ} (hi₀ : (n:ℝ) < 4 ^ i₀)
    (M : ℕ) : ∀ (m : ℕ) (C : List (List (Fin n))), Cov C → C.length ≤ m + 1 → C.length ≤ M →
      (Measure.pi fun _ : Fin m => gLaw κ n).real {ω | ¬ Closed J i₀ M m C ω}
        ≤ m * Real.exp (-(p * (((n:ℝ)/100) ^ 2 / 2))) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set ε := Real.exp (-(p * (((n:ℝ)/100) ^ 2 / 2))) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  intro m
  induction m with
  | zero =>
    intro C hC hlen _
    have : {ω : Fin 0 → Sym2 (Fin n) → Bool | ¬ Closed J i₀ M 0 C ω} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨C, hC, by have := hC.length_pos (by omega); omega, fun ℓ B₀ _ _ => by simp⟩
    rw [this]; simp
  | succ m ih =>
    intro C hC hlen hM
    by_cases h1 : C.length = 1
    · have : {ω : Fin (m+1) → Sym2 (Fin n) → Bool | ¬ Closed J i₀ M (m+1) C ω} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        refine ⟨C, hC, h1, fun ℓ B₀ hc _ => ?_⟩
        have := hc.B
        have : 0 ≤ ((m+1 : ℕ):ℝ) * ((M * (2 * i₀ + 1) + 1) * B₀) := by positivity
        linarith
      rw [this]; simp; positivity
    have h2 : 2 ≤ C.length := by have := hC.length_pos (by omega); omega
    have hh1 : (1:ℝ) ≤ (n:ℝ)/100 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 100 ≤ n)
    obtain ⟨Pr, hPr, hpr⟩ := merge_stage hJ hh1
      (by rw [Fintype.card_fin, div_lt_iff₀ (by norm_num)]; linarith)
      (by rw [Fintype.card_fin]; exact hi₀) hC h2
    have hmiss := miss_prob hp0 hp hPr fun q hq => (hpr q hq).1
    set miss := {ω : Sym2 (Fin n) → Bool | ∀ q ∈ Pr, ¬ Jb ω q.1 q.2} with hmissdef
    -- reveal the first graph
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => gLaw κ n) 0).symm _
    set Bad := {ω : Fin (m+1) → Sym2 (Fin n) → Bool | ¬ Closed J i₀ M (m+1) C ω} with hBad
    have hBm : MeasurableSet Bad := MeasurableSet.of_discrete
    rw [measureReal_def, ← hmp.measure_preimage hBm.nullMeasurableSet,
      Measure.prod_apply (hmp.measurable hBm)]
    have hsec : ∀ ω₀ : Sym2 (Fin n) → Bool, (Measure.pi fun _ : Fin m => gLaw κ n)
        (Prod.mk ω₀ ⁻¹' ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m+1) => Sym2 (Fin n) → Bool) 0).symm ⁻¹' Bad))
        ≤ miss.indicator 1 ω₀ + ENNReal.ofReal (m * ε) := by
      intro ω₀
      by_cases hω₀ : ω₀ ∈ miss
      · rw [Set.indicator_of_mem hω₀]
        exact prob_le_one.trans (le_add_right le_rfl)
      · simp only [hmissdef, Set.mem_setOf_eq, not_forall, not_not] at hω₀
        obtain ⟨q, hq, hJq⟩ := hω₀
        obtain ⟨-, C', hC', hl, hcost⟩ := hpr q hq
        refine le_trans ?_ (le_add_left le_rfl)
        have h3 := ih C' hC' (by omega) (by omega)
        rw [measureReal_def] at h3
        refine le_trans (measure_mono fun ω hω => ?_)
          ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h3)
        intro hcl
        obtain ⟨C'', hC'', hl'', hcost''⟩ := hcl
        refine hω ⟨C'', hC'', hl'', fun ℓ B₀ hc hω' => ?_⟩
        have e0 : ∀ x y, Jb ω₀ x y → ℓ x y ≤ B₀ := fun x y h => hω' 0 x y h
        have e1 := hcost'' ℓ B₀ hc fun j x y h => hω' j.succ x y h
        have e2 := hcost ℓ B₀ hc
        have e3 := e0 _ _ hJq
        rw [hc.symm] at e3
        have e4 : (C.length : ℝ) ≤ M := by exact_mod_cast hM
        have e5 := hc.B
        have e6 : (C.length : ℝ) * (2 * i₀ + 1) * B₀ ≤ M * (2 * i₀ + 1) * B₀ := by gcongr
        push_cast
        nlinarith
    refine (ENNReal.toReal_mono ?_ (lintegral_mono hsec)).trans ?_
    · rw [lintegral_add_right _ measurable_const, lintegral_indicator_one MeasurableSet.of_discrete,
        lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
    · rw [lintegral_add_right _ measurable_const, lintegral_indicator_one MeasurableSet.of_discrete,
        lintegral_const, measure_univ, mul_one, ENNReal.toReal_add (measure_ne_top _ _)
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
      have : ((gLaw κ n) miss).toReal ≤ ε := hmiss
      push_cast; linarith

end Tours
