module

public import Schedules.T2B

/-!
# Theorem 2: exponential moment, high moments, variance
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N a : ℕ} {h : List (Perm (Fin N))}

/-- A schedule shorter than `a`. -/
structure Short (N a : ℕ) (h : List (Perm (Fin N))) : Prop where
  sched : Sched h
  len : h.length < a
  big : Big N
  small : 1000 * a ≤ N

theorem Short.even (w : Short N a h) : Even N := w.big.even
theorem Short.large (w : Short N a h) : 10000000000 ≤ N := w.big.large

theorem Short.sizes (w : Short N a h) : Sizes N h.length :=
  ⟨w.large, by have := w.len; have := w.small; omega⟩

theorem Short.ne (w : Short N a h) : (pm (hostGraph h) univ).Nonempty := nextSet_nonempty w.sched w.sizes w.even

theorem At_range (w : Short N a h) : At (range a) h = range h.length := by
  have := w.len
  ext i
  unfold At
  simp only [mem_filter, mem_range]
  omega

theorem aA_range (w : Short N a h) : aA (range a) h.length = h.length := by
  rw [← At_card, At_range w, card_range]

/-- `Y` as a sum over the vertices. -/
def Dxy (h : List (Perm (Fin N))) (σ : Perm (Fin N)) (x y : Fin N) : ℕ :=
  ((range h.length).filter fun i => σ (rnd h i x) = rnd h i y).card

theorem YA_eq (w : Short N a h) (σ : Perm (Fin N)) : YA (range a) h σ = ∑ x, (Dxy h σ x (σ x) : ℝ) := by
  unfold YA Yst Dxy
  rw [At_range w]
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]

theorem cnt_single {x y : Fin N} {σ : Perm (Fin N)} (hσ : σ ∈ pm (hostGraph h) univ) :
    σ (nrm x y).1 = (nrm x y).2 ↔ σ x = y := nrm_holds (mem_pm.1 hσ).1 x y

theorem nrm_lt' {x y : Fin N} (ne : x ≠ y) : (nrm x y).1 < (nrm x y).2 := nrm_lt ne

/-- One row of the exponential moment. -/
theorem exp_row (w : Short N a h) (x y : Fin N) (xy : (hostGraph h).Adj x y) :
    ∑ σ ∈ (pm (hostGraph h) univ).filter (fun σ => σ x = y), Real.exp (Dxy h σ x y) ≤
      2 * (pmE (hostGraph h) univ x y).card := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast w.large
  have hN0 : (0 : ℝ) < N := by linarith
  set G := hostGraph h with hG
  have host := isHost_of_sched w.sched
  set t := h.length with ht
  have tN : 1000 * t ≤ N := by have := w.len; have := w.small; omega
  set E : Finset (Fin N × Fin N) := (range t).image fun i => nrm (rnd h i x) (rnd h i y) with hE
  have Ec : E.card ≤ t := card_image_le.trans (card_range _).le
  set c : ℝ := Real.exp 2 - 1 with hc
  have c0 : 0 ≤ c := by
    rw [hc]; have := Real.add_one_le_exp (2 : ℝ); linarith
  have c7 : c ≤ 7 := by
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have b := Real.exp_one_lt_d9.le
    have p := (Real.exp_pos 1).le
    have := mul_le_mul b b p (by norm_num)
    rw [hc, e2]; linarith
  have adj_used : ∀ i < t, rnd h i x ≠ y := by
    intro i hi e
    have := (mem_fN_host w.sched (x := x) (w := y)).2 ⟨_, rnd_mem (ht ▸ hi), e⟩
    exact (mem_fN.1 this).2 xy
  have xynot : nrm x y ∉ E := by
    intro m
    obtain ⟨i, hi, e⟩ := mem_image.1 m
    rcases nrm_eq e with ⟨p, -⟩ | ⟨p, -⟩
    · exact (used_of_sched w.sched (ht ▸ mem_range.1 hi)).ne x p
    · exact adj_used i (mem_range.1 hi) p
  have ner : ∀ i < t, rnd h i x ≠ rnd h i y := fun i _ e => xy.ne ((rnd h i).injective e)
  have can : ∀ e ∈ ({nrm x y} : Finset _) ∪ E, e.1 < e.2 := by
    intro e he
    rcases mem_union.1 he with he | he
    · rw [mem_singleton] at he; rw [he]; exact nrm_lt' xy.ne
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      exact nrm_lt' (ner i (mem_range.1 hi))
  have pt : ∀ σ ∈ (pm G univ).filter (fun σ => σ x = y), Real.exp (Dxy h σ x y) ≤
      ∑ S ∈ E.powerset, c ^ S.card * (if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0) := by
    intro σ hσ
    obtain ⟨hp, -⟩ := mem_filter.1 hσ
    set H := E.filter (fun e => σ e.1 = e.2) with hH
    have D2 : Dxy h σ x y ≤ 2 * H.card := by
      unfold Dxy
      rw [← ht]
      refine card_le_mul_card_image_of_maps_to (f := fun i => nrm (rnd h i x) (rnd h i y)) (fun i hi => ?_) 2
        fun e _ => ?_
      · obtain ⟨m, q⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨mem_image_of_mem _ m, (cnt_single (h := h) hp).2 q⟩
      · have sub : ((((range t).filter fun i => σ (rnd h i x) = rnd h i y).filter
            fun i => nrm (rnd h i x) (rnd h i y) = e).image fun i => rnd h i x) ⊆ {e.1, e.2} := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
          have q := (mem_filter.1 hi).2
          rw [mem_insert, mem_singleton, ← q]
          unfold nrm
          split_ifs
          exacts [Or.inl rfl, Or.inr rfl]
        refine le_trans (le_of_eq (card_image_of_injOn fun i hi k hk (q : rnd h i x = rnd h k x) => ?_).symm)
          ((card_le_card sub).trans card_le_two)
        have il : i < t := mem_range.1 (mem_filter.1 (mem_filter.1 hi).1).1
        have kl : k < t := mem_range.1 (mem_filter.1 (mem_filter.1 hk).1).1
        by_contra ne
        exact rnd_ne w.sched (ht ▸ il) (ht ▸ kl) ne x q
    have prodv : ∏ e ∈ E, (1 + c * (if σ e.1 = e.2 then 1 else 0)) = Real.exp 2 ^ H.card := by
      have : ∀ e ∈ E, (1 + c * (if σ e.1 = e.2 then (1 : ℝ) else 0)) = if σ e.1 = e.2 then Real.exp 2 else 1 := by
        intro e _
        split_ifs
        · rw [hc]; ring
        · ring
      rw [prod_congr rfl this, prod_ite, prod_const, prod_const_one, mul_one]
    have expand : ∏ e ∈ E, (1 + c * (if σ e.1 = e.2 then 1 else 0)) =
        ∑ S ∈ E.powerset, c ^ S.card * (if ∀ e ∈ S, σ e.1 = e.2 then 1 else 0) := by
      rw [prod_one_add]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_mul_distrib, prod_const, prod_boole]
      congr
    rw [← expand, prodv, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (Dxy h σ x y : ℝ) ≤ 2 * H.card := by exact_mod_cast D2
    linarith
  refine (sum_le_sum pt).trans ?_
  rw [sum_comm]
  have each : ∀ S ∈ E.powerset, ∑ σ ∈ (pm G univ).filter (fun σ => σ x = y),
      c ^ S.card * (if ∀ e ∈ S, σ e.1 = e.2 then (1 : ℝ) else 0) ≤
      (5 * c / N) ^ S.card * (pmE G univ x y).card := by
    intro S hS
    have SE := mem_powerset.1 hS
    rw [← mul_sum, sum_boole, filter_filter]
    have e1 : ((pm G univ).filter fun σ => σ x = y ∧ ∀ e ∈ S, σ e.1 = e.2).card = cntW G ({nrm x y} ∪ S) := by
      unfold cntW
      refine congrArg card (filter_congr fun σ hσ => ?_)
      rw [← cnt_single (h := h) hσ]
      simp
    have e2 : cntW G {nrm x y} = (pmE G univ x y).card := by
      unfold cntW pmE
      refine congrArg card (filter_congr fun σ hσ => ?_)
      rw [← cnt_single (h := h) hσ]
      simp
    have sz : 10 * ({nrm x y} ∪ S).card ≤ N := by
      have := (card_union_le {nrm x y} S).trans (add_le_add (card_singleton _).le ((card_le_card SE).trans Ec))
      have := w.large
      omega
    have r := cntW_union_le host (by have := w.large; omega) tN {nrm x y} S
      (fun e he => can e (union_subset_union le_rfl SE he)) sz
    have sd : S \ {nrm x y} = S := sdiff_eq_self_of_disjoint (disjoint_singleton_right.2 fun m => xynot (SE m))
    rw [sd, e2] at r
    rw [e1]
    refine (mul_le_mul_of_nonneg_left r (pow_nonneg c0 _)).trans (le_of_eq ?_)
    rw [show 5 * c / (N : ℝ) = c * (5 / N) by ring, mul_pow]; ring
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have e : ∑ S ∈ E.powerset, (5 * c / (N : ℝ)) ^ S.card = (1 + 5 * c / N) ^ E.card := by
    rw [← prod_const, prod_one_add]
    exact sum_congr rfl fun S _ => (prod_const _).symm
  rw [e]
  have z : 0 ≤ 5 * c / (N : ℝ) := by positivity
  have p1 : (1 + 5 * c / (N : ℝ)) ^ E.card ≤ Real.exp (5 * c / N) ^ E.card := by
    refine pow_le_pow_left₀ (by linarith) ?_ _
    rw [add_comm]; exact Real.add_one_le_exp _
  refine p1.trans ?_
  rw [← Real.exp_nat_mul]
  have small : (E.card : ℝ) * (5 * c / N) ≤ 1 / 2 := by
    have a1 : (E.card : ℝ) ≤ N / 1000 := by
      have : 1000 * (E.card : ℝ) ≤ N := by
        exact_mod_cast (show 1000 * E.card ≤ N by omega)
      linarith
    have a2 : 5 * c / (N : ℝ) ≤ 35 / N := div_le_div_of_nonneg_right (by linarith) hN0.le
    refine (mul_le_mul a1 a2 z (by positivity)).trans ?_
    have e3 : (N : ℝ) / 1000 * (35 / N) = 35 / 1000 := by field_simp
    rw [e3]; norm_num
  refine (Real.exp_le_exp.2 small).trans ?_
  have := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  simp [sum_range_succ] at this
  norm_num at this ⊢
  linarith

/-- **Exponential moment.** -/
theorem ex_exp_le (w : Short N a h) : ex (hostGraph h) (fun σ => Real.exp (YA (range a) h σ / N)) ≤ 2 := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast w.large
  have hN0 : (0 : ℝ) < N := by linarith
  set G := hostGraph h with hG
  have cp : (0 : ℝ) < (pm G univ).card := by exact_mod_cast w.ne.card_pos
  have jen : ∀ σ : Perm (Fin N), Real.exp (YA (range a) h σ / N) ≤
      ∑ x, (1 / (N : ℝ)) * Real.exp (Dxy h σ x (σ x)) := by
    intro σ
    have j := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Fin N => 1 / (N : ℝ))
      (p := fun x => (Dxy h σ x (σ x) : ℝ)) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at j
    have e : YA (range a) h σ / N = ∑ x, 1 / (N : ℝ) * (Dxy h σ x (σ x) : ℝ) := by
      rw [YA_eq w, sum_div]; exact sum_congr rfl fun _ _ => by ring
    rw [e]; exact j
  have row : ∀ x : Fin N, ∑ σ ∈ pm G univ, Real.exp (Dxy h σ x (σ x)) ≤ 2 * (pm G univ).card := by
    intro x
    have maps : ∀ σ ∈ pm G univ, σ x ∈ nbr G univ x := fun σ hσ =>
      mem_filter.2 ⟨mem_univ _, (mem_pm.1 hσ).2.2 x (mem_univ _)⟩
    rw [← sum_fiberwise_of_maps_to maps]
    have each : ∀ y ∈ nbr G univ x, ∑ σ ∈ (pm G univ).filter (fun σ => σ x = y), Real.exp (Dxy h σ x (σ x)) ≤
        2 * (pmE G univ x y).card := by
      intro y hy
      rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]]
      exact exp_row w x y (mem_filter.1 hy).2
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [← mul_sum, ← Nat.cast_sum, sum_card_pmE (mem_univ x)]
  unfold ex
  rw [div_le_iff₀ cp]
  refine (sum_le_sum fun σ _ => jen σ).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun x _ => (mul_sum (pm G univ) (fun σ => Real.exp (Dxy h σ x (σ x))) (1 / (N : ℝ))).symm.le.trans
    (mul_le_mul_of_nonneg_left (row x) (by positivity))).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `0 ≤ B ≤ N`. -/
theorem Bst_le_N (w : Short N a h) : 0 ≤ Bst (range a) h ∧ Bst (range a) h ≤ N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast w.large
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨(Bst_bounds _ _).1, ?_⟩
  have pt : ∀ σ : Perm (Fin N), YA (range a) h σ ≤ (N : ℝ) * Real.exp (YA (range a) h σ / N) + -(N : ℝ) := by
    intro σ
    have e := Real.add_one_le_exp (YA (range a) h σ / N)
    have m := mul_le_mul_of_nonneg_left e hN0.le
    have c : (N : ℝ) * (YA (range a) h σ / N + 1) = YA (range a) h σ + N := by field_simp
    linarith
  have m : ex (hostGraph h) (YA (range a) h) ≤
      ex (hostGraph h) (fun σ => (N : ℝ) * Real.exp (YA (range a) h σ / N) + -(N : ℝ)) := ex_mono fun σ _ => pt σ
  rw [ex_add, ex_const_mul, ex_const w.ne, ← Bst_eq] at m
  have := mul_le_mul_of_nonneg_left (ex_exp_le w) hN0.le
  linarith

/-- **Variance.** -/
theorem ex_var_le_N (w : Short N a h) :
    ex (hostGraph h) (fun σ => (YA (range a) h σ - Bst (range a) h) ^ 2) ≤ 10000000000000000 * N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast w.large
  have hN0 : (0 : ℝ) < N := by linarith
  have s := w.sizes
  have ne : (pm (hostGraph h) univ).Nonempty := w.ne
  have tN : 1000 * h.length ≤ N := s.small
  have htN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast tN
  have k0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  set A := range a with hA
  set j := (N : ℝ) - 1 - h.length with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  have aL : aA A h.length = h.length := aA_range w
  set R : ℝ := max (h.length : ℝ) 1 with hR
  have R1 : 1 ≤ R := le_max_right _ _
  have RN : R ≤ N := max_le (by linarith) (by linarith)
  have rg := reg_det w.sched (by have := w.large; omega) (show h.length ≤ N by omega)
  -- the quadratic part
  have Q2 : ex (hostGraph h) (fun σ => QA A h σ ^ 2) ≤ 200000000000000 * N := by
    have hl : h.length < N / 1000 := by
      have := w.len
      have := w.small
      omega
    have d := abs_ex_QQ_sub_R w.big A A (Or.inl rfl) h hl w.sched rg R1 RN
    rw [if_pos rfl] at d
    have e : ex (hostGraph h) (fun σ => QA A h σ ^ 2) = ex (hostGraph h) (fun σ => QA A h σ * QA A h σ) :=
      ex_congr fun σ _ => sq _
    rw [e]
    have alc : ((al A h).card : ℝ) ≤ (N : ℝ) ^ 3 / 1000 := by
      have c := card_al_le A h
      rw [aL] at c
      refine c.trans ?_
      have := mul_le_mul_of_nonneg_right (show (h.length : ℝ) ≤ N / 1000 by linarith) (sq_nonneg (N : ℝ))
      exact this.trans (le_of_eq (by ring))
    have al0 : (0 : ℝ) ≤ (al A h).card := Nat.cast_nonneg _
    have bc := Bch_le (A := A) (A' := A) w.sched
    have RN' : R ≤ N / 1000 := max_le (by linarith) (by linarith)
    have main : 4 * ((al A h).card : ℝ) / j ^ 2 ≤ N := by
      rw [div_le_iff₀ (pow_pos j0 2)]
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have m := mul_le_mul_of_nonneg_left p hN0.le
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := pow_nonneg hN0.le _
      have e2 : (N : ℝ) * (998 / 1000 * N) ^ 2 = 998 ^ 2 / 1000 ^ 2 * (N : ℝ) ^ 3 := by ring
      rw [e2] at m
      norm_num at m
      linarith
    have err : (10 : ℝ) ^ 13 / (N : ℝ) ^ 2 * Bch A A h ≤ 100000000000 * N := by
      refine (mul_le_mul_of_nonneg_left (bc.trans (mul_le_mul_of_nonneg_left alc (by norm_num)))
        (by positivity)).trans ?_
      have e3 : (10 : ℝ) ^ 13 / (N : ℝ) ^ 2 * (4 * ((N : ℝ) ^ 3 / 1000)) = 40000000000 * N := by
        field_simp; ring
      rw [e3]; linarith
    have := (abs_le.1 d).2
    linarith
  have vq : ex (hostGraph h) (fun σ => (QA A h σ - ex (hostGraph h) (QA A h)) ^ 2) ≤
      ex (hostGraph h) (fun σ => QA A h σ ^ 2) := by
    have v := ex_var_le ne (QA A h) 0
    simp only [sub_zero] at v
    exact v
  -- the linear part
  have vl : ex (hostGraph h) (fun σ => (2 / j * (LA A h σ - ex (hostGraph h) (LA A h))) ^ 2) ≤ 500 * N := by
    have v := var_LA (A := A) w.sched s w.even
    have D0 := Dst_nonneg A h
    have D4 : Dst A h ≤ (N : ℝ) ^ 2 * (h.length : ℝ) ^ 2 := by
      have each : ∀ x y : Fin N, gi (hostGraph h) x y *
          (wA A h x y - (At A h).card * ((h.length : ℝ) / N)) ^ 2 ≤ (h.length : ℝ) ^ 2 := by
        intro x y
        have w0 : 0 ≤ wA A h x y := sum_nonneg fun i _ => by unfold fm; simp only [Matrix.of_apply]; split_ifs <;> norm_num
        have w1 : wA A h x y ≤ h.length := by
          refine (sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (le_of_eq ?_)
          · unfold fm; simp only [Matrix.of_apply]; split_ifs <;> norm_num
          · rw [nsmul_eq_mul, mul_one, At_card, aL]
        have c : ((At A h).card : ℝ) = h.length := by rw [At_card, aL]
        have q0 : 0 ≤ (h.length : ℝ) * ((h.length : ℝ) / N) := by positivity
        have q1 : (h.length : ℝ) * ((h.length : ℝ) / N) ≤ h.length := by
          refine mul_le_of_le_one_right k0 ?_
          rw [div_le_one hN0]; linarith
        rw [c]
        refine (mul_le_of_le_one_left (sq_nonneg _) (gi_le_one _ _)).trans ?_
        have : |wA A h x y - (h.length : ℝ) * ((h.length : ℝ) / N)| ≤ h.length := by
          rw [abs_le]; constructor <;> linarith
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        rwa [sq_abs] at this
      unfold Dst
      refine (sum_le_sum fun x _ => sum_le_sum fun y _ => each x y).trans (le_of_eq ?_)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have e : ex (hostGraph h) (fun σ => (2 / j * (LA A h σ - ex (hostGraph h) (LA A h))) ^ 2) =
        (2 / j) ^ 2 * ex (hostGraph h) (fun σ => (LA A h σ - ex (hostGraph h) (LA A h)) ^ 2) := by
      rw [← ex_const_mul]; exact ex_congr fun σ _ => by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left D4 (by positivity))) (sq_nonneg _)).trans ?_
    have T : (h.length : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 1000000 := by
      have := pow_le_pow_left₀ k0 (show (h.length : ℝ) ≤ N / 1000 by linarith) 2
      exact this.trans (le_of_eq (by ring))
    have c : (2 / j) ^ 2 ≤ 5 / (N : ℝ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (pow_pos j0 2) (pow_pos hN0 2)]
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
      rw [mul_pow] at p
      norm_num at p ⊢
      linarith
    have m := mul_le_mul_of_nonneg_left T (sq_nonneg (N : ℝ))
    refine (mul_le_mul c (mul_le_mul_of_nonneg_left m (by positivity)) (by positivity) (by positivity)).trans ?_
    have e2 : 5 / (N : ℝ) ^ 2 * (80000000 / N * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / 1000000))) = 400 * N := by
      field_simp; ring
    rw [e2]; linarith
  have split : ∀ σ ∈ pm (hostGraph h) univ, YA A h σ - Bst A h =
      2 / j * (LA A h σ - ex (hostGraph h) (LA A h)) + (QA A h σ - ex (hostGraph h) (QA A h)) := by
    intro σ hσ
    have d := fun σ hσ => YA_decomp (A := A) w.sched j j0.ne' hj (σ := σ) hσ
    have B' : Bst A h = 2 / j * ex (hostGraph h) (LA A h) -
        (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 + ex (hostGraph h) (QA A h) := by
      rw [Bst_eq, ex_congr d, ex_add]
      have : ex (hostGraph h) (fun σ => 2 / j * LA A h σ -
          (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) =
          2 / j * ex (hostGraph h) (LA A h) -
            (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 := by
        have e : (fun σ => 2 / j * LA A h σ -
            (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) = fun σ => 2 / j * LA A h σ +
            -((∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) := by
          funext σ; ring
        rw [e, ex_add, ex_const_mul, ex_const ne, ← sub_eq_add_neg]
      rw [this]
    rw [d σ hσ, B']; ring
  have le : ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) ^ 2) ≤
      ex (hostGraph h) (fun σ => 2 * (2 / j * (LA A h σ - ex (hostGraph h) (LA A h))) ^ 2 +
        2 * (QA A h σ - ex (hostGraph h) (QA A h)) ^ 2) := by
    refine ex_mono fun σ hσ => ?_
    rw [split σ hσ]
    nlinarith [sq_nonneg (2 / j * (LA A h σ - ex (hostGraph h) (LA A h)) - (QA A h σ - ex (hostGraph h) (QA A h)))]
  rw [ex_add, ex_const_mul, ex_const_mul] at le
  linarith

end Schedules
