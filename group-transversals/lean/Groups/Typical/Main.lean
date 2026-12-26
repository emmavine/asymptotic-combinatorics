module

public import Groups.Typical.Good

/-!
# `TypicalExists`
-/

@[expose] public section

namespace Groups.Typ

open Finset ClosingProof
open scoped Classical

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

section weights
variable (t p : ℝ)

theorem cw_C4 : cw p C4 = p := by unfold cw C4; simp; ring
theorem cw_one {a : Fin 6} (ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) : cw p {a} = p / 4 := by
  unfold cw; rw [sum_singleton]; rcases ha with rfl | rfl | rfl | rfl <;> rfl
theorem kw_R4 (k : Fin 3) : kw t p k R4 = if k = 2 then p else t + p := by
  unfold kw R4; split_ifs <;> simp <;> ring
theorem kw_T (k : Fin 3) : kw t p k {1} = if k = 2 then 0 else t := by
  unfold kw; rw [sum_singleton]; split_ifs <;> rfl
theorem kw_sym {a : Fin 6} (ha : a = 2 ∨ a = 3 ∨ a = 5) : kw t p 2 {a} = p / 3 := by
  unfold kw; rw [sum_singleton, if_pos rfl]; rcases ha with rfl | rfl | rfl <;> rfl
theorem kw_vert {k : Fin 3} (hk : k ≠ 2) {a : Fin 6} (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) : kw t p k {a} = (t + p) / 4 := by
  unfold kw; rw [sum_singleton, if_neg hk]; rcases ha with rfl | rfl | rfl | rfl <;> rfl
end weights

/-- Equal counts, for any instances. -/
theorem cnt {β : Type*} [Fintype β] {P Q : β → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    ((univ.filter P).card : ℝ) = (univ.filter Q).card := by
  have : univ.filter P = univ.filter Q := by ext x; rw [mem_filter, mem_filter, h x]
  rw [this]

theorem class_card (q : M.Nam → Prop) [DecidablePred q] (k : Fin 3) :
    ((univ.filter q).filter fun v => v.1 = k).card = (univ.filter fun y : M.α => q (k, y)).card := by
  refine card_bij' (fun v _ => v.2) (fun y _ => (k, y)) (fun v hv => ?_) (fun y hy => ?_) (fun v hv => ?_) fun _ _ => rfl
  · obtain ⟨h, rfl⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
  · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩, rfl⟩
  · exact Prod.ext (mem_filter.1 hv).2.symm rfl

theorem five_side (k : Fin 3) (a : Fin 6) : five a = side k ↔ a ∈ ({sd k} : Finset (Fin 6)) := by revert k a; decide

/-- The deterministic step. -/
theorem typical_of_good {a : ℝ} {E : Finset M.Cell} {U : ι → Finset M.Nam} {D : ℝ} {ω : Var M ι → Fin 6} (hn : 0 < M.n)
    (t0 : 0 < tt a M.n) (t1 : tt a M.n ≤ 1 / 4) (hD : 0 ≤ D) (D1 : 2 * D ≤ (M.n : ℝ) ^ (2 / 3 : ℝ))
    (D2 : 1000 * D ≤ tt a M.n ^ 9 * M.n) (wt : ∀ k, 0 < law E U (tt a M.n) (pp a M.n) k (ω k))
    (G : Good (tt a M.n) (pp a M.n) D (s0 a M.n) ω) : Typical (spl ω) a E U := by
  set t := tt a M.n with ht
  set p := pp a M.n with hp
  have pt : p = t ^ 4 := rfl
  have hr : rr a M.n = t + p := rfl
  have hs : ss a M.n = ((t + p) / 4) ^ 2 := rfl
  have n0 : (0 : ℝ) < M.n := by exact_mod_cast hn
  have p0 : 0 < p := by rw [pt]; positivity
  have p1 : p ≤ t / 8 := by
    rw [pt]
    have : t ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ t0.le (by linarith) 3
    have := mul_le_mul_of_nonneg_left this t0.le
    linarith [show t * t ^ 3 = t ^ 4 by ring]
  have tl : t ≤ 1 := by linarith
  -- the error is small with respect to all the means
  have mono : ∀ {i : ℕ}, i ≤ 9 → t ^ 9 * M.n ≤ t ^ i * M.n := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le tl h) n0.le
  have e1 : 1000 * D ≤ t * M.n := by have := mono (i := 1) (by norm_num); rw [pow_one] at this; linarith
  have e2 : 1000 * D ≤ p * M.n := D2.trans (mono (i := 4) (by norm_num))
  have e3 : 1000 * D ≤ p * (t + p) ^ 2 * M.n := by
    refine D2.trans ((mono (i := 6) (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ n0.le))
    have : t ^ 2 ≤ (t + p) ^ 2 := pow_le_pow_left₀ t0.le (by linarith) 2
    calc t ^ 6 = p * t ^ 2 := by rw [pt]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this p0.le
  have e4 : 1000 * D ≤ p ^ 2 * (t + p) * M.n := by
    refine D2.trans (mul_le_mul_of_nonneg_right ?_ n0.le)
    calc t ^ 9 = p ^ 2 * t := by rw [pt]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have lb : ∀ {z W : ℝ}, |z - W| ≤ D → W - D ≤ z := fun h => by linarith [(abs_le.1 h).1]
  have ub : ∀ {z W : ℝ}, |z - W| ≤ D → z ≤ W + D := fun h => by linarith [(abs_le.1 h).2]
  have adm : ∀ k, ω k ≠ 0 → Adm E U k ∧ (∀ i x, k = .inr (i, (2, x)) → ω k ≠ 1 ∧ ω k ≠ 4) := fun k h => law_pos (wt k) h
  -- numbers of names
  have R_i : ∀ v : M.Nam, ((univ.filter fun i => v ∈ (spl ω).draw.R i).card : ℝ) = nNames ω v R4 := fun v =>
    cnt fun i => (mem_filter.trans (and_iff_right (mem_univ _))).trans (two_le (ω (.inr (i, v))))
  have T_i : ∀ v : M.Nam, ((univ.filter fun i => v ∈ (spl ω).draw.T i).card : ℝ) = nNames ω v {1} := fun v =>
    cnt fun i => (mem_filter.trans (and_iff_right (mem_univ _))).trans (eq_iff (ω (.inr (i, v))) 1)
  have R_k : ∀ i k, ((((spl ω).draw.R i).filter fun v => v.1 = k).card : ℝ) = nClass ω i k R4 := fun i k =>
    (congrArg (Nat.cast : ℕ → ℝ) (class_card (fun v => 2 ≤ (spl ω).lab (i, v)) k)).trans
      (cnt fun y => two_le (ω (.inr (i, (k, y)))))
  have T_k : ∀ i k, ((((spl ω).draw.T i).filter fun v => v.1 = k).card : ℝ) = nClass ω i k {1} := fun i k =>
    (congrArg (Nat.cast : ℕ → ℝ) (class_card (fun v => (spl ω).lab (i, v) = 1) k)).trans
      (cnt fun y => eq_iff (ω (.inr (i, (k, y)))) 1)
  have diff : ∀ k, kw t p k R4 - kw t p k {1} = p := fun k => by rw [kw_R4, kw_T]; split_ifs <;> ring
  have sumk : ∀ k, kw t p k R4 + kw t p k {1} ≤ 2 * t + p := fun k => by rw [kw_R4, kw_T]; split_ifs <;> linarith
  refine
    { cl_E := fun c h => ?_, lab_U := fun i v h => ?_, lab_sym := fun i x => ?_
      sizes := ⟨fun v => ?_, fun v => ?_, fun i k => ?_, fun i => ?_, fun v => ?_⟩
      b := fun i v hv => ?_, c := fun e _ => ?_, d := fun i v hv _ => ?_, e := fun i z _ => ?_
      f_index := fun z => ?_, f_cell := fun z => ?_, f_good_i := fun i z _ => ?_, f_good_e := fun e _ => ?_
      g := fun z J Q _ hQ hJ hQc => ?_ }
  · exact (adm (.inl c) fun h0 => h (by change five (ω (.inl c)) = 0; rw [h0]; rfl)).1
  · exact (adm (.inr (i, v)) h).1
  · by_cases h : ω (.inr (i, (2, x))) = 0
    · change ω _ ≠ 1 ∧ ω _ ≠ 4; rw [h]; decide
    · exact (adm _ h).2 i x rfl
  · -- cells
    have e : (M.deg (spl ω).draw.E₀ v : ℝ) = nCells ω v C4 := by
      have : M.deg (spl ω).draw.E₀ v = (univ.filter fun c : M.Cell => (spl ω).cl c ≠ 0 ∧ M.na c v.1 = v.2).card := by
        unfold Model.deg Split.draw; rw [filter_filter]
      rw [this]
      exact cnt fun c => and_comm.trans (and_congr_right fun _ => five_ne (ω (.inl c)))
    have := G.cells v
    rw [cw_C4] at this
    rw [e, mul_comm p]; exact this.trans (by linarith)
  · -- names
    have h1 := G.namesR v
    have h2 := G.namesT v
    rw [R_i, T_i]
    have : nNames ω v R4 - nNames ω v {1} - p * M.n = (nNames ω v R4 - M.n * kw t p v.1 R4) - (nNames ω v {1} - M.n * kw t p v.1 {1}) := by
      linear_combination (M.n : ℝ) * diff v.1
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  · -- classes
    have h1 := G.classR i k
    have h2 := G.classT i k
    rw [R_k, T_k]
    have : nClass ω i k R4 - nClass ω i k {1} - p * M.n = (nClass ω i k R4 - M.n * kw t p k R4) - (nClass ω i k {1} - M.n * kw t p k {1}) := by
      linear_combination (M.n : ℝ) * diff k
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  · -- size of a class
    have split : ∀ A : Finset M.Nam, (A.card : ℝ) = ∑ k : Fin 3, ((A.filter fun v => v.1 = k).card : ℝ) := fun A => by
      exact_mod_cast card_eq_sum_card_fiberwise (f := fun v : M.Nam => v.1) (t := univ) fun _ _ => mem_univ _
    have u : (((spl ω).draw.R i ∪ (spl ω).draw.T i).card : ℝ) ≤ ((spl ω).draw.R i).card + ((spl ω).draw.T i).card := by
      exact_mod_cast card_union_le _ _
    rw [split ((spl ω).draw.R i), split ((spl ω).draw.T i)] at u
    simp only [R_k, T_k, Fin.sum_univ_three] at u
    have r0 := ub (G.classR i 0); have r1 := ub (G.classR i 1); have r2 := ub (G.classR i 2)
    have s0 := ub (G.classT i 0); have s1 := ub (G.classT i 1); have s2 := ub (G.classT i 2)
    simp only [kw_R4, kw_T, Fin.isValue, if_true, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false] at r0 r1 r2 s0 s1 s2
    have := mul_le_mul_of_nonneg_right p1 n0.le
    nlinarith
  · -- number of classes of a name
    have u : ((univ.filter fun i => v ∈ (spl ω).draw.R i ∪ (spl ω).draw.T i).card : ℝ) ≤
        (univ.filter fun i => v ∈ (spl ω).draw.R i).card + (univ.filter fun i => v ∈ (spl ω).draw.T i).card := by
      have : (univ.filter fun i => v ∈ (spl ω).draw.R i ∪ (spl ω).draw.T i) =
          (univ.filter fun i => v ∈ (spl ω).draw.R i) ∪ univ.filter fun i => v ∈ (spl ω).draw.T i := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
      rw [this]; exact_mod_cast card_union_le _ _
    rw [R_i, T_i] at u
    have h1 := ub (G.namesR v)
    have h2 := ub (G.namesT v)
    have h3 := mul_le_mul_of_nonneg_left (sumk v.1) n0.le
    have := mul_le_mul_of_nonneg_right p1 n0.le
    nlinarith
  · -- (b)
    have h := ub (G.starb i v hv)
    rw [cw_C4, kw_vert t p (other_ne v.1 hv).2 (by simp), kw_R4, if_pos rfl] at h
    have e : ((univ.filter fun e : M.Cell => (spl ω).cl e ≠ 0 ∧ M.na e v.1 = v.2 ∧
        (spl ω).lab (i, (other v.1, M.na e (other v.1))) = 5 ∧ 2 ≤ (spl ω).lab (i, (2, M.na e 2))).card : ℝ) =
        nStar ω i v (other v.1) 2 C4 {5} R4 := by
      exact cnt fun c => and_left_comm.trans (and_congr_right fun _ => and_congr (five_ne (ω (.inl c))) (and_congr
        (eq_iff (ω (.inr (i, (other v.1, M.na c (other v.1))))) 5) (two_le (ω (.inr (i, (2, M.na c 2)))))))
    rw [e, hr]
    nlinarith [h, e4]
  · -- (c)
    have h := lb (G.cellc e)
    rw [kw_vert t p (by decide) (by simp), kw_vert t p (by decide) (by simp), kw_sym t p (by simp)] at h
    have e' : ((univ.filter fun i => (spl ω).both 2 i e ∧ (spl ω).lab (i, (2, M.na e 2)) = 2).card : ℝ) = nCell ω e {2} {2} {2} := by
      exact cnt fun i => and_assoc.trans (and_congr (eq_iff (ω (.inr (i, (0, M.na e 0)))) 2) (and_congr
        (eq_iff (ω (.inr (i, (1, M.na e 1)))) 2) (eq_iff (ω (.inr (i, (2, M.na e 2)))) 2)))
    rw [e', hr]
    nlinarith [h, e3]
  · -- (d)
    have h := lb (G.stard i v hv)
    rw [cw_one p (by unfold sd; split_ifs <;> simp), kw_vert t p (other_ne v.1 hv).2 (by simp), kw_sym t p (by simp)] at h
    have e : ((univ.filter fun e : M.Cell => (spl ω).cl e = side v.1 ∧ M.na e v.1 = v.2 ∧
        (spl ω).lab (i, (other v.1, M.na e (other v.1))) = 3 ∧ (spl ω).lab (i, (2, M.na e 2)) = 3).card : ℝ) =
        nStar ω i v (other v.1) 2 {sd v.1} {3} {3} := by
      exact cnt fun c => and_left_comm.trans (and_congr_right fun _ => and_congr (five_side v.1 (ω (.inl c))) (and_congr
        (eq_iff (ω (.inr (i, (other v.1, M.na c (other v.1))))) 3) (eq_iff (ω (.inr (i, (2, M.na c 2)))) 3)))
    rw [e, hr]
    nlinarith [h, e4]
  · -- (e)
    have h := lb (G.stare i z)
    rw [cw_one p (by simp), kw_vert t p (by decide) (by simp), kw_vert t p (by decide) (by simp)] at h
    have e : ((univ.filter fun e : M.Cell => (spl ω).cl e = 3 ∧ M.na e 2 = z ∧ (spl ω).both 4 i e).card : ℝ) =
        nStar ω i (2, z) 0 1 {3} {4} {4} := by
      exact cnt fun c => and_left_comm.trans (and_congr_right fun _ => and_congr (five_eq3 (ω (.inl c))) (and_congr
        (eq_iff (ω (.inr (i, (0, M.na c 0)))) 4) (eq_iff (ω (.inr (i, (1, M.na c 1)))) 4)))
    rw [e, hr]
    nlinarith [h, e3]
  · -- (f), indices
    have h := lb (G.names5 (2, z))
    rw [kw_sym t p (by simp)] at h
    have e : ((univ.filter fun i => (spl ω).lab (i, (2, z)) = 5).card : ℝ) = nNames ω (2, z) {5} := by
      exact cnt fun i => eq_iff (ω (.inr (i, (2, z)))) 5
    rw [e]
    nlinarith [h, e2]
  · -- (f), cells
    have h := lb (G.cells4 (2, z))
    rw [cw_one p (by simp)] at h
    have e : ((univ.filter fun e : M.Cell => (spl ω).cl e = 4 ∧ M.na e 2 = z).card : ℝ) = nCells ω (2, z) {4} := by
      exact cnt fun c => and_comm.trans (and_congr_right fun _ => five_eq4 (ω (.inl c)))
    rw [e]
    nlinarith [h, e2]
  · -- (f), good cells
    have h := lb (G.starf i z)
    rw [cw_one p (by simp), kw_vert t p (by decide) (by simp), kw_vert t p (by decide) (by simp)] at h
    have e : ((univ.filter fun e : M.Cell => (spl ω).cl e = 4 ∧ M.na e 2 = z ∧ (spl ω).both 5 i e).card : ℝ) =
        nStar ω i (2, z) 0 1 {4} {5} {5} := by
      exact cnt fun c => and_left_comm.trans (and_congr_right fun _ => and_congr (five_eq4 (ω (.inl c))) (and_congr
        (eq_iff (ω (.inr (i, (0, M.na c 0)))) 5) (eq_iff (ω (.inr (i, (1, M.na c 1)))) 5)))
    rw [e, hs]
    nlinarith [h, e3]
  · -- (f), good indices
    have h := lb (G.cellf e)
    rw [kw_vert t p (by decide) (by simp), kw_vert t p (by decide) (by simp), kw_sym t p (by simp)] at h
    have e' : ((univ.filter fun i => (spl ω).lab (i, (2, M.na e 2)) = 5 ∧ (spl ω).both 5 i e).card : ℝ) = nCell ω e {5} {5} {5} := by
      exact cnt fun i => (and_comm.trans and_assoc).trans (and_congr (eq_iff (ω (.inr (i, (0, M.na e 0)))) 5) (and_congr
        (eq_iff (ω (.inr (i, (1, M.na e 1)))) 5) (eq_iff (ω (.inr (i, (2, M.na e 2)))) 5)))
    rw [e', hs]
    nlinarith [h, e3]
  · -- (g)
    have h := G.pairs z J Q (fun e he => (hQ e he).2) hJ hQc
    rw [hs]
    refine h.trans_eq (congrArg (fun T : Finset (ι × M.Cell) => (T.card : ℝ)) ?_)
    ext m
    rw [mem_filter, mem_filter]
    exact Iff.rfl

/-! ## Large `n` -/

open Filter in
theorem large (a : ℝ) (ha : Small a) (K : ℕ) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ tt a n ≤ 1 / 4 ∧
    2 * (3 * K + (n : ℝ) ^ (3 / 5 : ℝ)) ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧
    1000 * (3 * K + (n : ℝ) ^ (3 / 5 : ℝ)) ≤ tt a n ^ 9 * n ∧ 8 * (K : ℝ) ≤ Real.log n ^ 2 ∧ 192 ≤ Real.log n ∧
    31 * (n : ℝ) ^ 2 * (2 * Real.exp (-2 * ((n : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (3 * n))) ≤ 1 / 2 := by
  obtain ⟨a0, a1⟩ := ha
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have pw : ∀ {y : ℝ}, 0 < y → ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ y := fun hy C =>
    ((tendsto_rpow_atTop hy).comp cast).eventually_ge_atTop C
  have lg : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, C ≤ Real.log n := fun C => (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop 1, pw a0 4, pw (show (0 : ℝ) < 3 / 5 by norm_num) (3 * K), pw (show (0 : ℝ) < 1 / 15 by norm_num) 4,
    pw (show (0 : ℝ) < 1 / 5 by norm_num) 2000, lg (max 192 (8 * K)),
    pw (show (0 : ℝ) < 1 / 5 by norm_num) (124 * ((3 / 2) ^ 11 * (Nat.factorial 11 : ℝ)))] with n h1 h2 h3 h4 h5 h6 h7
  have n0 : (0 : ℝ) < n := by exact_mod_cast h1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have l1 : (192 : ℝ) ≤ Real.log n := (le_max_left _ _).trans h6
  have l2 : 8 * (K : ℝ) ≤ Real.log n := (le_max_right _ _).trans h6
  set u := (n : ℝ) ^ (1 / 5 : ℝ) with hu
  have u0 : 0 < u := by positivity
  have up : ∀ k : ℕ, u ^ k = (n : ℝ) ^ ((k : ℝ) / 5) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; congr 1; ring
  have x3 : (n : ℝ) ^ (3 / 5 : ℝ) = u ^ 3 := by rw [up]; norm_num
  have x5 : (n : ℝ) = u ^ 5 := by rw [up]; norm_num
  refine ⟨h1, ?_, ?_, ?_, ?_, l1, ?_⟩
  · unfold tt
    rw [Real.rpow_neg n0.le, one_div]
    exact inv_anti₀ (by norm_num) h2
  · have : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 15 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add n0]; norm_num
    rw [this]
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (n : ℝ) ^ (3 / 5 : ℝ) by positivity)
    linarith
  · have t9 : tt a n ^ 9 * n = (n : ℝ) ^ (1 - 9 * a) := by
      unfold tt
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add n0]; congr 1; push_cast; ring
    rw [t9]
    have m : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) ^ (1 - 9 * a) := by
      rw [← Real.rpow_add n0]
      refine Real.rpow_le_rpow_of_exponent_le n1 ?_
      norm_num at a1 ⊢; linarith
    refine le_trans ?_ m
    have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (n : ℝ) ^ (3 / 5 : ℝ) by positivity)
    linarith
  · refine l2.trans ?_
    rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  · have ex : -2 * ((n : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (3 * n) = -(2 / 3 * u) := by
      rw [x3]; nth_rewrite 1 [x5]; field_simp
    rw [ex, Real.exp_neg]
    have low := Real.pow_div_factorial_le_exp (2 / 3 * u) (by positivity) 11
    have e0 : 0 < (2 / 3 * u) ^ 11 / (Nat.factorial 11 : ℝ) := by positivity
    have inv := inv_anti₀ e0 low
    have n2 : (n : ℝ) ^ 2 = u ^ 10 := by nth_rewrite 1 [x5]; ring
    have b1 := mul_le_mul_of_nonneg_left inv (show 0 ≤ 62 * (n : ℝ) ^ 2 by positivity)
    have b2 : 62 * (n : ℝ) ^ 2 * ((2 / 3 * u) ^ 11 / (Nat.factorial 11 : ℝ))⁻¹ =
        62 * ((3 / 2) ^ 11 * (Nat.factorial 11 : ℝ)) / u := by rw [n2]; field_simp
    have b3 : 62 * ((3 / 2) ^ 11 * (Nat.factorial 11 : ℝ)) / u ≤ 1 / 2 := by
      rw [div_le_iff₀ u0]; linarith
    linarith

theorem typicalExists : TypicalExists := by
  intro a ha K
  obtain ⟨n₀, H⟩ := Filter.eventually_atTop.1 (large a ha K)
  refine ⟨n₀, fun M ι _ _ E U hn S => ?_⟩
  obtain ⟨n0, t1, D1, D2, lK, L, small⟩ := H M.n hn
  have n0' : (0 : ℝ) < M.n := by exact_mod_cast n0
  have t0 : 0 < tt a M.n := Real.rpow_pos_of_pos n0' _
  have p0 : 0 < pp a M.n := pow_pos t0 4
  have p1 : pp a M.n ≤ 1 / 256 := by
    have := pow_le_pow_left₀ t0.le t1 4
    unfold pp; linarith [show ((1 : ℝ) / 4) ^ 4 = 1 / 256 by norm_num]
  have h2 : 2 * tt a M.n + pp a M.n ≤ 1 := by linarith
  have r0 : 0 < tt a M.n + pp a M.n := by linarith
  have ss0 : 0 < ss a M.n ^ 2 := by unfold ss rr; positivity
  have ss1 : ss a M.n ^ 2 ≤ 1 := by
    have h : ss a M.n ≤ 1 := by
      unfold ss rr
      exact pow_le_one₀ (by linarith) (by linarith)
    exact pow_le_one₀ (by unfold ss; positivity) h
  have ceil : Real.log M.n ^ 2 / ss a M.n ^ 2 ≤ s0 a M.n := Nat.le_ceil _
  have big : Real.log M.n ^ 2 ≤ s0 a M.n := by
    refine le_trans ?_ ceil
    rw [le_div_iff₀ ss0]; exact mul_le_of_le_one_right (sq_nonneg _) ss1
  have hN : 8 * K ≤ s0 a M.n := by
    have : ((8 * K : ℕ) : ℝ) ≤ (s0 a M.n : ℕ) := by push_cast; exact lK.trans big
    exact_mod_cast this
  have N0 : 0 < s0 a M.n := by
    have : (0 : ℝ) < s0 a M.n := lt_of_lt_of_le (by positivity) big
    exact_mod_cast this
  have hl : Real.log M.n ^ 2 ≤ (((tt a M.n + pp a M.n) / 4) ^ 2) ^ 2 * s0 a M.n := by
    rw [div_le_iff₀ ss0, mul_comm] at ceil; exact ceil
  -- the second part of the failure probability
  set y := Real.exp (-Real.log M.n ^ 2 / 64) with hy
  have n1 : (1 : ℝ) ≤ M.n := by exact_mod_cast n0
  have n8 : (8 : ℝ) ≤ M.n := by
    have := Real.log_le_sub_one_of_pos n0'
    linarith
  have yn : y ≤ 1 / (M.n : ℝ) ^ 3 := by
    have e : 1 / (M.n : ℝ) ^ 3 = Real.exp (-(3 * Real.log M.n)) := by
      rw [Real.exp_neg, one_div]; congr 1
      rw [show 3 * Real.log M.n = ((3 : ℕ) : ℝ) * Real.log M.n by norm_num, Real.exp_nat_mul, Real.exp_log n0']
    rw [e, hy]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right L (show 0 ≤ Real.log M.n by linarith)
    linarith [sq (Real.log M.n)]
  have ny : (M.n : ℝ) * y ≤ 1 / 64 := by
    have h := mul_le_mul_of_nonneg_left yn n0'.le
    have e : (M.n : ℝ) * (1 / (M.n : ℝ) ^ 3) = 1 / (M.n : ℝ) ^ 2 := by field_simp
    rw [e] at h
    refine h.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith [pow_le_pow_left₀ (by norm_num) n8 2]
  have ex : Real.exp (2 * M.n * y) ≤ 3 :=
    (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have second : (M.n : ℝ) * (2 * y * Real.exp (2 * M.n * y)) < 1 / 2 := by
    have y0 : 0 ≤ (M.n : ℝ) * y := by positivity
    have := mul_le_mul_of_nonneg_left ex y0
    linarith
  obtain ⟨ω, wt, G⟩ := exists_good t0.le p0.le h2 S n0 (x := (M.n : ℝ) ^ (3 / 5 : ℝ)) (by positivity) hN N0 r0 (sq_nonneg _) hl
    (by linarith)
  exact ⟨spl ω, typical_of_good n0 t0 t1 (by positivity) D1 D2 wt G⟩

end Groups.Typ
