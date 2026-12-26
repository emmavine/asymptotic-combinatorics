module

public import Schedules.Lemma11G
public import Schedules.Lemma11D

/-!
# Lemma 11 (b): the conditional covariance
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix

variable {N k : ℕ}

/-- `Y^A`, counted as ordered pairs. -/
noncomputable def YA (A : Finset ℕ) (h : List (Perm (Fin N))) (σ : Perm (Fin N)) : ℝ :=
  ∑ i ∈ At A h, (Yst (rnd h i) σ : ℝ)

noncomputable def LA (A : Finset ℕ) (h : List (Perm (Fin N))) (σ : Perm (Fin N)) : ℝ :=
  ∑ x, ∑ i ∈ At A h, cY (hostGraph h) (rnd h i) x (σ x)

theorem Bst_eq (A : Finset ℕ) (h : List (Perm (Fin N))) : Bst A h = ex (hostGraph h) (YA A h) :=
  (ex_sum _ _).symm

/-- `Y^A = 2 L / j - const + Q`. -/
theorem YA_decomp {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (j : ℝ) (j0 : j ≠ 0)
    (hj : j = (N : ℝ) - 1 - h.length) {σ : Perm (Fin N)} (hσ : σ ∈ pm (hostGraph h) univ) :
    YA A h σ = 2 / j * LA A h σ - (∑ i ∈ At A h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 + QA A h σ := by
  have one : ∀ i ∈ At A h, (Yst (rnd h i) σ : ℝ) = 2 / j * (∑ x, cY (hostGraph h) (rnd h i) x (σ x)) -
      (∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 +
      ∑ p : Fin N × Fin N, cY (hostGraph h) (rnd h i) p.1 p.2 * mm j h (i, p) σ := by
    intro i hi
    have u := used_of_sched hh (mem_range.1 (mem_filter.1 hi).1)
    set τ := rnd h i with hτ
    obtain ⟨inv, -, -⟩ := mem_pm.1 hσ
    have me_eq : ∀ x y : Fin N, me j (nrm x y) σ = (if σ x = y then 1 else 0) - 1 / j := by
      intro x y
      unfold me
      rw [if_congr (nrm_holds inv x y) rfl rfl]
    have Qe : ∑ p : Fin N × Fin N, cY (hostGraph h) τ p.1 p.2 * mm j h (i, p) σ =
        ∑ x, ∑ y, cY (hostGraph h) τ x y *
          (((if σ x = y then 1 else 0) - 1 / j) * ((if σ (τ x) = τ y then 1 else 0) - 1 / j)) := by
      unfold mm
      simp only [← hτ, me_eq]
      rw [Fintype.sum_prod_type]
    set L := ∑ x, cY (hostGraph h) τ x (σ x) with hL
    set T := ∑ x, ∑ y, cY (hostGraph h) τ x y with hT
    have L1 : ∑ x, ∑ y, cY (hostGraph h) τ x y * (if σ x = y then 1 else 0) = L := by
      refine sum_congr rfl fun x _ => ?_
      simp
    have L2 : ∑ x, ∑ y, cY (hostGraph h) τ x y * (if σ (τ x) = τ y then 1 else 0) = L := by
      rw [← L1, ← Equiv.sum_comp τ (fun x => ∑ y, cY (hostGraph h) τ x y * (if σ x = y then 1 else 0))]
      refine sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp τ (fun y => cY (hostGraph h) τ (τ x) y * (if σ (τ x) = y then 1 else 0))]
      exact sum_congr rfl fun y _ => by rw [cY_tau u]
    have e : ∀ x y : Fin N, cY (hostGraph h) τ x y *
        ((if σ x = y then (1 : ℝ) else 0) * (if σ (τ x) = τ y then 1 else 0)) =
        cY (hostGraph h) τ x y *
          (((if σ x = y then 1 else 0) - 1 / j) * ((if σ (τ x) = τ y then 1 else 0) - 1 / j)) +
          (1 / j) * (cY (hostGraph h) τ x y * (if σ x = y then 1 else 0)) +
          (1 / j) * (cY (hostGraph h) τ x y * (if σ (τ x) = τ y then 1 else 0)) -
          (1 / j ^ 2) * cY (hostGraph h) τ x y := by
      intro x y; ring
    rw [Yst_eq u hσ, Qe]
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [L1, L2, ← hT]; ring
  unfold YA LA QA
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, sum_al, ← hj,
    sum_comm (s := At A h) (t := univ) (f := fun i x => cY (hostGraph h) (rnd h i) x (σ x))]

/-- Variance of the linear part. -/
theorem var_LA {A : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) (s : Sizes N h.length) (hev : Even N) :
    ex (hostGraph h) (fun σ => (LA A h σ - ex (hostGraph h) (LA A h)) ^ 2) ≤ 80000000 / N * Dst A h := by
  have host := isHost_of_sched hh
  set W : Fin N → Fin N → ℝ := fun x y => ∑ i ∈ At A h, cY (hostGraph h) (rnd h i) x y with hW
  set w : Fin N × Fin N → ℝ := fun e => W e.1 e.2 + W e.2 e.1 with hw
  set c : ℝ := 2 * (aA A h.length - (At A h).card * ((h.length : ℝ) / N)) with hc
  have l := lemma4 host s hev w c
  have LW : ∀ σ, LA A h σ = ∑ x, W x (σ x) := fun σ => rfl
  have m : ex (hostGraph h) (LA A h) =
      ex (hostGraph h) (fun σ => ∑ e ∈ edges (hostGraph h), w e * if σ e.1 = e.2 then 1 else 0) :=
    ex_congr fun σ hσ => by rw [LW]; exact sum_eq_edges hσ W
  rw [ex_congr (g := fun σ => ((∑ e ∈ edges (hostGraph h), w e * if σ e.1 = e.2 then 1 else 0) -
    ex (hostGraph h) (fun σ => ∑ e ∈ edges (hostGraph h), w e * if σ e.1 = e.2 then 1 else 0)) ^ 2)
    (fun σ hσ => by rw [m, LW, sum_eq_edges hσ W])]
  refine l.trans ?_
  have val : ∀ x y : Fin N, (hostGraph h).Adj x y → W x y = aA A h.length - wA A h x y := by
    intro x y a
    have e : ∀ i ∈ At A h, cY (hostGraph h) (rnd h i) x y = 1 - fm (hostGraph h) (rnd h i x) (rnd h i y) := by
      intro i _
      have g : gi (hostGraph h) (rnd h i x) (rnd h i y) =
          1 - (1 : Mat N) (rnd h i x) (rnd h i y) - fm (hostGraph h) (rnd h i x) (rnd h i y) := by
        unfold gi; rw [gm_eq, Matrix.sub_apply, Matrix.sub_apply]; rfl
      have ne : rnd h i x ≠ rnd h i y := fun q => a.ne ((rnd h i).injective q)
      unfold cY
      rw [g, Matrix.one_apply_ne ne, show gi (hostGraph h) x y = 1 from if_pos a]; ring
    simp only [hW, wA]
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, At_card]
  have Ws : ∀ x y : Fin N, W x y = W y x := by
    intro x y
    simp only [hW]
    refine sum_congr rfl fun i _ => ?_
    unfold cY gi
    exact congrArg₂ (· * ·) (if_congr ((hostGraph h).adj_comm x y) rfl rfl)
      (if_congr ((hostGraph h).adj_comm _ _) rfl rfl)
  have bd : ∑ e ∈ edges (hostGraph h), (w e - c) ^ 2 ≤ 4 * Dst A h := by
    set f : Fin N × Fin N → ℝ := fun e => gi (hostGraph h) e.1 e.2 *
      (wA A h e.1 e.2 - (At A h).card * ((h.length : ℝ) / N)) ^ 2 with hf
    have a : ∑ e ∈ edges (hostGraph h), (w e - c) ^ 2 = ∑ e ∈ edges (hostGraph h), 4 * f e := by
      refine sum_congr rfl fun e he => ?_
      have ad := (mem_filter.1 he).2.2
      simp only [hw, hc, hf]
      rw [Ws e.2 e.1, val _ _ ad, show gi (hostGraph h) e.1 e.2 = 1 from if_pos ad]; ring
    have b' : Dst A h = ∑ e, f e := by
      rw [Fintype.sum_prod_type]; rfl
    rw [a, ← mul_sum, b']
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => mul_nonneg (gi_nonneg _ _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left bd (by positivity)).trans (le_of_eq ?_)
  ring

/-- `E Q^A = O(1)`. -/
theorem abs_ex_QA (b : Big N) (A : Finset ℕ) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (gd : Good N h) :
    |ex (hostGraph h) (QA A h)| ≤ 10000000000000 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  have s := sizes_of b hl.le
  have host := isHost_of_sched gd.1
  have al1 : aA A h.length ≤ N / 1000 := by
    refine (aA_bounds A h.length).2.trans ?_
    have : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
    linarith
  set j := (N : ℝ) - 1 - h.length with hj
  have each : ∀ α ∈ al A h, |ex (hostGraph h) (mm j h α)| ≤ 10 ^ 16 / (N : ℝ) ^ 3 := by
    intro α hα
    obtain ⟨-, il, -, a1, a2⟩ := mem_al hα
    have ap := cY_apart (used_of_sched gd.1 il) a1
    set a := nrm α.2.1 α.2.2 with ha
    set c := nrm (rnd h α.1 α.2.1) (rnd h α.1 α.2.2) with hc
    have ne : a ≠ c := fun w => ap.1 (by rw [w])
    set L := [a, c] with hL
    have mem : ∀ e ∈ L, e ∈ edges (hostGraph h) := by
      intro e he
      simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> [exact nrm_mem a1; exact nrm_mem a2]
    have nd : L.Nodup := by simp [hL, ne]
    have card : L.toFinset.card = 2 := by rw [List.toFinset_card_of_nodup nd]; rfl
    have iso : Isolated L.toFinset L.toFinset := by
      refine ⟨Subset.rfl, fun x hx y hy ne' => ?_⟩
      simp only [hL, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [absurd rfl ne', ap, apart2_symm ap, absurd rfl ne']
    have r := (abs_ex_list_le host s b.even L mem (by simp [hL]) _ iso
      (fun e he => List.count_eq_one_of_mem nd (List.mem_toFinset.1 he))).2.1 ⟨a, by simp [hL]⟩
    rw [card, ← hj] at r
    have e : (fun σ => (L.map fun e => me j e σ).prod) = mm j h α := by
      funext σ; simp [hL, mm, ha, hc]
    rw [e] at r
    exact r
  have e : ex (hostGraph h) (QA A h) = ∑ α ∈ al A h, ex (hostGraph h) (mm j h α) := by
    unfold QA; rw [← hj]; exact ex_sum _ _
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
  rw [nsmul_eq_mul]
  have c := (card_al_le A h).trans (mul_le_mul_of_nonneg_right al1 (sq_nonneg (N : ℝ)))
  refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
  field_simp; norm_num

/-- `Bch ≤ 4 |al|`, pointwise. -/
theorem Bch_le {A A' : Finset ℕ} {h : List (Perm (Fin N))} (hh : Sched h) :
    Bch A A' h ≤ 4 * (al A h).card := by
  have each : ∀ α ∈ al A h,
      (((al A' h).filter fun α' => α'.1 ≠ α.1 ∧ es h α = es h α').card : ℝ) ≤ 4 := by
    intro α hα
    obtain ⟨-, il, -, a1, a2⟩ := mem_al hα
    have key : (al A' h).filter (fun α' => α'.1 ≠ α.1 ∧ es h α = es h α') ⊆
        ((At A' h).filter fun i => rnd h i α.2.1 = rnd h α.1 α.2.2) ×ˢ
          {(α.2.1, α.2.2), (α.2.2, α.2.1), (rnd h α.1 α.2.1, rnd h α.1 α.2.2),
            (rnd h α.1 α.2.2, rnd h α.1 α.2.1)} := by
      intro α' hα'
      obtain ⟨m, ne, e⟩ := mem_filter.1 hα'
      obtain ⟨iA', il', -, b1, b2⟩ := mem_al m
      have u := used_of_sched hh il
      have u' := used_of_sched hh il'
      set τ := rnd h α.1 with hτ
      set τ' := rnd h α'.1 with hτ'
      -- the second pair has the same two edges
      have ab : Apart2 (nrm α.2.1 α.2.2) (nrm (τ α.2.1) (τ α.2.2)) := cY_apart u a1
      have mem1 : nrm α.2.1 α.2.2 ∈ es h α' := by
        rw [← e]; exact mem_insert_self _ _
      have verts_sw : ∀ w ∈ verts (nrm α.2.1 α.2.2), τ' w ∈ verts (nrm (τ α.2.1) (τ α.2.2)) := by
        intro w hw
        have other : nrm (τ α.2.1) (τ α.2.2) ∈ es h α' := by
          rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
        have ne2 : nrm α.2.1 α.2.2 ≠ nrm (τ α.2.1) (τ α.2.2) := fun q => ab.1 (by rw [q])
        have img : ∀ z ∈ verts (nrm α'.2.1 α'.2.2), τ' z ∈ verts (nrm (τ' α'.2.1) (τ' α'.2.2)) := by
          intro z hz
          rw [verts_nrm, mem_insert, mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp
        have img' : ∀ z ∈ verts (nrm (τ' α'.2.1) (τ' α'.2.2)), τ' z ∈ verts (nrm α'.2.1 α'.2.2) := by
          intro z hz
          rw [verts_nrm, mem_insert, mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp [u'.inv]
        simp only [es, eY, mem_insert, mem_singleton, ← hτ'] at mem1 other
        rcases mem1 with p | p <;> rcases other with q | q
        · exact absurd (p.trans q.symm) ne2
        · rw [q]; exact img w (p ▸ hw)
        · rw [q]; exact img' w (p ▸ hw)
        · exact absurd (p.trans q.symm) ne2
      have v1 : α.2.1 ∈ verts (nrm α.2.1 α.2.2) := by rw [verts_nrm]; exact mem_insert_self _ _
      have s1 := verts_sw _ v1
      rw [verts_nrm, mem_insert, mem_singleton] at s1
      have nx : τ' α.2.1 ≠ τ α.2.1 := rnd_ne hh il' il ne _
      have s2 : τ' α.2.1 = τ α.2.2 := s1.resolve_left nx
      refine mem_product.2 ⟨mem_filter.2 ⟨iA', s2⟩, ?_⟩
      have m2 : nrm α'.2.1 α'.2.2 ∈ es h α := by rw [e]; exact mem_insert_self _ _
      simp only [es, eY, mem_insert, mem_singleton, ← hτ] at m2 ⊢
      rcases m2 with m2 | m2 <;> rcases nrm_eq m2 with ⟨p, q⟩ | ⟨p, q⟩
      · exact Or.inl (Prod.ext p q)
      · exact Or.inr (Or.inl (Prod.ext p q))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext p q)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext p q)))
    have := (card_le_card key).trans (le_of_eq (card_product _ _))
    have c1 := card_rounds (A := A') hh α.2.1 (rnd h α.1 α.2.2)
    have : ((al A' h).filter fun α' => α'.1 ≠ α.1 ∧ es h α = es h α').card ≤ 1 * 4 :=
      this.trans (Nat.mul_le_mul c1 card_le_four)
    exact_mod_cast this
  unfold Bch
  refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 1600000 in
/-- The conditional covariance on the good histories. -/
theorem cov_good (b : Big N) (A A' : Finset ℕ) (AA : A = A' ∨ Disjoint A A') (h : List (Perm (Fin N)))
    (hl : h.length < N / 1000) (gd : Good N h) :
    |ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) * (YA A' h σ - Bst A' h)) -
        (if A = A' then 4 * aA A h.length else 0)| ≤
      1000000000000000000000000000 * Rn N + 400000000 / (N : ℝ) ^ 3 * Real.sqrt N * (Dst A h + Dst A' h) +
      10 ^ 13 / (N : ℝ) ^ 2 * Bch A A' h +
      (if A = A' then 5 * |Vst A h - aA A h.length * (h.length : ℝ) ^ 2| / (N : ℝ) ^ 2 else 0) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s := sizes_of b hl.le
  have host := isHost_of_sched gd.1
  have ne : (pm (hostGraph h) univ).Nonempty := nextSet_nonempty gd.1 s b.even
  have htN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
  have k0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - h.length with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  set r := Real.sqrt N with hr
  have r0 : 0 < r := Real.sqrt_pos.2 hN0
  have r2 : r ^ 2 = N := Real.sq_sqrt hN0.le
  have r1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith)
  have rR : r ≤ R := by
    rw [hr]; exact Real.sqrt_le_iff.2 ⟨R0, NR⟩
  -- the fluctuations
  set l : Finset ℕ → Perm (Fin N) → ℝ := fun B σ => 2 / j * (LA B h σ - ex (hostGraph h) (LA B h)) with hl'
  set q : Finset ℕ → Perm (Fin N) → ℝ := fun B σ => QA B h σ - ex (hostGraph h) (QA B h) with hq
  have split : ∀ B : Finset ℕ, ∀ σ ∈ pm (hostGraph h) univ, YA B h σ - Bst B h = l B σ + q B σ := by
    intro B σ hσ
    have d := fun σ hσ => YA_decomp (A := B) gd.1 j j0.ne' hj (σ := σ) hσ
    have B' : Bst B h = 2 / j * ex (hostGraph h) (LA B h) -
        (∑ i ∈ At B h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 + ex (hostGraph h) (QA B h) := by
      rw [Bst_eq, ex_congr d, ex_add]
      have : ex (hostGraph h) (fun σ => 2 / j * LA B h σ -
          (∑ i ∈ At B h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) =
          2 / j * ex (hostGraph h) (LA B h) -
            (∑ i ∈ At B h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2 := by
        have e : (fun σ => 2 / j * LA B h σ -
            (∑ i ∈ At B h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) = fun σ => 2 / j * LA B h σ +
            -((∑ i ∈ At B h, ∑ x, ∑ y, cY (hostGraph h) (rnd h i) x y) / j ^ 2) := by
          funext σ; ring
        rw [e, ex_add, ex_const_mul, ex_const ne, ← sub_eq_add_neg]
      rw [this]
    rw [d σ hσ, B']
    simp only [hl', hq]; ring
  have el : ∀ B, ex (hostGraph h) (l B) = 0 := by
    intro B
    have e : l B = fun σ => 2 / j * LA B h σ + -(2 / j * ex (hostGraph h) (LA B h)) := by
      funext σ; simp only [hl']; ring
    rw [e, ex_add, ex_const_mul, ex_const ne]; ring
  set vl : Finset ℕ → ℝ := fun B => ex (hostGraph h) (fun σ => l B σ ^ 2) with hvl
  have vlb : ∀ B, vl B ≤ 400000000 / (N : ℝ) ^ 3 * Dst B h := by
    intro B
    have v := var_LA (A := B) gd.1 s b.even
    have e : vl B = (2 / j) ^ 2 * ex (hostGraph h) (fun σ => (LA B h σ - ex (hostGraph h) (LA B h)) ^ 2) := by
      rw [← ex_const_mul]; exact ex_congr fun σ _ => by simp only [hl']; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans ?_
    have D0 := Dst_nonneg B h
    have c : (2 / j) ^ 2 * (80000000 / N) ≤ 400000000 / (N : ℝ) ^ 3 := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (mul_pos (pow_pos j0 2) hN0) (pow_pos hN0 3)]
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have m := mul_le_mul_of_nonneg_right this hN0.le
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c D0
  have vl0 : ∀ B, 0 ≤ vl B := fun B => by
    simp only [hvl]; unfold ex
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have abs_prod : ∀ (f g : Perm (Fin N) → ℝ) (c : ℝ), 0 < c →
      |ex (hostGraph h) (fun σ => f σ * g σ)| ≤
        (c * ex (hostGraph h) (fun σ => f σ ^ 2) + ex (hostGraph h) (fun σ => g σ ^ 2) / c) / 2 := by
    intro f g c c0
    have pt : ∀ x y : ℝ, x * y ≤ (c * x ^ 2 + 1 / c * y ^ 2) / 2 := by
      intro x y
      have e : (c * x ^ 2 + 1 / c * y ^ 2) / 2 - x * y = (c * x - y) ^ 2 / (2 * c) := by field_simp; ring
      have : 0 ≤ (c * x - y) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have ev : (c * ex (hostGraph h) (fun σ => f σ ^ 2) + ex (hostGraph h) (fun σ => g σ ^ 2) / c) / 2 =
        ex (hostGraph h) (fun σ => (c / 2) * f σ ^ 2 + (1 / (2 * c)) * g σ ^ 2) := by
      rw [ex_add, ex_const_mul, ex_const_mul]; field_simp
    rw [ev, abs_le]
    constructor
    · have m : ex (hostGraph h) (fun σ => -1 * (f σ * g σ)) ≤
          ex (hostGraph h) (fun σ => (c / 2) * f σ ^ 2 + (1 / (2 * c)) * g σ ^ 2) := by
        refine ex_mono fun σ _ => ?_
        have := pt (-f σ) (g σ)
        rw [neg_sq] at this
        have e : (c * f σ ^ 2 + 1 / c * g σ ^ 2) / 2 = c / 2 * f σ ^ 2 + 1 / (2 * c) * g σ ^ 2 := by
          field_simp
        linarith
      rw [ex_const_mul] at m
      linarith
    · refine ex_mono fun σ _ => ?_
      have := pt (f σ) (g σ)
      have e : (c * f σ ^ 2 + 1 / c * g σ ^ 2) / 2 = c / 2 * f σ ^ 2 + 1 / (2 * c) * g σ ^ 2 := by field_simp
      linarith
  have al1 : ∀ B : Finset ℕ, aA B h.length ≤ N / 1000 := fun B => (aA_bounds B _).2.trans (by linarith)
  -- second moment of the quadratic part
  have EQ2 : ∀ B : Finset ℕ, ex (hostGraph h) (fun σ => QA B h σ ^ 2) ≤ 200000000000000000000000000 * N := by
    intro B
    have r' := (abs_le.1 (abs_ex_QQ_sub b B B (Or.inl rfl) h hl gd)).2
    rw [if_pos rfl, ← hj, ← hR] at r'
    have e : (fun σ => QA B h σ ^ 2) = fun σ => QA B h σ * QA B h σ := by funext σ; ring
    rw [e]
    have c := (card_al_le B h).trans (mul_le_mul_of_nonneg_right (al1 B) (sq_nonneg (N : ℝ)))
    have B4 := (Bch_le (A := B) (A' := B) gd.1).trans (mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ 4))
    have t1 : 4 * ((al B h).card : ℝ) / j ^ 2 ≤ N := by
      rw [div_le_iff₀ (pow_pos j0 2)]
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have m := mul_le_mul_of_nonneg_left p hN0.le
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith
    have t2 : 10 ^ 13 / (N : ℝ) ^ 2 * Bch B B h ≤ 40000000000 * N := by
      refine (mul_le_mul_of_nonneg_left B4 (by positivity)).trans (le_of_eq ?_)
      field_simp; norm_num
    have := mul_le_mul_of_nonneg_left RN (show (0 : ℝ) ≤ 100000000000000 by norm_num)
    linarith
  have EQ1 : ∀ B : Finset ℕ, |ex (hostGraph h) (QA B h)| ≤ 10000000000000 := fun B => abs_ex_QA b B h hl gd
  have vq : ∀ B, ex (hostGraph h) (fun σ => q B σ ^ 2) ≤ ex (hostGraph h) (fun σ => QA B h σ ^ 2) := by
    intro B
    have v := ex_var_le ne (QA B h) 0
    simp only [sub_zero] at v
    exact v
  -- the four terms
  have expand : ex (hostGraph h) (fun σ => (YA A h σ - Bst A h) * (YA A' h σ - Bst A' h)) =
      ex (hostGraph h) (fun σ => l A σ * l A' σ) + ex (hostGraph h) (fun σ => l A σ * q A' σ) +
      ex (hostGraph h) (fun σ => l A' σ * q A σ) +
      (ex (hostGraph h) (fun σ => QA A h σ * QA A' h σ) -
        ex (hostGraph h) (QA A h) * ex (hostGraph h) (QA A' h)) := by
    have qq : ex (hostGraph h) (fun σ => q A σ * q A' σ) = ex (hostGraph h) (fun σ => QA A h σ * QA A' h σ) -
        ex (hostGraph h) (QA A h) * ex (hostGraph h) (QA A' h) := by
      have e : (fun σ => q A σ * q A' σ) = fun σ => QA A h σ * QA A' h σ +
          (-(ex (hostGraph h) (QA A' h)) * QA A h σ + (-(ex (hostGraph h) (QA A h)) * QA A' h σ +
            ex (hostGraph h) (QA A h) * ex (hostGraph h) (QA A' h))) := by
        funext σ; simp only [hq]; ring
      rw [e, ex_add, ex_add, ex_add, ex_const_mul, ex_const_mul, ex_const ne]; ring
    rw [← qq, ← ex_add, ← ex_add, ← ex_add]
    refine ex_congr fun σ hσ => ?_
    rw [split A σ hσ, split A' σ hσ]; ring
  have T1 : |ex (hostGraph h) (fun σ => l A σ * l A' σ)| ≤ (vl A + vl A') / 2 := by
    have := abs_prod (l A) (l A') 1 one_pos
    rwa [one_mul, div_one] at this
  have T2 : ∀ B B' : Finset ℕ, |ex (hostGraph h) (fun σ => l B σ * q B' σ)| ≤
      (r * vl B + 200000000000000000000000000 * r) / 2 := by
    intro B B'
    refine (abs_prod (l B) (q B') r r0).trans ?_
    have a : ex (hostGraph h) (fun σ => q B' σ ^ 2) / r ≤ 200000000000000000000000000 * r := by
      rw [div_le_iff₀ r0]
      refine ((vq B').trans (EQ2 B')).trans (le_of_eq ?_)
      rw [← r2]; ring
    simp only [hvl]
    linarith
  have T3 : |ex (hostGraph h) (QA A h) * ex (hostGraph h) (QA A' h)| ≤ 100000000000000000000000000 := by
    rw [abs_mul]
    exact (mul_le_mul (EQ1 A) (EQ1 A') (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have T4 := abs_ex_QQ_sub b A A' AA h hl gd
  rw [← hj, ← hR] at T4
  have T5 : |(if A = A' then 4 * ((al A h).card : ℝ) / j ^ 2 else 0) -
      (if A = A' then 4 * aA A h.length else 0)| ≤
      1 + (if A = A' then 5 * |Vst A h - aA A h.length * (h.length : ℝ) ^ 2| / (N : ℝ) ^ 2 else 0) := by
    split_ifs
    swap
    · simp
    set a := aA A h.length with ha
    have a0 := (aA_bounds A h.length).1
    set V := Vst A h - a * (h.length : ℝ) ^ 2 with hV
    have c : ((al A h).card : ℝ) = a * ((N : ℝ) - h.length) ^ 2 + V := by
      rw [card_al gd.1, hV, ← ha]; ring
    have e : 4 * ((al A h).card : ℝ) / j ^ 2 - 4 * a = 4 * a * (2 * j + 1) / j ^ 2 + 4 * V / j ^ 2 := by
      rw [c, show (N : ℝ) - h.length = j + 1 by rw [hj]; ring]
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) a0) (by linarith)) (sq_nonneg _)),
        div_le_one (pow_pos j0 2)]
      have al := al1 A
      rw [← ha] at al
      have m := mul_le_mul al (show 2 * j + 1 ≤ 3 * j by linarith) (by linarith) (by positivity)
      have m2 := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ 2 * j by linarith) j0.le
      nlinarith
    · rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_pos (pow_pos j0 2),
        div_le_div_iff₀ (pow_pos j0 2) (pow_pos hN0 2)]
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have m := mul_le_mul_of_nonneg_left p (show 0 ≤ 5 * |V| by positivity)
      have z : 0 ≤ |V| * (N : ℝ) ^ 2 := by positivity
      nlinarith
  have tri : ∀ a b c d e f g : ℝ, |a + b + c + (d - e) - g| ≤ |a| + |b| + |c| + |d - f| + |e| + |f - g| := by
    intro a b c d e f g
    have e1 : a + b + c + (d - e) - g = a + b + c + (d - f) + (-e) + (f - g) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))
      (le_of_eq (abs_neg _)))) le_rfl)
  rw [expand]
  refine (tri _ _ _ _ _ (if A = A' then 4 * ((al A h).card : ℝ) / j ^ 2 else 0) _).trans ?_
  have s1 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add T1 (T2 A A')) (T2 A' A)) T4) T3) T5
  refine s1.trans ?_
  have vA := vlb A
  have vA' := vlb A'
  have big : (vl A + vl A') / 2 + (r * vl A + 200000000000000000000000000 * r) / 2 +
      (r * vl A' + 200000000000000000000000000 * r) / 2 ≤
      400000000 / (N : ℝ) ^ 3 * r * (Dst A h + Dst A' h) + 200000000000000000000000000 * R := by
    have z := add_nonneg (vl0 A) (vl0 A')
    have m := mul_le_mul_of_nonneg_left (add_le_add vA vA') r0.le
    have m2 := mul_le_mul_of_nonneg_right r1 z
    have e : r * (400000000 / (N : ℝ) ^ 3 * Dst A h + 400000000 / (N : ℝ) ^ 3 * Dst A' h) =
        400000000 / (N : ℝ) ^ 3 * r * (Dst A h + Dst A' h) := by ring
    nlinarith
  linarith

end Schedules
