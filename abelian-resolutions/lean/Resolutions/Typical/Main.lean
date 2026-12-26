module

public import Resolutions.Typical.Prob

/-!
# Typical sets (`Typical`, lemma 3.1)
-/

@[expose] public section

namespace Resolutions.Typ

open Finset Filter
open scoped Classical
open Groups (tt pp Small)
open Groups.Typ (space fail fail_all fail_and exists_of_fail)

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable {K : ℕ} {V : Finset W} {E : Finset (Finset W)} {U : ι → Finset W}

theorem large (a : ℝ) (ha : Small a) (K : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 100 * K + 100 ≤ n ∧
    3 * (n : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) ∧ (3 * K : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) ∧
    (n : ℝ) ^ (3 / 5 : ℝ) ≤ tt a n * n ∧ 1000 * (n : ℝ) ^ (3 / 5 : ℝ) ≤ tt a n ^ 6 * n ∧ tt a n ≤ 1 / 4 ∧
    40 * (n : ℝ) ^ 2 * Real.exp (-2 * ((n : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (3 * n)) < 1 := by
  obtain ⟨a0, a1⟩ := ha
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have pw : ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop := fun e he =>
    (tendsto_rpow_atTop he).comp cast
  have t0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) := (tendsto_rpow_neg_atTop a0).comp cast
  have l5 : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (1 / 10) * (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).def (show (0 : ℝ) < 1 / 10 by norm_num)
    filter_upwards [cast.eventually h] with n hn
    have e : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg e] at hn
    exact hn
  obtain ⟨n1, h1⟩ := eventually_atTop.1 (((pw (1 / 15) (by norm_num)).eventually_ge_atTop 3).and
    (((pw (3 / 5) (by norm_num)).eventually_ge_atTop (3 * K)).and
    (((pw (1 - 7 * a - 3 / 5) (by linarith)).eventually_ge_atTop 1000).and
    ((t0.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)).and
    (((pw (1 / 5) (by norm_num)).eventually_ge_atTop 100).and (l5.and (eventually_ge_atTop (100 * K + 100))))))))
  refine ⟨n1, fun n hn => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, nK⟩ := h1 n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have tp : 0 < tt a n := Real.rpow_pos_of_pos n0 _
  have tpow : ∀ k : ℕ, tt a n ^ k * n = (n : ℝ) ^ (1 - k * a) := by
    intro k
    unfold Groups.tt
    have e : (1 : ℝ) - k * a = -a * k + 1 := by ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, e, Real.rpow_add n0, Real.rpow_one]
  have big : 1000 * (n : ℝ) ^ (3 / 5 : ℝ) ≤ tt a n ^ 6 * n := by
    have e : (n : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) ^ (1 - 7 * a - 3 / 5) = (n : ℝ) ^ (1 - 7 * a) := by
      rw [← Real.rpow_add n0]; congr 1; ring
    have h := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) by positivity)
    rw [e] at h
    have q : (n : ℝ) ^ (1 - 7 * a) ≤ tt a n ^ 6 * n := by
      rw [tpow]
      exact Real.rpow_le_rpow_of_exponent_le n1' (by push_cast; linarith)
    linarith
  refine ⟨nK, ?_, b2, ?_, big, le_of_lt b4, ?_⟩
  · have e : (n : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) ^ (1 / 15 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add n0]; norm_num
    rw [← e, mul_comm]
    exact mul_le_mul_of_nonneg_left b1 (by positivity)
  · have t1 : tt a n ≤ 1 := le_trans (le_of_lt b4) (by norm_num)
    have q : tt a n ^ 6 * n ≤ tt a n * n :=
      mul_le_mul_of_nonneg_right (by
        have := pow_le_pow_of_le_one tp.le t1 (show 1 ≤ 6 by norm_num)
        rwa [pow_one] at this) n0.le
    have : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := by positivity
    linarith
  · have e : -2 * ((n : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (3 * n) = -(2 / 3) * (n : ℝ) ^ (1 / 5 : ℝ) := by
      have q : ((n : ℝ) ^ (3 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 5 : ℝ) * n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]
        nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add n0]
        norm_num
      rw [q]
      have := n0.ne'
      field_simp
    rw [e]
    have f : 40 * (n : ℝ) ^ 2 = Real.exp (Real.log 40 + 2 * Real.log n) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log n0]
    rw [f, ← Real.exp_add]
    refine Real.exp_lt_one_iff.2 ?_
    have l40 : Real.log 40 ≤ 39 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 40 by norm_num)
      linarith
    linarith

theorem deg_le_n (S : Setting K V E U) (v : W) : deg E v ≤ Fintype.card W := by
  by_cases hv : v ∈ V
  · have h := Wts.card_adj S v
    have := card_le_univ (Wts.adj E v)
    omega
  · have : deg E v = 0 := by
      unfold Resolutions.deg
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t ht m => hv ((S.sys.triple t ht).1 m)
    omega

theorem card_E (S : Setting K V E U) : E.card ≤ Fintype.card W ^ 2 := by
  have s : ∑ v : W, deg E v = ∑ e ∈ E, e.card := by
    unfold Resolutions.deg
    have a : ∀ v : W, (E.filter fun t => v ∈ t).card = ∑ e ∈ E, if v ∈ e then 1 else 0 := fun v => card_filter _ _
    have b : ∀ e : Finset W, e.card = ∑ v : W, if v ∈ e then 1 else 0 := fun e => by
      rw [sum_boole, filter_mem_eq_inter, univ_inter]; rfl
    rw [sum_congr rfl fun v _ => a v, sum_comm]
    exact sum_congr rfl fun e _ => (b e).symm
  have t : ∑ e ∈ E, e.card = E.card * 3 := by
    rw [sum_congr rfl fun e he => (S.sys.triple e he).2.1, sum_const, smul_eq_mul]
  have u : ∑ v : W, deg E v ≤ Fintype.card W * Fintype.card W :=
    (sum_le_sum fun v _ => deg_le_n S v).trans (le_of_eq (by rw [sum_const, card_univ, smul_eq_mul]))
  rw [sq]; omega

/-- The blocks through `v` which meet `U i` are few. -/
theorem card_inside (S : Setting K V E U) {v : W} (i : ι) (hv : v ∈ V \ U i) :
    deg E v ≤ (E.filter fun e => v ∈ e ∧ e ⊆ V \ U i).card + K := by
  have vU := (mem_sdiff.1 hv).2
  have sub : (E.filter fun e => v ∈ e) ⊆ (E.filter fun e => v ∈ e ∧ e ⊆ V \ U i) ∪
      (U i).biUnion fun u => E.filter fun e => v ∈ e ∧ u ∈ e := by
    intro e he
    obtain ⟨eE, ve⟩ := mem_filter.1 he
    rw [mem_union]
    by_cases q : e ⊆ V \ U i
    · exact Or.inl (mem_filter.2 ⟨eE, ve, q⟩)
    obtain ⟨u, ue, nu⟩ := not_subset.1 q
    have uU : u ∈ U i := by
      by_contra c
      exact nu (mem_sdiff.2 ⟨(S.sys.triple e eE).1 ue, c⟩)
    exact Or.inr (mem_biUnion.2 ⟨u, uU, mem_filter.2 ⟨eE, ve, ue⟩⟩)
  have one : ∀ u ∈ U i, (E.filter fun e => v ∈ e ∧ u ∈ e).card ≤ 1 := by
    intro u hu
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨xE, xv, xu⟩ := mem_filter.1 hx
    obtain ⟨yE, yv, yu⟩ := mem_filter.1 hy
    exact Wts.block_eq S xE yE (show v ≠ u from fun q => vU (q ▸ hu)) xv xu yv yu
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum one)) _))
  rw [sum_const, smul_eq_mul, mul_one] at h
  have s := S.gaps.size i
  unfold Resolutions.deg
  omega

theorem typical : Typical := by
  intro a ha K
  obtain ⟨n0, big⟩ := large a ha K
  refine ⟨n0, fun W _ _ _ ι _ _ V E U hn S => ?_⟩
  obtain ⟨nK, x23, x3K, xt, xt6, t4, union⟩ := big (Fintype.card W) hn
  set n := Fintype.card W with hn'
  set x : ℝ := (n : ℝ) ^ (3 / 5 : ℝ) with hx
  set t := tt a n with ht
  set p := pp a n with hp
  have n0' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have t0 : 0 < t := Real.rpow_pos_of_pos n0' _
  have pt4 : p = t ^ 4 := rfl
  have p0 : 0 < p := by rw [pt4]; positivity
  have pt : p ≤ t := by
    rw [pt4]
    have := pow_le_pow_of_le_one t0.le (by linarith : t ≤ 1) (show 1 ≤ 4 by norm_num)
    rwa [pow_one] at this
  have h2 : 2 * t + p ≤ 1 := by linarith
  have x0 : 0 < x := Real.rpow_pos_of_pos n0' _
  -- the number of classes
  have Vne : V.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro q
    have := S.sys.points
    rw [q, compl_empty, card_univ] at this
    omega
  obtain ⟨v0, hv0⟩ := Vne
  have ι1 := Wts.card_ge S hv0
  have ι2 : Fintype.card ι ≤ n := by
    have h1 := Wts.card_sub_deg S hv0
    have h2' := Wts.card_adj S v0
    have h3 := card_le_univ (Wts.adj E v0)
    omega
  set q := law (ι := ι) V E U t p with hq
  have q0 : ∀ k a, 0 ≤ q k a := law_nonneg V E U t0.le p0.le h2
  have q1 : ∀ k, ∑ a, q k a = 1 := law_sum V E U t p
  set P := space q q0 q1 with hP
  set ε : ℝ := 2 * Real.exp (-2 * x ^ 2 / (3 * n)) with hε
  have ε0 : 0 ≤ ε := by positivity
  -- the probabilities of the sets of values
  have cellB : ∀ (e : {e // e ∈ E}), ∑ a ∈ ({1, 2, 3} : Finset (Fin 6)), q (.inl e) a = p := by
    intro e
    simp [hq, law, show (1 : Fin 6) ≠ 2 by decide, show (1 : Fin 6) ≠ 3 by decide, show (2 : Fin 6) ≠ 3 by decide]
    ring
  have cell1 : ∀ (e : {e // e ∈ E}) (j : Fin 3), ∑ a ∈ ({![1, 2, 3] j} : Finset (Fin 6)), q (.inl e) a = p / 3 := by
    intro e j
    rw [sum_singleton]
    fin_cases j <;> rfl
  set Bs : Fin 3 → Finset (Fin 6) := ![{2, 3}, {1}, {1, 2, 3}] with hBs
  set ws : Fin 3 → ℝ := ![t + p, t, 2 * t + p] with hws
  have nameB : ∀ (i : ι) (v : W), v ∈ V \ U i → ∀ b, ∑ a ∈ Bs b, q (.inr (i, v)) a = ws b := by
    intro i v h b
    have e : ∀ a, q (.inr (i, v)) a = (![1 - (2 * t + p), t, (t + p) / 2, (t + p) / 2, 0, 0] : Fin 6 → ℝ) a := by
      intro a
      simp only [hq, law, if_pos h]
    simp only [e]
    fin_cases b <;> simp [hBs, hws, show (1 : Fin 6) ≠ 2 by decide, show (1 : Fin 6) ≠ 3 by decide,
      show (2 : Fin 6) ≠ 3 by decide] <;> ring
  have name2 : ∀ (i : ι) (v : W), v ∈ V \ U i → ∑ a ∈ ({2} : Finset (Fin 6)), q (.inr (i, v)) a = (t + p) / 2 := by
    intro i v h
    rw [sum_singleton]; simp only [hq, law, if_pos h]; rfl
  have name3 : ∀ (i : ι) (v : W), v ∈ V \ U i → ∑ a ∈ ({3} : Finset (Fin 6)), q (.inr (i, v)) a = (t + p) / 2 := by
    intro i v h
    rw [sum_singleton]; simp only [hq, law, if_pos h]; rfl
  -- the tests
  set T1 : W → Finset {e // e ∈ E} := fun v => univ.filter fun e => v ∈ e.1 with hT1
  set T2 : W → Finset ι := fun v => univ.filter fun i => v ∈ V \ U i with hT2
  set T4 : W → ι → Fin 3 → Finset {e // e ∈ E} := fun v i j =>
    univ.filter fun e => v ∈ V \ U i ∧ e.1 ⊆ V \ U i ∧ en e.1 j = v with hT4
  set T5 : {e // e ∈ E} → Finset ι := fun e => univ.filter fun i => e.1 ⊆ V \ U i with hT5
  set c4 : ι → Fin 3 → {e // e ∈ E} → Fin 3 → Var (ι := ι) E := fun i j e =>
    ![.inl e, .inr (i, en e.1 (j + 1)), .inr (i, en e.1 (j + 2))] with hc4
  set B4 : Fin 3 → Fin 3 → Finset (Fin 6) := fun j => ![{![1, 2, 3] j}, {2}, {2}] with hB4
  set A1 : W → P.Outcome → Prop := fun v ω =>
    |(((T1 v).filter fun e => ∀ _k : Fin 1, ω (.inl e) ∈ ({1, 2, 3} : Finset (Fin 6))).card : ℝ) - (T1 v).card * p| ≤ x
    with hA1
  set A2 : W × Fin 3 → P.Outcome → Prop := fun z ω =>
    |(((T2 z.1).filter fun i => ∀ _k : Fin 1, ω (.inr (i, z.1)) ∈ Bs z.2).card : ℝ) - (T2 z.1).card * ws z.2| ≤ x
    with hA2
  set A3 : ι × Fin 3 → P.Outcome → Prop := fun z ω =>
    |(((V \ U z.1).filter fun v => ∀ _k : Fin 1, ω (.inr (z.1, v)) ∈ Bs z.2).card : ℝ) - (V \ U z.1).card * ws z.2| ≤ x
    with hA3
  set A4 : W × ι × Fin 3 → P.Outcome → Prop := fun z ω =>
    |(((T4 z.1 z.2.1 z.2.2).filter fun e => ∀ k, ω (c4 z.2.1 z.2.2 e k) ∈ B4 z.2.2 k).card : ℝ) -
      (T4 z.1 z.2.1 z.2.2).card * (p / 3 * ((t + p) / 2) ^ 2)| ≤ x with hA4
  set A5 : {e // e ∈ E} → P.Outcome → Prop := fun e ω =>
    |(((T5 e).filter fun i => ∀ k : Fin 3, ω (.inr (i, en e.1 k)) ∈ ({3} : Finset (Fin 6))).card : ℝ) -
      (T5 e).card * ((t + p) / 2) ^ 3| ≤ x with hA5
  have f1 : ∀ v, fail P (A1 v) ≤ ε := by
    intro v
    refine conc (E := E) (d := 1) (T1 v) (fun e _ => .inl e) (fun _ => {1, 2, 3})
      (fun m _ m' _ j j' h => ⟨Sum.inl.inj h, Subsingleton.elim _ _⟩) one_pos (by norm_num) x0 (n := n) ?_ p
      fun e _ => by rw [Fin.prod_univ_one]; exact cellB e
    have h : (T1 v).card ≤ deg E v := by
      refine card_le_card_of_injOn Subtype.val (fun e he => ?_) fun a _ b _ h => Subtype.ext h
      exact mem_filter.2 ⟨e.2, (mem_filter.1 he).2⟩
    exact h.trans (deg_le_n S v)
  have f2 : ∀ z, fail P (A2 z) ≤ ε := by
    rintro ⟨v, b⟩
    refine conc (E := E) (d := 1) (T2 v) (fun i _ => .inr (i, v)) (fun _ => Bs b)
      (fun m _ m' _ j j' h => ⟨(Prod.mk.inj (Sum.inr.inj h)).1, Subsingleton.elim _ _⟩) one_pos (by norm_num) x0
      (n := n) ((card_le_univ _).trans ι2) (ws b) fun i hi => by
        rw [Fin.prod_univ_one]; exact nameB i v (mem_filter.1 hi).2 b
  have f3 : ∀ z, fail P (A3 z) ≤ ε := by
    rintro ⟨i, b⟩
    refine conc (E := E) (d := 1) (V \ U i) (fun v _ => .inr (i, v)) (fun _ => Bs b)
      (fun m _ m' _ j j' h => ⟨(Prod.mk.inj (Sum.inr.inj h)).2, Subsingleton.elim _ _⟩) one_pos (by norm_num) x0
      (n := n) (card_le_univ _) (ws b) fun v hv => by
        rw [Fin.prod_univ_one]; exact nameB i v hv b
  have f4 : ∀ z, fail P (A4 z) ≤ ε := by
    rintro ⟨v, i, j⟩
    have mem : ∀ e ∈ T4 v i j, v ∈ V \ U i ∧ e.1 ⊆ V \ U i ∧ en e.1 j = v := fun e he => (mem_filter.1 he).2
    have c3 : ∀ e : {e // e ∈ E}, e.1.card = 3 := fun e => (S.sys.triple e.1 e.2).2.1
    have ne : ∀ (e : {e // e ∈ E}) (k : Fin 3), k ≠ 0 → en e.1 (j + k) ≠ en e.1 j := by
      intro e k hk h
      have := en_inj (c3 e) h
      exact hk (by
        have := congrArg (fun z => z - j) this
        simpa using this)
    have cross : ∀ e ∈ T4 v i j, ∀ e' ∈ T4 v i j, ∀ k k' : Fin 3, k ≠ 0 → k' ≠ 0 →
        en e.1 (j + k) = en e'.1 (j + k') → e = e' := by
      intro e he e' he' k k' hk hk' h
      have a : v ∈ e.1 := (mem e he).2.2 ▸ en_mem (c3 e) j
      have b : v ∈ e'.1 := (mem e' he').2.2 ▸ en_mem (c3 e') j
      have u : en e.1 (j + k) ∈ e.1 := en_mem (c3 e) _
      have u' : en e.1 (j + k) ∈ e'.1 := h ▸ en_mem (c3 e') _
      have uv : v ≠ en e.1 (j + k) := by
        rw [← (mem e he).2.2]; exact (ne e k hk).symm
      exact Subtype.ext (Wts.block_eq S e.2 e'.2 uv a u b u')
    refine conc (E := E) (d := 3) (T4 v i j) (c4 i j) (B4 j) (fun e he e' he' k k' h => ?_) (by norm_num) le_rfl x0
      (n := n) ?_ _ fun e he => ?_
    · have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      rcases three k with rfl | rfl | rfl <;> rcases three k' with rfl | rfl | rfl <;> simp [hc4] at h
      · exact ⟨h, rfl⟩
      · exact ⟨cross e he e' he' 1 1 (by decide) (by decide) h, rfl⟩
      · have q' := cross e he e' he' 1 2 (by decide) (by decide) h
        subst q'
        exact absurd (en_inj (c3 e) h) (by
          intro z
          exact absurd (add_left_cancel z) (by decide))
      · have q' := cross e he e' he' 2 1 (by decide) (by decide) h
        subst q'
        exact absurd (en_inj (c3 e) h) (by
          intro z
          exact absurd (add_left_cancel z) (by decide))
      · exact ⟨cross e he e' he' 2 2 (by decide) (by decide) h, rfl⟩
    · have h : (T4 v i j).card ≤ deg E v := by
        refine card_le_card_of_injOn Subtype.val (fun e he => ?_) fun a _ b _ h => Subtype.ext h
        exact mem_filter.2 ⟨e.2, (mem e he).2.2 ▸ en_mem (c3 e) j⟩
      exact h.trans (deg_le_n S v)
    · have inV : ∀ k, en e.1 k ∈ V \ U i := fun k => (mem e he).2.1 (en_mem (c3 e) k)
      rw [Fin.prod_univ_three]
      change (∑ a ∈ ({![1, 2, 3] j} : Finset (Fin 6)), q (.inl e) a) *
        (∑ a ∈ ({2} : Finset (Fin 6)), q (.inr (i, en e.1 (j + 1))) a) *
        (∑ a ∈ ({2} : Finset (Fin 6)), q (.inr (i, en e.1 (j + 2))) a) = _
      rw [cell1, name2 i _ (inV _), name2 i _ (inV _)]; ring
  have f5 : ∀ e, fail P (A5 e) ≤ ε := by
    intro e
    have c3 := (S.sys.triple e.1 e.2).2.1
    refine conc (E := E) (d := 3) (T5 e) (fun i k => .inr (i, en e.1 k)) (fun _ => {3}) (fun m _ m' _ j j' h => ?_)
      (by norm_num) le_rfl x0 (n := n) ((card_le_univ _).trans ι2) _ fun i hi => ?_
    · obtain ⟨a, b⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact ⟨a, en_inj c3 b⟩
    · have inV : ∀ k, en e.1 k ∈ V \ U i := fun k => (mem_filter.1 hi).2 (en_mem c3 k)
      rw [Fin.prod_univ_three, name3 i _ (inV _), name3 i _ (inV _), name3 i _ (inV _)]; ring
  -- an outcome which passes all the tests
  set Good : P.Outcome → Prop := fun ω =>
    (∀ z, A1 z ω) ∧ (∀ z, A2 z ω) ∧ (∀ z, A3 z ω) ∧ (∀ z, A4 z ω) ∧ (∀ z, A5 z ω) with hGood
  have fG : fail P Good < 1 := by
    have s1 := fail_all f1
    have s2 := fail_all f2
    have s3 := fail_all f3
    have s4 := fail_all f4
    have s5 := fail_all f5
    have h : fail P Good ≤ (Fintype.card W : ℝ) * ε + ((Fintype.card (W × Fin 3) : ℝ) * ε +
        ((Fintype.card (ι × Fin 3) : ℝ) * ε + ((Fintype.card (W × ι × Fin 3) : ℝ) * ε +
        (Fintype.card {e // e ∈ E} : ℝ) * ε))) := by
      refine (fail_and _ _).trans (add_le_add s1 ((fail_and _ _).trans (add_le_add s2
        ((fail_and _ _).trans (add_le_add s3 ((fail_and _ _).trans (add_le_add s4 s5)))))))
    have cE : (Fintype.card {e // e ∈ E} : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Fintype.card_coe]; exact_mod_cast card_E S
    have ιr : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast ι2
    have n1 : (100 : ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
    have nn : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have tot : (Fintype.card W : ℝ) + (Fintype.card (W × Fin 3) : ℝ) + (Fintype.card (ι × Fin 3) : ℝ) +
        (Fintype.card (W × ι × Fin 3) : ℝ) + (Fintype.card {e // e ∈ E} : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin, ← hn']
      push_cast
      have m : (n : ℝ) * ((Fintype.card ι : ℝ) * 3) ≤ (n : ℝ) * ((n : ℝ) * 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ιr (by norm_num)) n0'.le
      have e : (n : ℝ) * ((n : ℝ) * 3) = 3 * (n : ℝ) ^ 2 := by ring
      
      linarith
    have u : 20 * (n : ℝ) ^ 2 * ε = 40 * (n : ℝ) ^ 2 * Real.exp (-2 * x ^ 2 / (3 * n)) := by
      rw [hε]; ring
    have w := mul_le_mul_of_nonneg_right tot ε0
    rw [u] at w
    rw [← hn'] at h
    rw [← hn'] at w
    refine lt_of_le_of_lt (h.trans ?_) union
    refine le_trans (le_of_eq (by ring)) w
  obtain ⟨ω, wω, g1, g2, g3, g4, g5⟩ := exists_of_fail fG
  have lpos : ∀ k, 0 < q k (ω k) := by
    intro k
    refine lt_of_le_of_ne (q0 k _) fun h => wω.ne' ?_
    refine (show P.weight ω = 0 from prod_eq_zero (mem_univ k) h.symm)
  have adm : ∀ (i : ι) (v : W), ω (.inr (i, v)) ≠ 0 → v ∈ V \ U i := fun i v h =>
    law_zero V E U (x := (i, v)) (lpos _) h
  set dr := draw (W := W) E ω with hdr
  have inR : ∀ i v, v ∈ dr.R i ↔ ω (.inr (i, v)) ∈ ({2, 3} : Finset (Fin 6)) := fun i v => by
    show v ∈ univ.filter _ ↔ _
    rw [mem_filter]; simp
  have inT : ∀ i v, v ∈ dr.T i ↔ ω (.inr (i, v)) = 1 := fun i v => by
    show v ∈ univ.filter _ ↔ _
    rw [mem_filter]; simp
  have valid : dr.Valid V E U := by
    refine ⟨fun e he => ?_, fun i v hv => ?_, fun i v hv => ?_, fun i => ?_⟩
    · obtain ⟨y, -, rfl⟩ := mem_image.1 he
      exact y.2
    · refine adm i v fun h => ?_
      rw [inR, h] at hv
      exact absurd hv (by simp [show (0 : Fin 6) ≠ 2 by decide, show (0 : Fin 6) ≠ 3 by decide])
    · refine adm i v fun h => ?_
      rw [inT, h] at hv
      exact absurd hv zero_ne_one
    · refine disjoint_left.2 fun v a b => ?_
      rw [inR] at a
      rw [(inT i v).1 b] at a
      exact absurd a (by simp [show (1 : Fin 6) ≠ 2 by decide, show (1 : Fin 6) ≠ 3 by decide])
  -- the counts
  have cnt2 : ∀ (v : W) (B : Finset (Fin 6)), (0 : Fin 6) ∉ B →
      (univ.filter fun i : ι => ω (.inr (i, v)) ∈ B) = (T2 v).filter fun i => ∀ _k : Fin 1, ω (.inr (i, v)) ∈ B := by
    intro v B hB
    ext i
    simp only [hT2, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨adm i v fun q' => hB (q' ▸ h), fun _ => h⟩
    · exact fun h => h.2 0
  have cnt3 : ∀ (i : ι) (B : Finset (Fin 6)), (0 : Fin 6) ∉ B →
      (univ.filter fun v : W => ω (.inr (i, v)) ∈ B) = (V \ U i).filter fun v => ∀ _k : Fin 1, ω (.inr (i, v)) ∈ B := by
    intro i B hB
    ext v
    rw [mem_filter, mem_filter]
    constructor
    · intro h
      exact ⟨adm i v fun q' => hB (q' ▸ h.2), fun _ => h.2⟩
    · exact fun h => ⟨mem_univ _, h.2 0⟩
  have RT : ∀ i, dr.R i ∪ dr.T i = univ.filter fun v => ω (.inr (i, v)) ∈ Bs 2 := by
    intro i
    ext v
    rw [mem_union, inR, inT, mem_filter]
    have : ∀ z : Fin 6, (z ∈ ({2, 3} : Finset (Fin 6)) ∨ z = 1) ↔ z ∈ ({1, 2, 3} : Finset (Fin 6)) := by decide
    exact (this _).trans (by simp [hBs])
  have xK : (3 * K : ℝ) ≤ x := x3K
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have xn : x ≤ t * n := xt
  have T2c : ∀ v ∈ V, (Fintype.card ι : ℝ) - K ≤ (T2 v).card ∧ ((T2 v).card : ℝ) ≤ Fintype.card ι := by
    intro v hv
    have s := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => v ∈ U i)
    have e : (univ.filter fun i : ι => v ∉ U i) = T2 v := by
      ext i; simp [hT2, hv]
    rw [e, card_univ] at s
    have := S.gaps.name_le v hv
    refine ⟨?_, by exact_mod_cast card_le_univ _⟩
    have h : (Fintype.card ι : ℝ) ≤ (T2 v).card + K := by exact_mod_cast (show Fintype.card ι ≤ (T2 v).card + K by omega)
    linarith
  have sizes : dr.Sizes a V := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun i => ?_, fun v => ?_⟩
    · have c : deg dr.E₀ v = ((T1 v).filter fun e => ∀ _k : Fin 1, ω (.inl e) ∈ ({1, 2, 3} : Finset (Fin 6))).card := by
        unfold Resolutions.deg
        change ((( univ.filter fun e : {e // e ∈ E} => ω (.inl e) ∈ ({1, 2, 3} : Finset (Fin 6))).image
          Subtype.val).filter fun t => v ∈ t).card = _
        rw [filter_image, card_image_of_injective _ Subtype.val_injective, filter_filter, hT1, filter_filter]
        exact congrArg card (filter_congr fun e _ => ⟨fun h => ⟨h.2, fun _ => h.1⟩, fun h => ⟨h.2 0, h.1⟩⟩)
      have dg : ((T1 v).card : ℝ) = deg E v := by
        have : (T1 v).card = deg E v := by
          unfold Resolutions.deg
          refine card_bij (fun e _ => e.1) (fun e he => mem_filter.2 ⟨e.2, (mem_filter.1 he).2⟩)
            (fun a _ b _ h => Subtype.ext h) fun e he => ?_
          obtain ⟨eE, ve⟩ := mem_filter.1 he
          exact ⟨⟨e, eE⟩, mem_filter.2 ⟨mem_univ _, ve⟩, rfl⟩
        exact_mod_cast this
      have lo : (Fintype.card ι : ℝ) ≤ deg E v + K := by exact_mod_cast Wts.card_sub_deg S hv
      have hi : (deg E v : ℝ) ≤ Fintype.card ι := by exact_mod_cast Wts.deg_le S hv
      have h := abs_le.1 (g1 v)
      rw [← c, dg] at h
      have pK : p * K ≤ K := mul_le_of_le_one_left K0 (by linarith)
      have a1 := mul_le_mul_of_nonneg_left hi p0.le
      have a2 := mul_le_mul_of_nonneg_left lo p0.le
      change |(deg dr.E₀ v : ℝ) - p * Fintype.card ι| ≤ (n : ℝ) ^ (2 / 3 : ℝ)
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    · have r : (univ.filter fun i => v ∈ dr.R i) = (T2 v).filter fun i => ∀ _k : Fin 1, ω (.inr (i, v)) ∈ Bs 0 := by
        rw [← cnt2 v (Bs 0) (by rw [hBs]; decide)]
        exact filter_congr fun i _ => (inR i v).trans (by simp [hBs])
      have tT : (univ.filter fun i => v ∈ dr.T i) = (T2 v).filter fun i => ∀ _k : Fin 1, ω (.inr (i, v)) ∈ Bs 1 := by
        rw [← cnt2 v (Bs 1) (by rw [hBs]; decide)]
        exact filter_congr fun i _ => (inT i v).trans (by simp [hBs])
      have h0 := abs_le.1 (g2 (v, 0))
      have h1' := abs_le.1 (g2 (v, 1))
      rw [← r] at h0
      rw [← tT] at h1'
      have w0 : ws 0 = t + p := rfl
      have w1 : ws 1 = t := rfl
      rw [w0] at h0
      rw [w1] at h1'
      obtain ⟨lo, hi⟩ := T2c v hv
      have pK : p * K ≤ K := mul_le_of_le_one_left K0 (by linarith)
      have a1 := mul_le_mul_of_nonneg_left hi p0.le
      have a2 := mul_le_mul_of_nonneg_left (show (Fintype.card ι : ℝ) ≤ (T2 v).card + K by linarith) p0.le
      have e : ((T2 v).card : ℝ) * (t + p) - (T2 v).card * t = p * (T2 v).card := by ring
      change |((univ.filter fun i => v ∈ dr.R i).card : ℝ) - (univ.filter fun i => v ∈ dr.T i).card -
        p * Fintype.card ι| ≤ (n : ℝ) ^ (2 / 3 : ℝ)
      rw [abs_le]
      constructor <;> linarith [h0.1, h0.2, h1'.1, h1'.2]
    · have h := (abs_le.1 (g3 (i, 2))).2
      have c : (dr.R i ∪ dr.T i).card = ((V \ U i).filter fun v => ∀ _k : Fin 1, ω (.inr (i, v)) ∈ Bs 2).card := by
        rw [RT, cnt3 i (Bs 2) (by rw [hBs]; decide)]
      rw [← c] at h
      have w2 : ws 2 = 2 * t + p := rfl
      rw [w2] at h
      have le : ((V \ U i).card : ℝ) ≤ n := by exact_mod_cast card_le_univ (V \ U i)
      have a1 := mul_le_mul_of_nonneg_right le (show 0 ≤ 2 * t + p by linarith)
      have a2 := mul_le_mul_of_nonneg_left pt n0'.le
      have e : (n : ℝ) * (2 * t + p) = 2 * (t * n) + n * p := by ring
      have e2 : (n : ℝ) * t = t * n := mul_comm _ _
      change _ ≤ 6 * t * n
      have e3 : 6 * t * (n : ℝ) = 6 * (t * n) := by ring
      linarith
    · have h := (abs_le.1 (g2 (v, 2))).2
      have c : (univ.filter fun i => v ∈ dr.R i ∪ dr.T i) =
          (T2 v).filter fun i => ∀ _k : Fin 1, ω (.inr (i, v)) ∈ Bs 2 := by
        rw [← cnt2 v (Bs 2) (by rw [hBs]; decide)]
        refine filter_congr fun i _ => ?_
        rw [RT, mem_filter]
        simp
      rw [← c] at h
      have w2 : ws 2 = 2 * t + p := rfl
      rw [w2] at h
      have le : ((T2 v).card : ℝ) ≤ n := by exact_mod_cast (card_le_univ (T2 v)).trans ι2
      have a1 := mul_le_mul_of_nonneg_right le (show 0 ≤ 2 * t + p by linarith)
      have a2 := mul_le_mul_of_nonneg_left pt n0'.le
      have e : (n : ℝ) * (2 * t + p) = 2 * (t * n) + n * p := by ring
      have e2 : (n : ℝ) * t = t * n := mul_comm _ _
      change _ ≤ 6 * t * n
      have e3 : 6 * t * (n : ℝ) = 6 * (t * n) := by ring
      linarith
  -- many choices
  have ιlo : (n : ℝ) / 3 ≤ (Fintype.card ι : ℝ) - 3 * K := by
    rw [div_le_iff₀ (by norm_num)]
    have h : n + 9 * K ≤ 3 * Fintype.card ι := by omega
    have h' : (n : ℝ) + 9 * K ≤ 3 * Fintype.card ι := by exact_mod_cast h
    linarith
  have t61 : 1000 * x ≤ t ^ 6 * n := xt6
  have rich : dr.Rich a V E U (Typ.pt E ω) (R1 E ω) := by
    refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun e he => ?_⟩
    · have : ω (.inr (i, v)) = 2 := (mem_filter.1 hv).2
      simp [inR, this]
    · have vV := (mem_sdiff.1 hv).1
      set G : Fin 3 → Finset {e // e ∈ E} := fun j =>
        (T4 v i j).filter fun e => ∀ k, ω (c4 i j e k) ∈ B4 j k with hG
      have disj : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint G := by
        intro j _ j' _ ne
        refine disjoint_left.2 fun e h h' => ne ?_
        have a1 := (mem_filter.1 (mem_filter.1 h).1).2.2.2
        have a2 := (mem_filter.1 (mem_filter.1 h').1).2.2.2
        exact en_inj (S.sys.triple e.1 e.2).2.1 (a1.trans a2.symm)
      have sub : (univ.biUnion G).image Subtype.val ⊆
          dr.E₀.filter fun e => v ∈ e ∧ Typ.pt E ω e = v ∧ e.erase v ⊆ R1 E ω i := by
        intro e' he'
        obtain ⟨e, he, rfl⟩ := mem_image.1 he'
        obtain ⟨j, -, hj⟩ := mem_biUnion.1 he
        obtain ⟨hT, hv'⟩ := mem_filter.1 hj
        obtain ⟨-, -, inside, num⟩ := mem_filter.1 hT
        have c3 := (S.sys.triple e.1 e.2).2.1
        have h0 : ω (.inl e) = ![1, 2, 3] j := mem_singleton.1 (hv' 0)
        have h1 : ω (.inr (i, en e.1 (j + 1))) = 2 := mem_singleton.1 (hv' 1)
        have h2'' : ω (.inr (i, en e.1 (j + 2))) = 2 := mem_singleton.1 (hv' 2)
        have vm : v ∈ e.1 := num ▸ en_mem c3 j
        refine mem_filter.2 ⟨mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩, vm, ?_, ?_⟩
        · rw [h0]; fin_cases j <;> simp
        · rw [pt_eq E e.2 (show ω (.inl ⟨e.1, e.2⟩) = ![1, 2, 3] j from h0), num]
        · intro u hu
          obtain ⟨uv, ue⟩ := mem_erase.1 hu
          rw [← en_image c3] at ue
          obtain ⟨k, -, rfl⟩ := mem_image.1 ue
          have three : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by decide
          rcases three j k with q' | q' | q' <;> rw [q'] at uv ⊢
          · exact absurd num uv
          · exact mem_filter.2 ⟨mem_univ _, h1⟩
          · exact mem_filter.2 ⟨mem_univ _, h2''⟩
      have card := card_le_card sub
      rw [card_image_of_injective _ Subtype.val_injective, card_biUnion (fun j _ j' _ ne =>
        disj (mem_univ j) (mem_univ j') ne)] at card
      have cardR : ∑ j : Fin 3, ((G j).card : ℝ) ≤
          ((dr.E₀.filter fun e => v ∈ e ∧ Typ.pt E ω e = v ∧ e.erase v ⊆ R1 E ω i).card : ℝ) := by
        exact_mod_cast card
      have each : ∀ j : Fin 3, ((T4 v i j).card : ℝ) * (p / 3 * ((t + p) / 2) ^ 2) - x ≤ (G j).card := by
        intro j
        have h := (abs_le.1 (g4 (v, i, j))).1
        change -x ≤ ((G j).card : ℝ) - (T4 v i j).card * (p / 3 * ((t + p) / 2) ^ 2) at h
        linarith
      have s := (sum_le_sum fun j (_ : j ∈ univ) => each j).trans cardR
      rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
      have many : (n : ℝ) / 3 ≤ ∑ j : Fin 3, ((T4 v i j).card : ℝ) := by
        have cover : (E.filter fun e => v ∈ e ∧ e ⊆ V \ U i) ⊆
            (univ.biUnion fun j => T4 v i j).image Subtype.val := by
          intro e he
          obtain ⟨eE, ve, inside⟩ := mem_filter.1 he
          have c3 := (S.sys.triple e eE).2.1
          rw [← en_image c3] at ve
          obtain ⟨j, -, hj⟩ := mem_image.1 ve
          exact mem_image.2 ⟨⟨e, eE⟩, mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hv, inside, hj⟩⟩, rfl⟩
        have h1 := (card_le_card cover).trans (card_image_le.trans card_biUnion_le)
        have h2' := card_inside S i hv
        have h3 := Wts.card_sub_deg S vV
        have h4 : Fintype.card ι ≤ (∑ j : Fin 3, (T4 v i j).card) + 2 * K := by omega
        have h5 : (Fintype.card ι : ℝ) ≤ (∑ j : Fin 3, ((T4 v i j).card : ℝ)) + 2 * K := by exact_mod_cast h4
        linarith
      have w : t ^ 6 / 12 ≤ p / 3 * ((t + p) / 2) ^ 2 := by
        have a1 := pow_le_pow_left₀ (show 0 ≤ t / 2 by positivity) (show t / 2 ≤ (t + p) / 2 by linarith) 2
        have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ p / 3 by positivity)
        have e : p / 3 * (t / 2) ^ 2 = t ^ 6 / 12 := by rw [pt4]; ring
        linarith
      have q' := mul_le_mul many w (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have e : (n : ℝ) / 3 * (t ^ 6 / 12) = t ^ 6 * n / 36 := by ring
      have e2 : ((3 : ℕ) : ℝ) * x = 3 * x := by norm_num
      change t ^ 6 * n / 100 ≤ _
      linarith
    · set y : {e // e ∈ E} := ⟨e, he⟩ with hy
      have c3 := (S.sys.triple e he).2.1
      have sub : ((T5 y).filter fun i => ∀ k : Fin 3, ω (.inr (i, en y.1 k)) ∈ ({3} : Finset (Fin 6))) ⊆
          univ.filter fun i => e ⊆ dr.R i \ R1 E ω i := by
        intro i hi
        have h := (mem_filter.1 hi).2
        refine mem_filter.2 ⟨mem_univ _, fun u hu => ?_⟩
        rw [← en_image c3] at hu
        obtain ⟨k, -, rfl⟩ := mem_image.1 hu
        have e3 : ω (.inr (i, en e k)) = 3 := mem_singleton.1 (h k)
        refine mem_sdiff.2 ⟨(inR _ _).2 (by simp [e3]), fun c => ?_⟩
        have := (mem_filter.1 c).2
        rw [e3] at this
        exact absurd this (by simp [show (3 : Fin 6) ≠ 2 by decide])
      have cardR : (((T5 y).filter fun i => ∀ k : Fin 3, ω (.inr (i, en y.1 k)) ∈ ({3} : Finset (Fin 6))).card : ℝ) ≤
          (univ.filter fun i => e ⊆ dr.R i \ R1 E ω i).card := by exact_mod_cast card_le_card sub
      have h := (abs_le.1 (g5 y)).1
      have many : (n : ℝ) / 3 ≤ (T5 y).card := by
        have cover : (univ : Finset ι) ⊆ T5 y ∪ e.biUnion fun v => univ.filter fun i => v ∈ U i := by
          intro i _
          rw [mem_union]
          by_cases q' : e ⊆ V \ U i
          · exact Or.inl (mem_filter.2 ⟨mem_univ _, q'⟩)
          obtain ⟨u, ue, nu⟩ := not_subset.1 q'
          have uU : u ∈ U i := by
            by_contra c
            exact nu (mem_sdiff.2 ⟨(S.sys.triple e he).1 ue, c⟩)
          exact Or.inr (mem_biUnion.2 ⟨u, ue, mem_filter.2 ⟨mem_univ _, uU⟩⟩)
        have h1 := (card_le_card cover).trans (card_union_le _ _)
        have h2' := card_biUnion_le.trans (sum_le_sum fun v (hv : v ∈ e) =>
          S.gaps.name_le v ((S.sys.triple e he).1 hv))
        rw [sum_const, smul_eq_mul, c3] at h2'
        rw [card_univ] at h1
        have h3 : Fintype.card ι ≤ (T5 y).card + 3 * K := by omega
        have h4 : (Fintype.card ι : ℝ) ≤ (T5 y).card + 3 * K := by exact_mod_cast h3
        linarith
      have w : t ^ 3 / 8 ≤ ((t + p) / 2) ^ 3 := by
        have a1 := pow_le_pow_left₀ (show 0 ≤ t / 2 by positivity) (show t / 2 ≤ (t + p) / 2 by linarith) 3
        have e : (t / 2) ^ 3 = t ^ 3 / 8 := by ring
        linarith
      have q' := mul_le_mul many w (by positivity) (Nat.cast_nonneg _)
      have e' : (n : ℝ) / 3 * (t ^ 3 / 8) = t ^ 3 * n / 24 := by ring
      have t63 : t ^ 6 * n ≤ t ^ 3 * n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0.le (by linarith) (by norm_num)) n0'.le
      change t ^ 3 * n / 100 ≤ _
      linarith
  exact ⟨dr, Typ.pt E ω, R1 E ω, valid, sizes, rich⟩

end Resolutions.Typ
