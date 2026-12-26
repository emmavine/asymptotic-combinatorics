module

public import Schedules.Lemma8A

/-!
# Lemma 8: concentration of the number of 4-cycles of `F_t`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N : ℕ}

/-! ## Lemma 8 -/

noncomputable def j8 (N k : ℕ) : ℝ := (N : ℝ) - 1 - k

noncomputable def lam8 (N k : ℕ) : ℝ := 4 / j8 N k - 2 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2

noncomputable def d8 (N k : ℕ) : ℝ :=
  4 / j8 N k * (N * (k : ℝ) ^ 3 - (k : ℝ) ^ 3 - 2 * N * (k : ℝ) ^ 2 + N * k) +
    2 * ((k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3) * (1 + 2 * ((k : ℝ) / N) / j8 N k) /
      j8 N k ^ 2 -
    4 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) / j8 N k ^ 3

theorem facts8 (b : Big N) {k : ℕ} (hk : k < N / 1000) :
    1000 * (k : ℝ) ≤ N ∧ 998 / 1000 * (N : ℝ) ≤ j8 N k ∧ 0 < j8 N k := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have : 1000 * (k : ℝ) ≤ N := by exact_mod_cast (show 1000 * k ≤ N by omega)
  refine ⟨this, ?_, ?_⟩ <;> · unfold j8; linarith

theorem lam8_bounds (b : Big N) {k : ℕ} (hk : k < N / 1000) : 0 ≤ lam8 N k ∧ lam8 N k ≤ 5 / N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨kN, jN, j0⟩ := facts8 b hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have q0 : 0 ≤ (k : ℝ) / N := div_nonneg k0 hN0.le
  have q1 : (k : ℝ) / N ≤ 1 / 1000 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have a : 4 / j8 N k ≤ 5 / N := by rw [div_le_div_iff₀ j0 hN0]; linarith
  have q2 : 2 * ((k : ℝ) / N) / j8 N k ≤ 1 := by rw [div_le_one j0]; linarith
  have q20 : 0 ≤ 2 * ((k : ℝ) / N) / j8 N k := div_nonneg (by linarith) j0.le
  have c : 2 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 ≤ 4 / j8 N k := by
    rw [div_le_div_iff₀ (pow_pos j0 2) j0]
    have : 2 * (1 + 2 * ((k : ℝ) / N) / j8 N k) ≤ 4 * j8 N k := by linarith
    have := mul_le_mul_of_nonneg_right this j0.le
    rw [sq]; linarith
  have c0 : 0 ≤ 2 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  unfold lam8; constructor <;> linarith

set_option maxHeartbeats 1600000 in
theorem drift8 (b : Big N) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (g : Good N h) :
    |(qKern N).mean (fun a => Kst (hostGraph (h ++ [a])) (h ++ [a]).length) h -
      ((1 - lam8 N h.length) * Kst (hostGraph h) h.length + d8 N h.length)| ≤ N * Rn N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  set k := h.length with hk
  obtain ⟨kN, jN, j0⟩ := facts8 b hl
  have s := sizes_of b hl.le
  have host := isHost_of_sched g.1
  rw [← hk] at host
  have reg := g.2
  rw [← hk, ← hR] at reg
  have ne := nextSet_nonempty g.1 (hk ▸ s) b.even
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have step : ∀ a ∈ nextSet h, Kst (hostGraph (h ++ [a])) (h ++ [a]).length =
      Kst (hostGraph h) k + 4 * Pst (hostGraph h) a + 2 * Ust (hostGraph h) a := by
    intro a ha
    have nf := next_notMem_fN ha
    have inv := (mem_nextSet.1 ha).1
    unfold Kst tr4
    rw [fm_snoc g.1 ha nf, tr4_add host inv nf]
    rw [List.length_append, List.length_singleton, ← hk]
    unfold tr4
    push_cast; ring
  have mean : (qKern N).mean (fun a => Kst (hostGraph (h ++ [a])) (h ++ [a]).length) h =
      Kst (hostGraph h) k + 4 * ex (hostGraph h) (Pst (hostGraph h)) + 2 * ex (hostGraph h) (Ust (hostGraph h)) := by
    rw [mean_congr_next ne (g := fun a => Kst (hostGraph h) k + 4 * Pst (hostGraph h) a + 2 * Ust (hostGraph h) a) step, mean_ex ne,
      ex_add, ex_add, ex_const_mul, ex_const_mul, ex_const (show (pm (hostGraph h) univ).Nonempty from ne)]
  have P := abs_ex_linear_sub host s b.even reg R0 RN (fun x y => (fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) x y)
    (fun x y => cube_nonneg x y)
  have e1 : ex (hostGraph h) (fun σ => ∑ x, (fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) x (σ x)) = ex (hostGraph h) (Pst (hostGraph h)) := rfl
  have e2 : ∑ x : Fin N, ∑ y, (fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) x y = (N : ℝ) * (k : ℝ) ^ 3 := by
    simp only [cube_row host]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2, sum_gi_cube host, show (N : ℝ) - 1 - (k : ℝ) = j8 N k from rfl] at P
  have U := abs_ex_Ust_sub host s b.even reg R1 RN
  rw [sum_chi host, show (N : ℝ) - 1 - (k : ℝ) = j8 N k from rfl] at U
  set W := ∑ x, ∑ y, fm (hostGraph h) x y * ((k : ℝ) - 1 - (fm (hostGraph h) * fm (hostGraph h)) x y) ^ 2 with hW
  set W0 := (N : ℝ) * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2 with hW0
  -- the codegree sum
  have Wd : |W - W0| ≤ N * k * (R * (2 * k + 2)) := by
    have c : (k : ℝ) ^ 2 / N ≤ k := by
      rw [div_le_iff₀ hN0, sq]; exact mul_le_mul_of_nonneg_left (by linarith) k0
    have c0 : 0 ≤ (k : ℝ) ^ 2 / N := by positivity
    have a0 : W0 = ∑ x : Fin N, ∑ y, fm (hostGraph h) x y * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2 := by
      simp only [← sum_mul, sum_fm host]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hW0]
      try ring
    have a1 : (N : ℝ) * k * (R * (2 * k + 2)) = ∑ x : Fin N, ∑ y, fm (hostGraph h) x y * (R * (2 * k + 2)) := by
      simp only [← sum_mul, sum_fm host]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      try ring
    rw [hW, a0, a1, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (fm_nonneg _ _)]
    by_cases q : x = y
    · rw [q, fm_diag, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (fm_nonneg _ _)
    have cd := abs_cod_sub reg q
    have cl := cod_le host x y
    have cl0 : 0 ≤ (fm (hostGraph h) * fm (hostGraph h)) x y := fm_prod_nonneg
    have e : ((k : ℝ) - 1 - (fm (hostGraph h) * fm (hostGraph h)) x y) ^ 2 - ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2 =
        ((k : ℝ) ^ 2 / N - (fm (hostGraph h) * fm (hostGraph h)) x y) * (2 * k - 2 - (fm (hostGraph h) * fm (hostGraph h)) x y - (k : ℝ) ^ 2 / N) := by ring
    rw [e, abs_mul]
    refine mul_le_mul (by rwa [abs_sub_comm]) ?_ (abs_nonneg _) R0
    rw [abs_le]; constructor <;> linarith
  have T3 := abs_tr3_sub host reg (show 0 < N by have := b.large; omega)
  have jne := j0.ne'
  have key : (Kst (hostGraph h) k + 4 * ex (hostGraph h) (Pst (hostGraph h)) + 2 * ex (hostGraph h) (Ust (hostGraph h))) - ((1 - lam8 N k) * Kst (hostGraph h) k + d8 N k) =
      4 * (ex (hostGraph h) (Pst (hostGraph h)) - ((N : ℝ) * (k : ℝ) ^ 3 - tr3 (hostGraph h) - tr4 (hostGraph h)) / j8 N k) +
      2 * (ex (hostGraph h) (Ust (hostGraph h)) - (((k : ℝ) ^ 2 * N ^ 2 - 2 * k ^ 2 * (k + 1) * N + N * k + 2 * tr3 (hostGraph h) + tr4 (hostGraph h)) *
        (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 - 2 * W / j8 N k ^ 3)) +
      (-(4 / j8 N k) * (tr3 (hostGraph h) - (k : ℝ) ^ 3) + 4 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 * (tr3 (hostGraph h) - (k : ℝ) ^ 3) -
        4 * (W - W0) / j8 N k ^ 3) := by
    simp only [lam8, d8, ← hW0]
    unfold Kst
    field_simp
    ring
  rw [mean, key]
  have kj : (k : ℝ) / j8 N k ≤ 1003 / 1000000 := by rw [div_le_div_iff₀ j0 (by norm_num)]; linarith
  have kj0 : 0 ≤ (k : ℝ) / j8 N k := div_nonneg k0 j0.le
  have j4 : 0 ≤ 4 / j8 N k := div_nonneg (by norm_num) j0.le
  have A1 : |4 * (ex (hostGraph h) (Pst (hostGraph h)) - ((N : ℝ) * (k : ℝ) ^ 3 - tr3 (hostGraph h) - tr4 (hostGraph h)) / j8 N k)| ≤ N * R / 10 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    refine (mul_le_mul_of_nonneg_left P (by norm_num)).trans ?_
    have e : 4 * (3000000 * ((R + 1) / (N : ℝ) ^ 2) * ((N : ℝ) * (k : ℝ) ^ 3) / j8 N k) =
        12000000 * (R + 1) * (((k : ℝ) / j8 N k) * (k : ℝ) ^ 2) / N := by field_simp; ring
    rw [e, div_le_iff₀ hN0]
    have k2 : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 1000000 := by
      have := pow_le_pow_left₀ k0 (show (k : ℝ) ≤ N / 1000 by linarith) 2
      rw [div_pow] at this; norm_num at this ⊢; linarith
    have m := mul_le_mul kj k2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1003 / 1000000)
    have m' := mul_le_mul_of_nonneg_left m (show (0 : ℝ) ≤ 12000000 * (R + 1) by linarith)
    have z : 0 ≤ R * (N : ℝ) ^ 2 := by positivity
    have z2 : (N : ℝ) ^ 2 ≤ R * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) R1
    nlinarith
  have A2 : |2 * (ex (hostGraph h) (Ust (hostGraph h)) - (((k : ℝ) ^ 2 * N ^ 2 - 2 * k ^ 2 * (k + 1) * N + N * k + 2 * tr3 (hostGraph h) + tr4 (hostGraph h)) *
        (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 - 2 * W / j8 N k ^ 3))| ≤ 14 * R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have T3' : |tr3 (hostGraph h) - (k : ℝ) ^ 3| / j8 N k ≤ (N : ℝ) * R * (1003 / 1000000) := by
    refine (div_le_div_of_nonneg_right T3 j0.le).trans ?_
    have e : (N : ℝ) * k * R / j8 N k = N * R * ((k : ℝ) / j8 N k) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left kj (by positivity)
  have A3 : |-(4 / j8 N k) * (tr3 (hostGraph h) - (k : ℝ) ^ 3)| ≤ N * R / 100 := by
    rw [abs_mul, abs_neg, abs_of_nonneg j4, div_mul_eq_mul_div, mul_div_assoc]
    have : 0 ≤ (N : ℝ) * R := by positivity
    linarith
  have A4 : |4 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 * (tr3 (hostGraph h) - (k : ℝ) ^ 3)| ≤ N * R / 100 := by
    have q1 : 2 * ((k : ℝ) / N) / j8 N k ≤ 1 := by
      rw [div_le_one j0, mul_div_assoc', div_le_iff₀ hN0]
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ j8 N k by linarith) hN0.le
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ j8 N k by linarith) k0
      have := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ N by linarith) j0.le
      nlinarith
    have q0 : 0 ≤ 2 * ((k : ℝ) / N) / j8 N k := div_nonneg (by positivity) j0.le
    have c : 4 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 ≤ 4 / j8 N k := by
      rw [div_le_div_iff₀ (pow_pos j0 2) j0, sq]
      have := mul_le_mul_of_nonneg_right (show (1 + 2 * ((k : ℝ) / N) / j8 N k) ≤ j8 N k by linarith) j0.le
      linarith
    have c0 : 0 ≤ 4 * (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg c0]
    refine (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    have : 0 ≤ (N : ℝ) * R := by positivity
    linarith
  have A5 : |4 * (W - W0) / j8 N k ^ 3| ≤ N * R / 10 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_pos (pow_pos j0 3),
      div_le_iff₀ (pow_pos j0 3)]
    refine (mul_le_mul_of_nonneg_left Wd (by norm_num)).trans ?_
    have k1 : (k : ℝ) * (2 * k + 2) ≤ j8 N k ^ 2 / 100 := by
      have a : 100 * (k : ℝ) ≤ j8 N k := by linarith
      have c : 100 * (2 * (k : ℝ) + 2) ≤ j8 N k := by linarith
      have := mul_le_mul a c (by linarith) j0.le
      rw [sq]; nlinarith
    have m := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 4 * N * R by positivity)
    have m2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ j8 N k by linarith)
      (show (0 : ℝ) ≤ N * R * j8 N k ^ 2 by positivity)
    have z : 0 ≤ (N : ℝ) * R * j8 N k ^ 3 := mul_nonneg (by positivity) (pow_nonneg j0.le 3)
    have e : (N : ℝ) * R / 10 * j8 N k ^ 3 = N * R * j8 N k ^ 3 / 10 := by ring
    have e2 : (N : ℝ) * R * j8 N k ^ 2 * j8 N k = N * R * j8 N k ^ 3 := by ring
    rw [e]; nlinarith
  have NR : 14 * R ≤ N * R / 2 := by
    have := mul_le_mul_of_nonneg_right (show (28 : ℝ) ≤ N by linarith) R0
    linarith
  have z : 0 ≤ (N : ℝ) * R := by positivity
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add A1 A2)) ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add A3 A4)) A5))).trans ?_
  linarith

set_option maxHeartbeats 800000 in
theorem var8 (b : Big N) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (g : Good N h) :
    (qKern N).mean (fun a => (Kst (hostGraph (h ++ [a])) (h ++ [a]).length -
      (qKern N).mean (fun b => Kst (hostGraph (h ++ [b])) (h ++ [b]).length) h) ^ 2) h ≤
      3000 * (N : ℝ) ^ 3 * Rn N ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  set k := h.length with hk
  obtain ⟨kN, jN, j0⟩ := facts8 b hl
  have s := sizes_of b hl.le
  have host := isHost_of_sched g.1
  rw [← hk] at host
  have reg := g.2
  rw [← hk, ← hR] at reg
  have ne := nextSet_nonempty g.1 (hk ▸ s) b.even
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ne' : (pm (hostGraph h) univ).Nonempty := ne
  have step : ∀ a ∈ nextSet h, Kst (hostGraph (h ++ [a])) (h ++ [a]).length =
      Kst (hostGraph h) k + (4 * Pst (hostGraph h) a + 2 * Ust (hostGraph h) a) := by
    intro a ha
    have nf := next_notMem_fN ha
    have inv := (mem_nextSet.1 ha).1
    unfold Kst tr4
    rw [fm_snoc g.1 ha nf, tr4_add host inv nf]
    rw [List.length_append, List.length_singleton, ← hk]
    unfold tr4
    push_cast; ring
  set X : Perm (Fin N) → ℝ := fun a => 4 * Pst (hostGraph h) a + 2 * Ust (hostGraph h) a with hX
  have mean : (qKern N).mean (fun a => Kst (hostGraph (h ++ [a])) (h ++ [a]).length) h = Kst (hostGraph h) k + ex (hostGraph h) X := by
    rw [mean_congr_next ne (g := fun a => Kst (hostGraph h) k + X a) step, mean_ex ne, ex_add, ex_const ne']
  rw [mean, mean_congr_next ne (g := fun a => (X a - ex (hostGraph h) X) ^ 2)
    (fun a ha => by rw [step a ha]; simp only [hX]; ring), mean_ex ne]
  have VP : ex (hostGraph h) (fun σ => (Pst (hostGraph h) σ - ex (hostGraph h) (Pst (hostGraph h))) ^ 2) ≤ 80 * (N : ℝ) ^ 3 * R ^ 2 := by
    have v := ex_var_linear_le host s b.even (fun x y => (fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) x y) (2 * ((k : ℝ) ^ 3 / N))
      (2 * (k * R)) (fun x y a => ?_)
    · refine v.trans ?_
      have k2 : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 1000000 := by
        have := pow_le_pow_left₀ k0 (show (k : ℝ) ≤ N / 1000 by linarith) 2
        rw [div_pow] at this; norm_num at this ⊢; linarith
      have m := mul_le_mul_of_nonneg_left k2 (show (0 : ℝ) ≤ 80000000 * N * R ^ 2 by positivity)
      have e : 20000000 * (N : ℝ) * (2 * (k * R)) ^ 2 = 80000000 * N * R ^ 2 * (k : ℝ) ^ 2 := by ring
      have e2 : 80000000 * (N : ℝ) * R ^ 2 * ((N : ℝ) ^ 2 / 1000000) = 80 * (N : ℝ) ^ 3 * R ^ 2 := by ring
      rw [e]; linarith
    · have c1 := abs_cube_sub host reg a
      have c2 := abs_cube_sub host reg a.symm
      have e : (fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) x y + (fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) y x - 2 * ((k : ℝ) ^ 3 / N) =
          ((fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) x y - (k : ℝ) ^ 3 / N) + ((fm (hostGraph h) * fm (hostGraph h) * fm (hostGraph h)) y x - (k : ℝ) ^ 3 / N) := by ring
      rw [e, two_mul ((k : ℝ) * R)]
      exact (abs_add_le _ _).trans (add_le_add c1 c2)
  have VU : ex (hostGraph h) (fun σ => (Ust (hostGraph h) σ - ex (hostGraph h) (Ust (hostGraph h))) ^ 2) ≤ (N : ℝ) ^ 3 * R ^ 2 := by
    refine (ex_var_le ne' (Ust (hostGraph h)) 0).trans ?_
    have e : ∀ σ ∈ pm (hostGraph h) univ, (Ust (hostGraph h) σ - 0) ^ 2 ≤ (N : ℝ) ^ 3 * R ^ 2 := by
      intro σ _
      have u := Ust_le host σ
      have a := pow_le_pow_left₀ u.1 u.2 2
      have k2 : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ k0 (by linarith) 2
      have m := mul_le_mul_of_nonneg_left k2 (sq_nonneg (N : ℝ))
      have m2 := mul_le_mul_of_nonneg_left NR (show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity)
      rw [sub_zero]
      refine a.trans ?_
      rw [mul_pow]; nlinarith
    exact (ex_mono e).trans (le_of_eq (ex_const ne' _))
  have split : ∀ σ : Perm (Fin N), (X σ - ex (hostGraph h) X) ^ 2 ≤
      32 * (Pst (hostGraph h) σ - ex (hostGraph h) (Pst (hostGraph h))) ^ 2 + 8 * (Ust (hostGraph h) σ - ex (hostGraph h) (Ust (hostGraph h))) ^ 2 := by
    intro σ
    have m : ex (hostGraph h) X = 4 * ex (hostGraph h) (Pst (hostGraph h)) + 2 * ex (hostGraph h) (Ust (hostGraph h)) := by
      simp only [hX]; rw [ex_add, ex_const_mul, ex_const_mul]
    have := sq_nonneg (4 * (Pst (hostGraph h) σ - ex (hostGraph h) (Pst (hostGraph h))) - 2 * (Ust (hostGraph h) σ - ex (hostGraph h) (Ust (hostGraph h))))
    rw [m]; simp only [hX]; nlinarith
  refine (ex_mono fun σ _ => split σ).trans ?_
  rw [ex_add, ex_const_mul, ex_const_mul]
  have z : 0 ≤ (N : ℝ) ^ 3 * R ^ 2 := by positivity
  linarith

set_option maxHeartbeats 800000 in
theorem dbound8 (b : Big N) {k : ℕ} (hk : k < N / 1000) : |d8 N k| ≤ (N : ℝ) ^ 4 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨kN, jN, j0⟩ := facts8 b hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have k3 : (k : ℝ) ≤ N := by linarith
  have j1 : 1 ≤ j8 N k := by linarith
  have q1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact k3
  have q0 : 0 ≤ (k : ℝ) / N := by positivity
  have p3 : (k : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 / 1000000000 := by
    have := pow_le_pow_left₀ k0 (show (k : ℝ) ≤ N / 1000 by linarith) 3
    rw [div_pow] at this; norm_num at this ⊢; linarith
  have p2 : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 1000000 := by
    have := pow_le_pow_left₀ k0 (show (k : ℝ) ≤ N / 1000 by linarith) 2
    rw [div_pow] at this; norm_num at this ⊢; linarith
  have B1 : |4 / j8 N k * (N * (k : ℝ) ^ 3 - (k : ℝ) ^ 3 - 2 * N * (k : ℝ) ^ 2 + N * k)| ≤ (N : ℝ) ^ 4 / 10 := by
    have c : 4 / j8 N k ≤ 4 := by rw [div_le_iff₀ j0]; linarith
    have c0 : 0 ≤ 4 / j8 N k := div_nonneg (by norm_num) j0.le
    have m1 := mul_le_mul_of_nonneg_left p3 hN0.le
    have m2 := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ 2 * N by linarith)
    have m3 := mul_le_mul_of_nonneg_left k3 hN0.le
    have n4 : (N : ℝ) ^ 3 * 1000 ≤ (N : ℝ) ^ 4 := by
      rw [pow_succ (N : ℝ) 3]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have n3 : (N : ℝ) ^ 2 * 1000 ≤ (N : ℝ) ^ 3 := by
      rw [pow_succ (N : ℝ) 2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have z1 : 0 ≤ (N : ℝ) * (k : ℝ) ^ 3 := by positivity
    have z2 : 0 ≤ 2 * (N : ℝ) * (k : ℝ) ^ 2 := by positivity
    have z3 : 0 ≤ (N : ℝ) * k := by positivity
    have z4 : 0 ≤ (k : ℝ) ^ 3 := by positivity
    have e1 : (N : ℝ) * ((N : ℝ) ^ 3 / 1000000000) = (N : ℝ) ^ 4 / 1000000000 := by ring
    have e2 : 2 * (N : ℝ) * ((N : ℝ) ^ 2 / 1000000) = 2 * (N : ℝ) ^ 3 / 1000000 := by ring
    have e3 : (N : ℝ) * N = (N : ℝ) ^ 2 := by ring
    have inner : |N * (k : ℝ) ^ 3 - (k : ℝ) ^ 3 - 2 * N * (k : ℝ) ^ 2 + N * k| ≤ (N : ℝ) ^ 4 / 100 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_nonneg c0]
    refine (mul_le_mul c inner (abs_nonneg _) (by norm_num)).trans ?_
    have : 0 ≤ (N : ℝ) ^ 4 := by positivity
    linarith
  have B2 : |2 * ((k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3) *
      (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2| ≤ (N : ℝ) ^ 4 / 10 := by
    have c : 2 * ((k : ℝ) / N) / j8 N k ≤ 2 := by
      rw [div_le_iff₀ j0]; linarith
    have c0 : 0 ≤ 2 * ((k : ℝ) / N) / j8 N k := div_nonneg (by positivity) j0.le
    have m1 := mul_le_mul_of_nonneg_right p2 (sq_nonneg (N : ℝ))
    have m2 := mul_le_mul_of_nonneg_right p3 hN0.le
    have n4 : (N : ℝ) ^ 3 * 1000 ≤ (N : ℝ) ^ 4 := by
      rw [pow_succ (N : ℝ) 3]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : (N : ℝ) ^ 2 / 1000000 * (N : ℝ) ^ 2 = (N : ℝ) ^ 4 / 1000000 := by ring
    have e2 : (N : ℝ) ^ 3 / 1000000000 * N = (N : ℝ) ^ 4 / 1000000000 := by ring
    have z1 : 0 ≤ (k : ℝ) ^ 2 * N ^ 2 := by positivity
    have z2 : 0 ≤ (k : ℝ) ^ 3 * N := by positivity
    have z4 : 0 ≤ (k : ℝ) ^ 3 := by positivity
    have inner : |(k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3| ≤ (N : ℝ) ^ 4 / 100000 := by
      rw [abs_le]; constructor <;> linarith
    have j2 : 1 ≤ j8 N k ^ 2 := one_le_pow₀ j1
    rw [abs_div, abs_of_pos (pow_pos j0 2)]
    refine (div_le_self (abs_nonneg _) j2).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (show 0 ≤ 1 + 2 * ((k : ℝ) / N) / j8 N k by linarith)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left inner (by norm_num)) (show 1 + 2 * ((k : ℝ) / N) / j8 N k ≤ 3 by
      linarith) (by linarith) (by positivity)).trans ?_
    have : 0 ≤ (N : ℝ) ^ 4 := by positivity
    linarith
  have B3 : |4 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) / j8 N k ^ 3| ≤ (N : ℝ) ^ 4 / 10 := by
    have c : (k : ℝ) ^ 2 / N ≤ k := by
      rw [div_le_iff₀ hN0, sq]; exact mul_le_mul_of_nonneg_left k3 k0
    have c0 : 0 ≤ (k : ℝ) ^ 2 / N := by positivity
    have i1 : ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [sq_le_sq, abs_of_pos hN0, abs_le]; constructor <;> linarith
    have j3 : 1 ≤ j8 N k ^ 3 := one_le_pow₀ j1
    have z : 0 ≤ 4 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) := by positivity
    rw [abs_of_nonneg (div_nonneg z (le_trans zero_le_one j3))]
    refine (div_le_self z j3).trans ?_
    have m := mul_le_mul (mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ N / 1000 by linarith) hN0.le) i1
      (sq_nonneg _) (by positivity)
    have e : (N : ℝ) * (N / 1000) * (N : ℝ) ^ 2 = (N : ℝ) ^ 4 / 1000 := by ring
    have : 0 ≤ (N : ℝ) ^ 4 := by positivity
    linarith
  have z : 0 ≤ (N : ℝ) ^ 4 := by positivity
  unfold d8
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add B1 B2)) B3).trans ?_)
  linarith

theorem zbound8 (b : Big N) (h : List (Perm (Fin N))) (hl : h.length ≤ N / 1000) (sh : Sched h) :
    |Kst (hostGraph h) h.length| ≤ (N : ℝ) ^ 4 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  have host := isHost_of_sched sh
  have hl' : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
  have k0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  refine (abs_Kst_le host).trans ?_
  have p3 := pow_le_pow_left₀ k0 (show (h.length : ℝ) ≤ N / 1000 by linarith) 3
  have p2 := pow_le_pow_left₀ k0 (show (h.length : ℝ) ≤ N / 1000 by linarith) 2
  have m1 := mul_le_mul_of_nonneg_left p3 hN0.le
  have m2 := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ 2 * N by linarith)
  have n4 : (N : ℝ) ^ 3 * 1000 ≤ (N : ℝ) ^ 4 := by
    rw [pow_succ (N : ℝ) 3]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e1 : (N : ℝ) * (N / 1000) ^ 3 = (N : ℝ) ^ 4 / 1000000000 := by ring
  have e2 : 2 * (N : ℝ) * (N / 1000) ^ 2 = 2 * (N : ℝ) ^ 3 / 1000000 := by ring
  have : 0 ≤ (N : ℝ) ^ 4 := by positivity
  linarith

theorem lemma8 (b : Big N) : ∃ k : ℕ → ℝ, ∀ t ≤ N / 1000,
    (qKern N).E t (fun h => |Kst (hostGraph h) h.length - k t|) [] ≤ 6 * (N : ℝ) ^ 2 * Rn N := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, NR⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have main := recursion b (fun h => Kst (hostGraph h) h.length) (lam8 N) (d8 N) (fun _ => N * R)
    (fun _ => 3000 * (N : ℝ) ^ 3 * R ^ 2) (N * R) (3000 * (N : ℝ) ^ 3 * R ^ 2) (fun k hk => lam8_bounds b hk) (fun k hk => dbound8 b hk) (fun h hl sh => zbound8 b h hl sh)
    (fun _ => by positivity) (fun _ => by positivity) (fun k _ => le_of_eq ((qKern N).E_const k _ _))
    (fun h hl g => drift8 b h hl g) (fun k _ => le_of_eq ((qKern N).E_const k _ _))
    (fun h hl g => var8 b h hl g)
  refine ⟨fun t => zrec (Kst (hostGraph ([] : List (Perm (Fin N)))) 0) (lam8 N) (d8 N) t, fun t ht => ?_⟩
  refine (main t ht).trans ?_
  have tN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast (show 1000 * t ≤ N by omega)
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have a : (t : ℝ) * (N * R) ≤ (N : ℝ) ^ 2 * R / 1000 := by
    have := mul_le_mul_of_nonneg_right tN (show (0 : ℝ) ≤ N * R by positivity)
    rw [show (N : ℝ) * (N * R) = (N : ℝ) ^ 2 * R by ring] at this
    linarith
  have c : Real.sqrt (t * (3000 * (N : ℝ) ^ 3 * R ^ 2)) ≤ 2 * ((N : ℝ) ^ 2 * R) := by
    rw [Real.sqrt_le_left (by positivity)]
    have := mul_le_mul_of_nonneg_right tN (show (0 : ℝ) ≤ 3 * (N : ℝ) ^ 3 * R ^ 2 by positivity)
    have z : 0 ≤ (N : ℝ) ^ 4 * R ^ 2 := by positivity
    have e : (2 * ((N : ℝ) ^ 2 * R)) ^ 2 = 4 * ((N : ℝ) ^ 4 * R ^ 2) := by ring
    have e2 : (N : ℝ) * (3 * (N : ℝ) ^ 3 * R ^ 2) = 3 * ((N : ℝ) ^ 4 * R ^ 2) := by ring
    rw [e]; nlinarith
  have one : 1 ≤ (N : ℝ) ^ 2 * R / 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) ^ 2 * R := by
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) R1)
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ N by linarith) 2
      linarith
    linarith
  have z : 0 ≤ (N : ℝ) ^ 2 * R := by positivity
  have e : 6 * (N : ℝ) ^ 2 * R = 6 * ((N : ℝ) ^ 2 * R) := by ring
  rw [e]; linarith

end Schedules
