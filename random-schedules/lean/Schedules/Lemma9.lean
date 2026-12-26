module

public import Schedules.Lemma8
public import Schedules.Lemma9C

/-!
# Lemma 9: concentration of `V^A`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N : ℕ}

/-- Number of colours of `A` among the first `k`. -/
def aA (A : Finset ℕ) (k : ℕ) : ℝ := ((range k).filter (· ∈ A)).card

theorem At_card (A : Finset ℕ) (h : List (Perm (Fin N))) : ((At A h).card : ℝ) = aA A h.length := rfl

theorem aA_bounds (A : Finset ℕ) (k : ℕ) : 0 ≤ aA A k ∧ aA A k ≤ k := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  unfold aA
  exact_mod_cast (card_filter_le _ _).trans (card_range _).le

theorem wA_symm (A : Finset ℕ) (h : List (Perm (Fin N))) (x y : Fin N) : wA A h x y = wA A h y x := by
  unfold wA
  exact sum_congr rfl fun _ _ => fm_symm _ _

/-- The function `D` of the estimate (5). -/
noncomputable def Dst (A : Finset ℕ) (h : List (Perm (Fin N))) : ℝ :=
  ∑ x, ∑ y, gi (hostGraph h) x y * (wA A h x y - (At A h).card * ((h.length : ℝ) / N)) ^ 2

theorem Dst_nonneg (A : Finset ℕ) (h : List (Perm (Fin N))) : 0 ≤ Dst A h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (gi_nonneg _ _) (sq_nonneg _)

theorem abs_Vst_le {h : List (Perm (Fin N))} (A : Finset ℕ) (hh : Sched h) :
    |Vst A h| ≤ (h.length : ℝ) * (N * h.length + N) := by
  unfold Vst
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((N : ℝ) * h.length + N) fun i _ => ?_).trans ?_
  · have u := Ust_le (isHost_of_sched hh) (rnd h i)
    have : (0 : ℝ) ≤ (N : ℝ) * h.length := by positivity
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith [u.1, u.2]
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast At_card_le A h

set_option maxHeartbeats 1600000 in
/-- Conditional variance of the increment of `V^A`. -/
theorem var9 (b : Big N) (A : Finset ℕ) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (g : Good N h) :
    (qKern N).mean (fun a => (Vst A (h ++ [a]) - (qKern N).mean (fun c => Vst A (h ++ [c])) h) ^ 2) h ≤
      3 * (320000000 / N * Dst A h + 3000000000 * (N : ℝ) ^ 2 + 100000000000000 * (N : ℝ) ^ 2 * Rn N) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  have s := sizes_of b hl.le
  have host := isHost_of_sched g.1
  have reg := g.2
  have ne := nextSet_nonempty g.1 s b.even
  have ne' : (pm (hostGraph h) univ).Nonempty := ne
  have kN : 1000 * (h.length : ℝ) ≤ N := by exact_mod_cast (show 1000 * h.length ≤ N by omega)
  set Lin : Perm (Fin N) → ℝ := fun σ => ∑ x, wA A h x (σ x) with hLin
  set SY : Perm (Fin N) → ℝ := fun σ => ∑ i ∈ At A h, (Yst (rnd h i) σ : ℝ) with hSY
  set U : Perm (Fin N) → ℝ := fun σ => if h.length ∈ A then Ust (hostGraph h) σ else 0 with hU
  have step : ∀ a ∈ nextSet h, Vst A (h ++ [a]) = Vst A h + (2 * Lin a + SY a) + U a :=
    fun a ha => Vst_snoc g.1 ha
  have mean : (qKern N).mean (fun c => Vst A (h ++ [c])) h =
      Vst A h + (2 * ex (hostGraph h) Lin + ex (hostGraph h) SY) + ex (hostGraph h) U := by
    rw [mean_congr_next ne (g := fun a => Vst A h + (2 * Lin a + SY a) + U a) step, mean_ex ne,
      ex_add, ex_add, ex_const ne', ex_add, ex_const_mul]
  rw [mean_congr_next ne (g := fun a => (2 * (Lin a - ex (hostGraph h) Lin) + (SY a - ex (hostGraph h) SY) +
      (U a - ex (hostGraph h) U)) ^ 2) (fun a ha => by rw [step a ha, mean]; ring), mean_ex ne]
  have three : ∀ x y z : ℝ, (2 * x + y + z) ^ 2 ≤ 12 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
    intro x y z
    nlinarith [sq_nonneg (2 * x - y), sq_nonneg (y - z), sq_nonneg (2 * x - z)]
  refine (ex_mono fun σ _ => three _ _ _).trans ?_
  rw [ex_add, ex_add, ex_const_mul, ex_const_mul, ex_const_mul]
  -- the linear part
  have VL : ex (hostGraph h) (fun σ => (Lin σ - ex (hostGraph h) Lin) ^ 2) ≤ 80000000 / N * Dst A h := by
    set w : Fin N × Fin N → ℝ := fun e => wA A h e.1 e.2 + wA A h e.2 e.1 with hw
    set c : ℝ := 2 * ((At A h).card * ((h.length : ℝ) / N)) with hc
    have l := lemma4 host s b.even w c
    have m : ex (hostGraph h) Lin = ex (hostGraph h) (fun σ => ∑ e ∈ edges (hostGraph h), w e * if σ e.1 = e.2 then 1 else 0) :=
      ex_congr fun σ hσ => sum_eq_edges hσ (wA A h)
    rw [ex_congr (g := fun σ => ((∑ e ∈ edges (hostGraph h), w e * if σ e.1 = e.2 then 1 else 0) -
      ex (hostGraph h) (fun σ => ∑ e ∈ edges (hostGraph h), w e * if σ e.1 = e.2 then 1 else 0)) ^ 2)
      (fun σ hσ => by rw [m, show Lin σ = _ from sum_eq_edges hσ (wA A h)])]
    refine l.trans ?_
    have bd : ∑ e ∈ edges (hostGraph h), (w e - c) ^ 2 ≤ 4 * Dst A h := by
      set f : Fin N × Fin N → ℝ := fun e => gi (hostGraph h) e.1 e.2 *
        (wA A h e.1 e.2 - (At A h).card * ((h.length : ℝ) / N)) ^ 2 with hf
      have a : ∑ e ∈ edges (hostGraph h), (w e - c) ^ 2 = ∑ e ∈ edges (hostGraph h), 4 * f e := by
        refine sum_congr rfl fun e he => ?_
        have ad := (mem_filter.1 he).2.2
        simp only [hw, hc, hf]
        rw [wA_symm A h e.2 e.1, show gi (hostGraph h) e.1 e.2 = 1 from if_pos ad]; ring
      have b' : Dst A h = ∑ e, f e := by
        rw [Fintype.sum_prod_type]; rfl
      rw [a, ← mul_sum, b']
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
        mul_nonneg (gi_nonneg _ _) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left bd (by positivity)).trans (le_of_eq ?_)
    ring
  -- the sum of the Y
  have VY : ex (hostGraph h) (fun σ => (SY σ - ex (hostGraph h) SY) ^ 2) ≤ 3000000000 * (N : ℝ) ^ 2 := by
    set a := (At A h).card with ha
    have al : (a : ℝ) ≤ N / 1000 := by
      have : (a : ℝ) ≤ h.length := by exact_mod_cast At_card_le A h
      linarith
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have m : ex (hostGraph h) SY = ∑ i ∈ At A h, ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ)) := ex_sum _ _
    have cs : ∀ σ : Perm (Fin N), (SY σ - ex (hostGraph h) SY) ^ 2 ≤ a * ∑ i ∈ At A h,
        ((Yst (rnd h i) σ : ℝ) - ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ))) ^ 2 := by
      intro σ
      rw [m, hSY]
      simp only []
      rw [← sum_sub_distrib]
      exact sq_sum_le_card_mul_sum_sq
    refine (ex_mono fun σ _ => cs σ).trans ?_
    rw [ex_const_mul, ex_sum]
    have each : ∀ i ∈ At A h, ex (hostGraph h) (fun σ =>
        ((Yst (rnd h i) σ : ℝ) - ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ))) ^ 2) ≤ 3000000000000000 := by
      intro i hi
      have il : i < h.length := mem_range.1 (mem_filter.1 hi).1
      exact var_Y (used_of_sched g.1 il) host s b.even reg R1 RN
    refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ each) a0).trans ?_
    rw [nsmul_eq_mul, ← ha]
    have := mul_le_mul al al a0 (by positivity)
    nlinarith
  -- the new colour
  have VU : ex (hostGraph h) (fun σ => (U σ - ex (hostGraph h) U) ^ 2) ≤ 100000000000000 * (N : ℝ) ^ 2 * Rn N := by
    by_cases q : h.length ∈ A
    · have e : U = Ust (hostGraph h) := by
        funext σ; simp only [hU, if_pos q]
      rw [e]
      exact lemma10 host s b.even reg R1 RN
    · have U0 : ∀ σ, U σ = 0 := fun σ => by simp only [hU, if_neg q]
      have E0 : ex (hostGraph h) U = 0 := by
        rw [ex_congr (g := fun _ => 0) (fun σ _ => U0 σ), ex_const ne']
      rw [ex_congr (g := fun _ => 0) (fun σ _ => by rw [U0, E0]; norm_num), ex_const ne']
      have : 0 ≤ Rn N := by linarith
      positivity
  have e : 12 * (80000000 / (N : ℝ) * Dst A h) ≤ 3 * (320000000 / N * Dst A h) := le_of_eq (by ring)
  linarith

/-- `E V_{t+1} - ((1 - λ_t) V_t + d_t)`. -/
noncomputable def lam9 (N k : ℕ) : ℝ := 2 / j8 N k - 1 / j8 N k ^ 2

noncomputable def d9 (A : Finset ℕ) (kk : ℕ → ℝ) (N k : ℕ) : ℝ :=
  2 * (aA A k * N * ((k : ℝ) - 1)) / j8 N k + aA A k * ((N : ℝ) * (N - 2 * k)) / j8 N k ^ 2 +
    if k ∈ A then ((k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3 + kk k) *
        (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 -
      2 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) / j8 N k ^ 3
    else 0

set_option maxHeartbeats 1600000 in
/-- The new colour. -/
theorem drift9U (b : Big N) (h : List (Perm (Fin N))) (hl : h.length < N / 1000) (g : Good N h) (kk : ℝ) :
    |ex (hostGraph h) (Ust (hostGraph h)) -
      (((h.length : ℝ) ^ 2 * N ^ 2 - 2 * (h.length : ℝ) ^ 3 * N + 2 * (h.length : ℝ) ^ 3 + kk) *
          (1 + 2 * ((h.length : ℝ) / N) / j8 N h.length) / j8 N h.length ^ 2 -
        2 * (N * h.length * ((h.length : ℝ) - 1 - (h.length : ℝ) ^ 2 / N) ^ 2) / j8 N h.length ^ 3)| ≤
      10 * Rn N + 3 * |Kst (hostGraph h) h.length - kk| / (N : ℝ) ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  set k := h.length with hk
  obtain ⟨kN, jN, j0⟩ := facts8 b hl
  have s := sizes_of b hl.le
  have host := isHost_of_sched g.1
  rw [← hk] at host
  have reg := g.2
  rw [← hk, ← hR] at reg
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have U := abs_ex_Ust_sub host s b.even reg R1 RN
  rw [sum_chi host, show (N : ℝ) - 1 - (k : ℝ) = j8 N k from rfl] at U
  set W := ∑ x, ∑ y, fm (hostGraph h) x y * ((k : ℝ) - 1 - (fm (hostGraph h) * fm (hostGraph h)) x y) ^ 2 with hW
  set W0 := (N : ℝ) * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2 with hW0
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
        ((k : ℝ) ^ 2 / N - (fm (hostGraph h) * fm (hostGraph h)) x y) *
          (2 * k - 2 - (fm (hostGraph h) * fm (hostGraph h)) x y - (k : ℝ) ^ 2 / N) := by ring
    rw [e, abs_mul]
    refine mul_le_mul (by rwa [abs_sub_comm]) ?_ (abs_nonneg _) R0
    rw [abs_le]; constructor <;> linarith
  have T3 := abs_tr3_sub host reg (show 0 < N by have := b.large; omega)
  set j := j8 N k with hj
  set q := 1 + 2 * ((k : ℝ) / N) / j with hq
  have kN' : (k : ℝ) ≤ N / 1000 := by linarith
  have q0 : 0 ≤ (k : ℝ) / N := div_nonneg k0 hN0.le
  have q1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
  have qa : 0 ≤ q := by
    have : 0 ≤ 2 * ((k : ℝ) / N) / j := div_nonneg (by linarith) j0.le
    rw [hq]; linarith
  have qb : q ≤ 101 / 100 := by
    have : 2 * ((k : ℝ) / N) / j ≤ 1 / 100 := by rw [div_le_iff₀ j0]; linarith
    rw [hq]; linarith
  set X := (k : ℝ) ^ 2 * N ^ 2 - 2 * k ^ 2 * (k + 1) * N + N * k + 2 * tr3 (hostGraph h) + tr4 (hostGraph h) with hX
  set X0 := (k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3 + kk with hX0
  have Xe : X - X0 = 2 * (tr3 (hostGraph h) - (k : ℝ) ^ 3) + (Kst (hostGraph h) k - kk) := by
    rw [hX, hX0]; unfold Kst; ring
  have j2 : 99 / 100 * (N : ℝ) ^ 2 ≤ j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
    nlinarith [sq_nonneg (N : ℝ)]
  have j3 : 99 / 100 * (N : ℝ) ^ 3 ≤ j ^ 3 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith
  have P1 : |(X - X0) * q / j ^ 2| ≤ R + 3 * |Kst (hostGraph h) k - kk| / (N : ℝ) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg qa, abs_of_pos (pow_pos j0 2), div_le_iff₀ (pow_pos j0 2)]
    set D := |Kst (hostGraph h) k - kk| with hD
    have D0 : 0 ≤ D := abs_nonneg _
    have a : |X - X0| ≤ 2 * ((N : ℝ) * k * R) + D := by
      rw [Xe]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left T3 (by norm_num)
    have b1 : (N : ℝ) * k * R ≤ N * (N / 1000) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kN' hN0.le) R0
    have m := mul_le_mul (a.trans (show _ ≤ 2 * ((N : ℝ) * (N / 1000) * R) + D by linarith)) qb qa
      (by positivity)
    refine m.trans ?_
    have t := mul_le_mul_of_nonneg_left j2 (show 0 ≤ R + 3 * D / (N : ℝ) ^ 2 by positivity)
    refine le_trans ?_ t
    have e : (R + 3 * D / (N : ℝ) ^ 2) * (99 / 100 * (N : ℝ) ^ 2) = 99 / 100 * (R * (N : ℝ) ^ 2) + 297 / 100 * D := by
      field_simp; ring
    rw [e]
    have z : 0 ≤ R * (N : ℝ) ^ 2 := by positivity
    linarith
  have P2 : |2 * (W - W0) / j ^ 3| ≤ R := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (pow_pos j0 3),
      div_le_iff₀ (pow_pos j0 3)]
    have a : (N : ℝ) * k * (R * (2 * k + 2)) ≤ N * (N / 1000) * (R * (N / 100)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left kN' hN0.le)
        (mul_le_mul_of_nonneg_left (by linarith) R0) (by positivity) (by positivity)
    have t := mul_le_mul_of_nonneg_left j3 R0
    have z : 0 ≤ R * (N : ℝ) ^ 3 := by positivity
    have := Wd.trans a
    nlinarith
  have key : ex (hostGraph h) (Ust (hostGraph h)) - (X0 * q / j ^ 2 - 2 * W0 / j ^ 3) =
      (ex (hostGraph h) (Ust (hostGraph h)) - (X * q / j ^ 2 - 2 * W / j ^ 3)) +
        ((X - X0) * q / j ^ 2 - 2 * (W - W0) / j ^ 3) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have := (abs_sub ((X - X0) * q / j ^ 2) (2 * (W - W0) / j ^ 3)).trans (add_le_add P1 P2)
  linarith

set_option maxHeartbeats 1600000 in
theorem drift9 (b : Big N) (A : Finset ℕ) (kk : ℕ → ℝ) (h : List (Perm (Fin N))) (hl : h.length < N / 1000)
    (g : Good N h) :
    |(qKern N).mean (fun a => Vst A (h ++ [a])) h - ((1 - lam9 N h.length) * Vst A h + d9 A kk N h.length)| ≤
      20000 * Rn N + 3 * |Kst (hostGraph h) h.length - kk h.length| / (N : ℝ) ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  obtain ⟨kN, jN, j0⟩ := facts8 b hl
  have s := sizes_of b hl.le
  have host := isHost_of_sched g.1
  have reg := g.2
  rw [← hR] at reg
  have ne := nextSet_nonempty g.1 s b.even
  have ne' : (pm (hostGraph h) univ).Nonempty := ne
  have k0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
  set Lin : Perm (Fin N) → ℝ := fun σ => ∑ x, wA A h x (σ x) with hLin
  set SY : Perm (Fin N) → ℝ := fun σ => ∑ i ∈ At A h, (Yst (rnd h i) σ : ℝ) with hSY
  set U : Perm (Fin N) → ℝ := fun σ => if h.length ∈ A then Ust (hostGraph h) σ else 0 with hU
  have step : ∀ a ∈ nextSet h, Vst A (h ++ [a]) = Vst A h + (2 * Lin a + SY a) + U a :=
    fun a ha => Vst_snoc g.1 ha
  have mean : (qKern N).mean (fun c => Vst A (h ++ [c])) h =
      Vst A h + (2 * ex (hostGraph h) Lin + ex (hostGraph h) SY) + ex (hostGraph h) U := by
    rw [mean_congr_next ne (g := fun a => Vst A h + (2 * Lin a + SY a) + U a) step, mean_ex ne,
      ex_add, ex_add, ex_const ne', ex_add, ex_const_mul]
  set j := j8 N h.length with hj
  set a := aA A h.length with ha
  have a0 : 0 ≤ a := (aA_bounds A h.length).1
  have ak : a ≤ h.length := (aA_bounds A h.length).2
  have al : a ≤ N / 1000 := by linarith
  set V := Vst A h with hV
  have P := abs_ex_linear_sub host s b.even reg R0 RN (wA A h) (wA_nonneg A h)
  rw [sum_g_wA g.1, sum_wA g.1, At_card, show (N : ℝ) - 1 - (h.length : ℝ) = j from rfl, ← ha, ← hV] at P
  change |ex (hostGraph h) Lin - _| ≤ _ at P
  have A1 : |ex (hostGraph h) Lin - (a * N * ((h.length : ℝ) - 1) - V) / j| ≤ 7 * R := by
    refine P.trans ?_
    rw [div_le_iff₀ j0]
    have m : a * ((N : ℝ) * h.length) ≤ N / 1000 * (N * (N / 1000)) :=
      mul_le_mul al (mul_le_mul_of_nonneg_left (by linarith) hN0.le) (by positivity) (by positivity)
    have E : 3000000 * ((R + 1) / (N : ℝ) ^ 2) ≤ 6000000 * R / (N : ℝ) ^ 2 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    refine (mul_le_mul E m (by positivity) (by positivity)).trans ?_
    have e : 6000000 * R / (N : ℝ) ^ 2 * (N / 1000 * (N * (N / 1000))) = 6 * R * N := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left jN (show 0 ≤ 7 * R by linarith)
    have z : 0 ≤ R * N := by positivity
    linarith
  have A2 : |ex (hostGraph h) SY - (a * ((N : ℝ) * (N - 2 * h.length)) + V) / j ^ 2| ≤ 10000 := by
    have m : ex (hostGraph h) SY = ∑ i ∈ At A h, ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ)) := ex_sum _ _
    have t : (a * ((N : ℝ) * (N - 2 * h.length)) + V) / j ^ 2 =
        ∑ i ∈ At A h, ((N : ℝ) * (N - 2 * h.length) + (Ust (hostGraph h) (rnd h i) - N)) / j ^ 2 := by
      rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, At_card, ← ha]
      rfl
    rw [m, t, ← sum_sub_distrib]
    have each : ∀ i ∈ At A h, |ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ)) -
        ((N : ℝ) * (N - 2 * h.length) + (Ust (hostGraph h) (rnd h i) - N)) / j ^ 2| ≤ 10000000 / (N : ℝ) := by
      intro i hi
      have il : i < h.length := mem_range.1 (mem_filter.1 hi).1
      exact mean_Y (used_of_sched g.1 il) host s b.even reg R1 RN
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul, At_card, ← ha]
    refine (mul_le_mul_of_nonneg_right al (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num
  have A3 : |ex (hostGraph h) U - (if h.length ∈ A then
      ((h.length : ℝ) ^ 2 * N ^ 2 - 2 * (h.length : ℝ) ^ 3 * N + 2 * (h.length : ℝ) ^ 3 + kk h.length) *
        (1 + 2 * ((h.length : ℝ) / N) / j) / j ^ 2 -
        2 * (N * h.length * ((h.length : ℝ) - 1 - (h.length : ℝ) ^ 2 / N) ^ 2) / j ^ 3 else 0)| ≤
      10 * R + 3 * |Kst (hostGraph h) h.length - kk h.length| / (N : ℝ) ^ 2 := by
    by_cases q : h.length ∈ A
    · have e : U = Ust (hostGraph h) := by
        funext σ; simp only [hU, if_pos q]
      rw [e, if_pos q]
      exact drift9U b h hl g (kk h.length)
    · have e : U = fun _ => 0 := by
        funext σ; simp only [hU, if_neg q]
      rw [e, ex_const ne', if_neg q, sub_self, abs_zero]
      exact add_nonneg (by linarith) (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _))
  set U0 : ℝ := (if h.length ∈ A then
      ((h.length : ℝ) ^ 2 * N ^ 2 - 2 * (h.length : ℝ) ^ 3 * N + 2 * (h.length : ℝ) ^ 3 + kk h.length) *
        (1 + 2 * ((h.length : ℝ) / N) / j) / j ^ 2 -
        2 * (N * h.length * ((h.length : ℝ) - 1 - (h.length : ℝ) ^ 2 / N) ^ 2) / j ^ 3 else 0) with hU0
  have key : (V + (2 * ex (hostGraph h) Lin + ex (hostGraph h) SY) + ex (hostGraph h) U) -
      ((1 - lam9 N h.length) * V + d9 A kk N h.length) =
      2 * (ex (hostGraph h) Lin - (a * N * ((h.length : ℝ) - 1) - V) / j) +
      (ex (hostGraph h) SY - (a * ((N : ℝ) * (N - 2 * h.length)) + V) / j ^ 2) + (ex (hostGraph h) U - U0) := by
    unfold lam9 d9
    rw [← hj, ← ha, ← hU0]
    ring
  rw [mean, key]
  have B1 : |2 * (ex (hostGraph h) Lin - (a * N * ((h.length : ℝ) - 1) - V) / j)| ≤ 14 * R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add B1 A2)) A3).trans ?_)
  linarith

/-- **Lemma 9.** -/
theorem lemma9 (b : Big N) (A : Finset ℕ) : ∃ v : ℕ → ℝ, ∀ k ≤ N / 1000,
    (qKern N).E k (fun h => |Vst A h - v k|) [] ≤ 2000000 * Real.sqrt ((N : ℝ) ^ 3 * Rn N) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s : Sizes N (N / 1000) := sizes_of b le_rfl
  have TN : 1000 * ((N / 1000 : ℕ) : ℝ) ≤ N := by exact_mod_cast s.small
  obtain ⟨k0', hk0'⟩ := lemma8 b
  set M : ℝ := (N : ℝ) ^ 4 with hM
  have M0 : 0 ≤ M := by positivity
  set kk : ℕ → ℝ := fun k => max (min (k0' k) M) (-M) with hkk
  have kkb : ∀ k, |kk k| ≤ M := fun k => by
    rw [abs_le]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have clamp : ∀ x y : ℝ, |x| ≤ M → |x - max (min y M) (-M)| ≤ |x - y| := by
    intro x y hx
    have h1 := abs_le.1 hx
    rcases le_total y M with p | p <;> rcases le_total y (-M) with q | q
    · rw [min_eq_left p, max_eq_right q, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left p, max_eq_left q]
    · have : M = 0 := by linarith
      rw [min_eq_right p, max_eq_right (by linarith : M ≤ -M)]
      have x0 : x = 0 := by linarith [h1.1, h1.2]
      rw [x0]; simp [this]
    · rw [min_eq_right p, max_eq_left (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have Ksb : ∀ h : List (Perm (Fin N)), Sched h → h.length ≤ N / 1000 → |Kst (hostGraph h) h.length| ≤ M := by
    intro h hh hl
    refine (abs_Kst_le (isHost_of_sched hh)).trans ?_
    have l : (h.length : ℝ) ≤ N / 1000 := by
      have : (h.length : ℝ) ≤ ((N / 1000 : ℕ) : ℝ) := by exact_mod_cast hl
      linarith
    have l0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    have p3 := pow_le_pow_left₀ l0 (show (h.length : ℝ) ≤ N by linarith) 3
    have p2 := pow_le_pow_left₀ l0 l 2
    have m3 := mul_le_mul_of_nonneg_left p3 hN0.le
    have m2 := mul_le_mul_of_nonneg_left p2 hN0.le
    have c : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e3 : (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ 4 := by ring
    have e2 : (N : ℝ) * ((N : ℝ) / 1000) ^ 2 = (N : ℝ) ^ 3 / 1000000 := by ring
    have p2' := pow_le_pow_left₀ l0 l 3
    have m3' := mul_le_mul_of_nonneg_left p2' hN0.le
    have e3' : (N : ℝ) * ((N : ℝ) / 1000) ^ 3 = (N : ℝ) ^ 4 / 1000000000 := by ring
    rw [hM]; linarith
  have ex8 : ∀ k ≤ N / 1000, (qKern N).E k (fun h => |Kst (hostGraph h) h.length - kk k|) [] ≤ 6 * (N : ℝ) ^ 2 * R := by
    intro k hk
    refine le_trans ?_ (hk0' k hk)
    refine E_mono_sched' (sizes_of b hk) b.even fun h hl hh => ?_
    exact clamp _ _ (Ksb h hh (hl ▸ hk))
  set v : List (Perm (Fin N)) → ℝ := fun h =>
    3 * (320000000 / N * Dst A h + 3000000000 * (N : ℝ) ^ 2 + 100000000000000 * (N : ℝ) ^ 2 * R) with hv
  set eps : ℝ := 30000 * R with heps
  set var : ℝ := 400000000000000 * (N : ℝ) ^ 2 * R with hvar
  have main := recursion b (Vst A) (lam9 N) (d9 A kk N)
    (fun h => 20000 * R + 3 * |Kst (hostGraph h) h.length - kk h.length| / (N : ℝ) ^ 2) v eps var
    (fun k hk => by
      obtain ⟨kN, jN, j0⟩ := facts8 b hk
      have a : 2 / j8 N k ≤ 5 / N := by rw [div_le_div_iff₀ j0 hN0]; linarith
      have c : 1 / j8 N k ^ 2 ≤ 2 / j8 N k := by
        rw [div_le_div_iff₀ (pow_pos j0 2) j0]
        have : (1 : ℝ) ≤ j8 N k := by linarith
        nlinarith
      have c0 : 0 ≤ 1 / j8 N k ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      unfold lam9; constructor <;> linarith)
    (fun k hk => by
      obtain ⟨kN, jN, j0⟩ := facts8 b hk
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have kN' : (k : ℝ) ≤ N / 1000 := by linarith
      have a0 := (aA_bounds A k).1
      have al : aA A k ≤ N / 1000 := (aA_bounds A k).2.trans kN'
      have N1 : (1 : ℝ) ≤ N := by linarith
      have p2 : (N : ℝ) ^ 2 ≤ M := pow_le_pow_right₀ N1 (by norm_num)
      have p3 : (N : ℝ) ^ 3 ≤ M := pow_le_pow_right₀ N1 (by norm_num)
      have j1 : (1 : ℝ) ≤ j8 N k := by linarith
      have big : N / 2 ≤ j8 N k := by linarith
      have T1 : |2 * (aA A k * N * ((k : ℝ) - 1)) / j8 N k| ≤ M / 100 := by
        rw [abs_div, abs_of_pos j0, div_le_iff₀ j0, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg a0, abs_of_nonneg hN0.le]
        have c : |(k : ℝ) - 1| ≤ N := by rw [abs_le]; constructor <;> linarith
        have m := mul_le_mul (mul_le_mul_of_nonneg_right al hN0.le) c (abs_nonneg _) (by positivity)
        have z := mul_le_mul_of_nonneg_left big (show 0 ≤ M / 100 by positivity)
        have p : (N : ℝ) ^ 3 * 1 ≤ M * 1 := by linarith
        have e : (N : ℝ) / 1000 * N * N = (N : ℝ) ^ 3 / 1000 := by ring
        have e' : M / 100 * ((N : ℝ) / 2) = M * N / 200 := by ring
        have q : M * 1 ≤ M * N := mul_le_mul_of_nonneg_left N1 M0
        linarith
      have T2 : |aA A k * ((N : ℝ) * (N - 2 * k)) / j8 N k ^ 2| ≤ M / 100 := by
        have j2 : (1 : ℝ) ≤ j8 N k ^ 2 := one_le_pow₀ j1
        rw [abs_div, abs_of_pos (pow_pos j0 2), div_le_iff₀ (pow_pos j0 2), abs_mul, abs_of_nonneg a0]
        have c : |(N : ℝ) * (N - 2 * k)| ≤ N * N := by
          rw [abs_mul, abs_of_nonneg hN0.le]
          refine mul_le_mul_of_nonneg_left ?_ hN0.le
          rw [abs_le]; constructor <;> linarith
        have m := mul_le_mul al c (abs_nonneg _) (by positivity)
        have e : (N : ℝ) / 1000 * (N * N) = (N : ℝ) ^ 3 / 1000 := by ring
        have z := le_mul_of_one_le_right (show 0 ≤ M / 100 by positivity) j2
        linarith
      have T3 : |(if k ∈ A then ((k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3 + kk k) *
          (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2 -
          2 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) / j8 N k ^ 3 else 0)| ≤ M / 2 := by
        split_ifs
        swap
        · rw [abs_zero]; positivity
        have q0 : 0 ≤ (k : ℝ) / N := div_nonneg k0 hN0.le
        have q1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; linarith
        have qa : 0 ≤ 1 + 2 * ((k : ℝ) / N) / j8 N k := by
          have : 0 ≤ 2 * ((k : ℝ) / N) / j8 N k := div_nonneg (by linarith) j0.le
          linarith
        have qb : 1 + 2 * ((k : ℝ) / N) / j8 N k ≤ 2 := by
          have : 2 * ((k : ℝ) / N) / j8 N k ≤ 1 := by rw [div_le_one j0]; linarith
          linarith
        have p2k := pow_le_pow_left₀ k0 kN' 2
        have p3k := pow_le_pow_left₀ k0 kN' 3
        have X : |(k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3 + kk k| ≤ 2 * M := by
          have a1 : (k : ℝ) ^ 2 * N ^ 2 ≤ M / 1000000 := by
            have := mul_le_mul_of_nonneg_right p2k (sq_nonneg (N : ℝ))
            refine this.trans (le_of_eq ?_); rw [hM]; ring
          have a2 : (k : ℝ) ^ 3 * N ≤ M / 1000000000 := by
            have := mul_le_mul_of_nonneg_right p3k hN0.le
            refine this.trans (le_of_eq ?_); rw [hM]; ring
          have a3 : (k : ℝ) ^ 3 ≤ M / 1000000000 := by
            refine p3k.trans ?_
            rw [div_pow]; norm_num
            linarith
          have a4 := abs_le.1 (kkb k)
          have z1 : 0 ≤ (k : ℝ) ^ 2 * N ^ 2 := by positivity
          have z2 : 0 ≤ (k : ℝ) ^ 3 * N := by positivity
          have z3 : 0 ≤ (k : ℝ) ^ 3 := by positivity
          rw [abs_le]; constructor <;> linarith [a4.1, a4.2]
        have j2 : 100 ≤ j8 N k ^ 2 := by
          have : (10 : ℝ) ≤ j8 N k := by linarith
          have := pow_le_pow_left₀ (by norm_num) this 2
          linarith
        have U1 : |((k : ℝ) ^ 2 * N ^ 2 - 2 * (k : ℝ) ^ 3 * N + 2 * (k : ℝ) ^ 3 + kk k) *
            (1 + 2 * ((k : ℝ) / N) / j8 N k) / j8 N k ^ 2| ≤ M / 25 := by
          rw [abs_div, abs_mul, abs_of_nonneg qa, abs_of_pos (pow_pos j0 2), div_le_iff₀ (pow_pos j0 2)]
          have m := mul_le_mul X qb qa (by positivity)
          have z := mul_le_mul_of_nonneg_left j2 (show 0 ≤ M / 25 by positivity)
          linarith
        have U2 : |2 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) / j8 N k ^ 3| ≤ M / 25 := by
          have c : (k : ℝ) ^ 2 / N ≤ k := by
            rw [div_le_iff₀ hN0, sq]; exact mul_le_mul_of_nonneg_left (by linarith) k0
          have c0 : 0 ≤ (k : ℝ) ^ 2 / N := by positivity
          have d : ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2 ≤ (N : ℝ) ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> linarith
          have j3 : (N : ℝ) ≤ j8 N k ^ 3 := by
            have a : (10 : ℝ) ≤ j8 N k := by linarith
            have := pow_le_pow_left₀ (by norm_num) a 2
            have m := mul_le_mul_of_nonneg_right this j0.le
            rw [pow_succ]
            linarith
          have nn : 0 ≤ 2 * (N * k * ((k : ℝ) - 1 - (k : ℝ) ^ 2 / N) ^ 2) := by positivity
          rw [abs_of_nonneg (div_nonneg nn (pow_nonneg j0.le 3)), div_le_iff₀ (pow_pos j0 3)]
          have m := mul_le_mul (mul_le_mul_of_nonneg_left kN' hN0.le) d (sq_nonneg _) (by positivity)
          have z := mul_le_mul_of_nonneg_left j3 (show 0 ≤ M / 25 by positivity)
          have e : (N : ℝ) * (N / 1000) * N ^ 2 = M / 1000 := by rw [hM]; ring
          have p : M * 1 ≤ M * N := mul_le_mul_of_nonneg_left N1 M0
          linarith
        refine (abs_sub _ _).trans ((add_le_add U1 U2).trans ?_)
        linarith
      unfold d9
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add T1 T2)) T3).trans ?_)
      rw [← hM]; linarith)
    (fun h hl hh => by
      refine (abs_Vst_le A hh).trans ?_
      have l : (h.length : ℝ) ≤ N / 1000 := by
        have : (h.length : ℝ) ≤ ((N / 1000 : ℕ) : ℝ) := by exact_mod_cast hl
        linarith
      have l0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
      have N1 : (1 : ℝ) ≤ N := by linarith
      have p3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ N1 (by norm_num)
      have a : (N : ℝ) * h.length + N ≤ (N : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show (h.length : ℝ) + 1 ≤ N by linarith) hN0.le
        rw [sq]; linarith
      have m := mul_le_mul (show (h.length : ℝ) ≤ N by linarith) a (by positivity) hN0.le
      refine m.trans (le_trans (le_of_eq (by ring)) p3))
    (fun h => add_nonneg (by linarith) (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (sq_nonneg _)))
    (fun h => by
      have := Dst_nonneg A h
      simp only [hv]; positivity)
    (fun k hk => by
      have sk := sizes_of b hk.le
      have D := E_D_le A sk b.even
      change (qKern N).E k (Dst A) [] ≤ _ at D
      have e : v = fun h => 3 * (320000000 / (N : ℝ)) * Dst A h +
          3 * (3000000000 * (N : ℝ) ^ 2 + 100000000000000 * (N : ℝ) ^ 2 * R) := by
        funext h; simp only [hv]; ring
      rw [e, (qKern N).E_add, (qKern N).E_mul, (qKern N).E_const]
      refine (add_le_add (mul_le_mul_of_nonneg_left D (by positivity)) le_rfl).trans ?_
      have e2 : 3 * (320000000 / (N : ℝ)) * (5 * (N : ℝ) ^ 3) = 4800000000 * (N : ℝ) ^ 2 := by
        field_simp; ring
      rw [e2, hvar]
      have z : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * R := le_mul_of_one_le_right (sq_nonneg _) R1
      have z0 : (0 : ℝ) ≤ (N : ℝ) ^ 2 * R := by positivity
      linarith)
    (fun h hl g => drift9 b A kk h hl g)
    (fun k hk => by
      have e : (fun h : List (Perm (Fin N)) =>
          20000 * R + 3 * |Kst (hostGraph h) h.length - kk h.length| / (N : ℝ) ^ 2) =
          fun h => (3 / (N : ℝ) ^ 2) * |Kst (hostGraph h) h.length - kk h.length| + 20000 * R := by
        funext h; ring
      rw [e, (qKern N).E_add, (qKern N).E_mul, (qKern N).E_const]
      have c : (qKern N).E k (fun h => |Kst (hostGraph h) h.length - kk h.length|) [] ≤ 6 * (N : ℝ) ^ 2 * R := by
        refine le_trans ((qKern N).E_mono fun h hl => le_of_eq ?_) (ex8 k hk.le)
        have : h.length = k := by simpa using hl
        rw [this]
      refine (add_le_add (mul_le_mul_of_nonneg_left c (by positivity)) le_rfl).trans ?_
      have e2 : 3 / (N : ℝ) ^ 2 * (6 * (N : ℝ) ^ 2 * R) = 18 * R := by field_simp; ring
      rw [e2, heps]; linarith)
    (fun h hl g => var9 b A h hl g)
  refine ⟨fun k => zrec (Vst A ([] : List (Perm (Fin N)))) (lam9 N) (d9 A kk N) k, fun k hk => ?_⟩
  refine (main k hk).trans ?_
  set S := Real.sqrt ((N : ℝ) ^ 3 * R) with hS
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have N1 : (1 : ℝ) ≤ N := by linarith
  have kN : (k : ℝ) ≤ N / 1000 := by
    have : (k : ℝ) ≤ ((N / 1000 : ℕ) : ℝ) := by exact_mod_cast hk
    linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have NR : (N : ℝ) * R ≤ S := by
    rw [hS]
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_left RN (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * R by positivity)
    nlinarith
  have S1 : 1 ≤ S := by
    have := mul_le_mul N1 R1 (by norm_num) (by linarith : (0 : ℝ) ≤ N)
    linarith
  have A1 : (k : ℝ) * eps ≤ 30 * S := by
    have := mul_le_mul_of_nonneg_right kN (show 0 ≤ 30000 * R by positivity)
    rw [heps]; linarith
  have A2 : Real.sqrt (k * var) ≤ 640000 * S := by
    have e : 640000 * S = Real.sqrt (640000 ^ 2 * ((N : ℝ) ^ 3 * R)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_right kN (show 0 ≤ var by rw [hvar]; positivity)
    refine this.trans ?_
    have z : 0 ≤ (N : ℝ) ^ 3 * R := by positivity
    have e2 : (N : ℝ) / 1000 * var = 400000000000 * ((N : ℝ) ^ 3 * R) := by rw [hvar]; ring
    rw [e2]; nlinarith
  linarith

end Schedules
