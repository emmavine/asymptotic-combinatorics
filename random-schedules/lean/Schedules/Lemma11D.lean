module

public import Schedules.Lemma11C

/-!
# Lemma 11 (a): the conditional mean `B^A`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N t : ℕ}

theorem Yst_le (τ σ : Perm (Fin N)) : (Yst τ σ : ℝ) ≤ N := by
  have : Yst τ σ ≤ N := by
    unfold Yst
    exact (card_le_univ _).trans (by simp)
  exact_mod_cast this

set_option maxHeartbeats 1600000 in
/-- **Lemma 11 (a)**: concentration. -/
theorem E_Bst_le (b : Big N) (A : Finset ℕ) {k : ℕ} (hk : k < N / 1000) :
    (qKern N).E k (fun h => |Bst A h - bst N A k|) [] ≤ 20000000 * Real.sqrt ((N : ℝ) ^ 3 * Rn N) / (N : ℝ) ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast b.large
  have hN0 : (0 : ℝ) < N := by linarith
  have N0 : 0 < N := by have := b.large; omega
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  set R := Rn N with hR
  have R0 : 0 ≤ R := by linarith
  have s := sizes_of b hk.le
  obtain ⟨kN, jN, j0⟩ := facts8 b hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have a0 := (aA_bounds A k).1
  have al : aA A k ≤ N / 1000 := (aA_bounds A k).2.trans (by linarith)
  obtain ⟨v, hv⟩ := lemma9 b A
  have val := abs_bst_sub A s b.even
  set a := aA A k with ha
  set j := (N : ℝ) - 1 - k with hj
  change 998 / 1000 * (N : ℝ) ≤ j at jN
  change 0 < j at j0
  set q := (k : ℝ) / N with hq
  set f := 1 + 2 * q / j with hf
  have q0 : 0 ≤ q := div_nonneg k0 hN0.le
  have q1 : q ≤ 1 := by rw [hq, div_le_one hN0]; linarith
  have f0 : 0 ≤ f := by
    have : 0 ≤ 2 * q / j := div_nonneg (by linarith) j0.le
    rw [hf]; linarith
  have f2 : f ≤ 101 / 100 := by
    have : 2 * q / j ≤ 1 / 100 := by rw [div_le_iff₀ j0]; linarith
    rw [hf]; linarith
  set S := Real.sqrt ((N : ℝ) ^ 3 * R) with hS
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  set vE := (qKern N).E k (Vst A) [] with hvE
  set μ := muT N A k with hμ
  set T : List (Perm (Fin N)) → ℝ := fun h => (motif (IT N k A) (patH (N := N) (t := k) ET χT) h : ℝ) with hT
  -- the variable V
  have EV : (qKern N).E k (fun h => |Vst A h - vE|) [] ≤ 4000000 * S := by
    have h1 := hv k hk.le
    have h2 : |vE - v k| ≤ (qKern N).E k (fun h => |Vst A h - v k|) [] := by
      have e : vE - v k = (qKern N).E k (fun h => Vst A h - v k) [] := by
        rw [(qKern N).E_sub (F := ℝ), (qKern N).E_const, ← hvE]
      rw [e, abs_le]
      constructor
      · have := (qKern N).E_mono (n := k) (h := []) (f := fun h => -|Vst A h - v k|) (g := fun h => Vst A h - v k)
          (fun h _ => neg_abs_le _)
        rwa [(qKern N).E_neg (F := ℝ)] at this
      · exact (qKern N).E_mono fun h _ => le_abs_self _
    have tri : ∀ h : List (Perm (Fin N)), |Vst A h - vE| ≤ |Vst A h - v k| + |vE - v k| := by
      intro h
      rw [abs_sub_comm vE]
      exact abs_sub_le _ _ _
    refine ((qKern N).E_mono fun h _ => tri h).trans ?_
    rw [(qKern N).E_add, (qKern N).E_const]
    linarith
  set g : List (Perm (Fin N)) → ℝ := fun h =>
    8000000 * R / N / 1000 + (101 / 100 / j ^ 2) * |Vst A h - vE| + (2 / j ^ 3) * |T h - μ| with hg
  have g0 : ∀ h, 0 ≤ g h := fun h => by
    have : 0 ≤ 8000000 * R / N / 1000 := by positivity
    have c1 : 0 ≤ 101 / 100 / j ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have c2 : 0 ≤ 2 / j ^ 3 := div_nonneg (by norm_num) (pow_nonneg j0.le 3)
    have := mul_nonneg c1 (abs_nonneg (Vst A h - vE))
    have := mul_nonneg c2 (abs_nonneg (T h - μ))
    simp only [hg]; linarith
  have good : ∀ h : List (Perm (Fin N)), h.length = k → Good N h → |Bst A h - bst N A k| ≤ g h := by
    intro h hl gd
    have host := isHost_of_sched gd.1
    rw [hl] at host
    have reg := gd.2
    rw [hl, ← hR] at reg
    have card : ((At A h).card : ℝ) = a := by rw [At_card, hl]
    have Teq : T h = ∑ i ∈ At A h, Tst (hostGraph h) (rnd h i) := motif_T_eq gd.1 hl
    set M : ℝ := (a * N * ((N : ℝ) - 2 * k) + Vst A h) * f / j ^ 2 -
      2 * (a * ((N : ℝ) * ((k : ℝ) - 1) - 2 * (k : ℝ) ^ 2) + T h) / j ^ 3 with hM
    have Ms : M = ∑ i ∈ At A h, (((N : ℝ) * (N - 2 * k) + (Ust (hostGraph h) (rnd h i) - N)) * f / j ^ 2 -
        2 * ((N : ℝ) * ((k : ℝ) - 1) - 2 * (k : ℝ) ^ 2 + Tst (hostGraph h) (rnd h i)) / j ^ 3) := by
      have V : Vst A h = ∑ i ∈ At A h, (Ust (hostGraph h) (rnd h i) - N) := rfl
      rw [hM, Teq, V, ← card]
      simp only [sum_sub_distrib, ← sum_div, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    have err : |Bst A h - M| ≤ 8000000 * R / N / 1000 := by
      unfold Bst
      rw [Ms, ← sum_sub_distrib]
      have each : ∀ i ∈ At A h, |ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ)) -
          (((N : ℝ) * (N - 2 * k) + (Ust (hostGraph h) (rnd h i) - N)) * f / j ^ 2 -
            2 * ((N : ℝ) * ((k : ℝ) - 1) - 2 * (k : ℝ) ^ 2 + Tst (hostGraph h) (rnd h i)) / j ^ 3)| ≤
          8000000 * R / (N : ℝ) ^ 2 := by
        intro i hi
        have il : i < h.length := mem_range.1 (mem_filter.1 hi).1
        exact mean_Y_fine (used_of_sched gd.1 il) host s b.even reg R1 RN
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ each).trans ?_)
      rw [nsmul_eq_mul, card]
      refine (mul_le_mul_of_nonneg_right al (div_nonneg (by linarith) (sq_nonneg _))).trans (le_of_eq ?_)
      field_simp
    have dif : M - bst N A k = (Vst A h - vE) * f / j ^ 2 - 2 * (T h - μ) / j ^ 3 := by
      unfold bst
      rw [← ha, ← hvE, ← hμ, ← hj, ← hq, ← hf, hM]
      ring
    have d2 : |M - bst N A k| ≤ (101 / 100 / j ^ 2) * |Vst A h - vE| + (2 / j ^ 3) * |T h - μ| := by
      rw [dif]
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · rw [abs_div, abs_mul, abs_of_nonneg f0, abs_of_pos (pow_pos j0 2), div_mul_eq_mul_div, mul_comm (101 / 100 : ℝ)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left f2 (abs_nonneg _)) (sq_nonneg _)
      · rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (pow_pos j0 3),
          div_mul_eq_mul_div]
    refine (abs_sub_le _ M _).trans ?_
    simp only [hg]
    linarith
  set K : ℝ := (N : ℝ) ^ 4 with hK
  have bad : ∀ h : List (Perm (Fin N)), h.length = k → Sched h → |Bst A h - bst N A k| ≤ K := by
    intro h hl hh
    have B0 : 0 ≤ Bst A h := sum_nonneg fun i _ => by
      unfold ex
      exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have B1 : Bst A h ≤ (N : ℝ) ^ 2 := by
      have each : ∀ i ∈ At A h, ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ)) ≤ N := by
        intro i _
        unfold ex
        rcases (pm (hostGraph h) univ).eq_empty_or_nonempty with e | ne
        · rw [e]; simp
        rw [div_le_iff₀ (by exact_mod_cast ne.card_pos)]
        refine (sum_le_card_nsmul _ _ (N : ℝ) fun σ _ => Yst_le _ _).trans (le_of_eq ?_)
        rw [nsmul_eq_mul, mul_comm]
      refine (sum_le_card_nsmul _ _ _ each).trans ?_
      rw [nsmul_eq_mul, At_card, hl, sq]
      exact mul_le_mul_of_nonneg_right (al.trans (by linarith)) hN0.le
    have vb := abs_le.1 val
    have w : 1000000 * (a * ((k : ℝ) + 1)) / (N : ℝ) ^ 2 ≤ N := by
      rw [div_le_iff₀ (pow_pos hN0 2)]
      have m := mul_le_mul al (show (k : ℝ) + 1 ≤ N by linarith) (by linarith) (by positivity)
      have m' := mul_le_mul_of_nonneg_right (show (1000 : ℝ) ≤ N by linarith) (sq_nonneg (N : ℝ))
      nlinarith
    have m1 : a * (1 + 2 / N) ≤ N := by
      have : 1 + 2 / (N : ℝ) ≤ 2 := by
        have : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; linarith
        linarith
      have := mul_le_mul al this (by positivity) (by positivity)
      linarith
    have m0 : 0 ≤ a * (1 + 2 / (N : ℝ)) := mul_nonneg a0 (by positivity)
    have N4 : (N : ℝ) ^ 2 + 2 * N ≤ (N : ℝ) ^ 4 := by
      have p : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have c : (N : ℝ) ^ 3 = (N : ℝ) ^ 2 * N := by ring
      have m := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ N by linarith) (sq_nonneg (N : ℝ))
      have m2 : (N : ℝ) * 4 ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_left (by linarith) hN0.le
      nlinarith
    rw [abs_le, hK]; constructor <;> linarith [vb.1, vb.2]
  have main := E_good_le b hk.le (fun h => |Bst A h - bst N A k|) g K (by positivity) g0 good bad
  refine main.trans ?_
  have Eg : (qKern N).E k g [] ≤ 8000000 * R / N / 1000 + 101 / 100 / j ^ 2 * (4000000 * S) +
      2 / j ^ 3 * ((N : ℝ) ^ 2 * Real.sqrt N) := by
    have e : g = fun h => 8000000 * R / N / 1000 + ((101 / 100 / j ^ 2) * |Vst A h - vE| +
        (2 / j ^ 3) * |T h - μ|) := by
      funext h; simp only [hg]; ring
    rw [e, (qKern N).E_add, (qKern N).E_const, (qKern N).E_add, (qKern N).E_mul, (qKern N).E_mul, ← add_assoc]
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left EV (div_nonneg (by norm_num) (sq_nonneg _))))
      (mul_le_mul_of_nonneg_left (E_T_le A s b.even) (div_nonneg (by norm_num) (pow_nonneg j0.le 3)))
  have tiny : K * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) ≤ 1 / (N : ℝ) ^ 6 := by
    rw [le_div_iff₀ (pow_pos hN0 6), hK]
    refine le_trans (le_of_eq ?_) b.tiny
    ring
  have NR : (N : ℝ) * R ≤ S := by
    rw [hS]
    refine Real.le_sqrt_of_sq_le ?_
    have := mul_le_mul_of_nonneg_left RN (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * R by positivity)
    nlinarith
  have S1 : 1 ≤ S := by
    have := mul_le_mul (show (1 : ℝ) ≤ N by linarith) R1 (by norm_num) (by linarith : (0 : ℝ) ≤ N)
    linarith
  have j2 : 99 / 100 * (N : ℝ) ^ 2 ≤ j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
    nlinarith [sq_nonneg (N : ℝ)]
  have j3 : 99 / 100 * (N : ℝ) ^ 3 ≤ j ^ 3 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith
  have A1 : 8000000 * R / N / 1000 ≤ 8000 * S / (N : ℝ) ^ 2 := by
    have e : 8000000 * R / N / 1000 = 8000 * (N * R) / (N : ℝ) ^ 2 := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have A2 : 101 / 100 / j ^ 2 * (4000000 * S) ≤ 4100000 * S / (N : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos j0 2) (pow_pos hN0 2)]
    have := mul_le_mul_of_nonneg_left j2 (show 0 ≤ 4100000 * S by positivity)
    have z : 0 ≤ S * (N : ℝ) ^ 2 := by positivity
    nlinarith
  have sN : Real.sqrt N ≤ N := by
    refine Real.sqrt_le_iff.2 ⟨hN0.le, ?_⟩
    rw [sq]; exact le_mul_of_one_le_left hN0.le (by linarith)
  have A3 : 2 / j ^ 3 * ((N : ℝ) ^ 2 * Real.sqrt N) ≤ 3 * S / (N : ℝ) ^ 2 := by
    have sS : (N : ℝ) * Real.sqrt N ≤ S := by
      rw [hS]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hN0.le]
      have := mul_le_mul_of_nonneg_left R1 (show (0 : ℝ) ≤ (N : ℝ) ^ 3 by positivity)
      nlinarith
    have b1 : 2 / j ^ 3 * ((N : ℝ) ^ 2 * Real.sqrt N) ≤ 3 * ((N : ℝ) * Real.sqrt N) / (N : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos j0 3) (pow_pos hN0 2)]
      have z : 0 ≤ (N : ℝ) * Real.sqrt N := mul_nonneg hN0.le (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left j3 (show 0 ≤ 3 * ((N : ℝ) * Real.sqrt N) by positivity)
      have z2 : 0 ≤ Real.sqrt N * (N : ℝ) ^ 4 := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    exact b1.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  have A4 : 1 / (N : ℝ) ^ 6 ≤ S / (N : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hN0 6) (pow_pos hN0 2), one_mul]
    have p : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact p.trans (le_mul_of_one_le_left (pow_nonneg hN0.le _) S1)
  refine (add_le_add (Eg.trans (add_le_add (add_le_add A1 A2) A3)) (tiny.trans A4)).trans ?_
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end Schedules
