module

public import Schedules.T2F

/-!
# Theorem 2: the conditional mean
-/

@[expose] public section


namespace Schedules

open Finset Equiv Matrix Sequential Filter
open scoped Topology

variable {N : ℕ}

/-! ## The conditional mean -/

theorem Tst_bounds {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {t : ℕ} (h : IsHost G N t) (τ : Perm (Fin N)) :
    0 ≤ Tst G τ ∧ Tst G τ ≤ N * t := by
  have f01 : ∀ x y : Fin N, 0 ≤ fm G x y ∧ fm G x y ≤ 1 := by
    intro x y; rw [fm_apply]; split_ifs <;> norm_num
  refine ⟨sum_nonneg fun x _ => sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (f01 _ _).1 (f01 _ _).1) (f01 _ _).1, ?_⟩
  have row : ∀ x : Fin N, ∑ w, fm G x w ≤ t := by
    intro x
    have e : ∑ w, fm G x w = ((fN G x).card : ℝ) := by
      simp only [fm_apply]
      rw [sum_boole, filter_univ_mem]
    rw [e]
    have c : (fN G x).card ≤ t := by
      have d := h.deg x
      have q : (nbr G univ x).card + (fN G x).card + 1 ≤ N := by
        have dj : Disjoint (nbr G univ x) (fN G x) := by
          rw [disjoint_left]
          intro w a b
          exact (mem_fN.1 b).2 (mem_filter.1 a).2
        have s : nbr G univ x ∪ fN G x ⊆ univ.erase x := by
          intro w hw
          refine mem_erase.2 ⟨?_, mem_univ _⟩
          rcases mem_union.1 hw with a | a
          · exact (mem_filter.1 a).2.ne'
          · exact (mem_fN.1 a).1
        have := card_le_card s
        rw [card_union_of_disjoint dj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
        have := x.2
        omega
      omega
    exact_mod_cast c
  refine (sum_le_sum fun x _ => (sum_le_sum fun w _ => ?_).trans (row x)).trans (le_of_eq ?_)
  · exact (mul_le_of_le_one_right (mul_nonneg (f01 _ _).1 (f01 _ _).1) (f01 _ _).2).trans
      (mul_le_of_le_one_right (f01 _ _).1 (f01 _ _).2)
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

set_option maxHeartbeats 3200000 in
/-- The mean over `F` of the conditional mean of one term of `B_t`. -/
theorem EU_cond (ne : (factorizations N).Nonempty) (big : Big N) {t i : ℕ} (ht : 1000 * t ≤ N) (hi : i < t) :
    |EU N (fun F => ex (hostGraph (rounds t F)) (fun σ => (Yst (ext F i) σ : ℝ))) - (1 + 2 / (N : ℝ))| ≤
      10000000 * ((t : ℝ) + 1) * (1 + gam N) / (N : ℝ) ^ 2 := by
  have NN := big.large
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast NN
  have hN0 : (0 : ℝ) < N := by linarith
  have tD : t ≤ N - 1 := by omega
  have iD : i < N - 1 := lt_of_lt_of_le hi tD
  have trN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  set M : (Fin (N - 1) → Perm (Fin N)) → ℝ := fun F =>
    ((N : ℝ) * (N - 2 * t) - N + ∑ p ∈ range t, ∑ q ∈ range t, Zc F i p q) * (1 + 2 * ((t : ℝ) / N) / j) / j ^ 2
      with hM
  have near : ∀ F ∈ factorizations N,
      |ex (hostGraph (rounds t F)) (fun σ => (Yst (ext F i) σ : ℝ)) - M F| ≤
        9000000 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
    intro F hF
    have Fo := mem_factorizations.1 hF
    have sh := sched_rounds Fo tD
    have len := length_rounds (N := N) t F
    have s : Sizes N t := ⟨NN, ht⟩
    have host : IsHost (hostGraph (rounds t F)) N t := by
      have := isHost_of_sched sh
      rwa [len] at this
    have u : Used (hostGraph (rounds t F)) (ext F i) := by
      have := used_of_sched sh (i := i) (by rw [len]; exact hi)
      rwa [rnd_rounds hi] at this
    have rg : Reg (hostGraph (rounds t F)) N t (max (t : ℝ) 1) := by
      have := reg_det sh (by omega) (by rw [len]; omega)
      rwa [len] at this
    have R1 : (1 : ℝ) ≤ max (t : ℝ) 1 := le_max_right _ _
    have RN : max (t : ℝ) 1 ≤ N := max_le (by linarith) (by linarith)
    have m := mean_Y_fine u host s big.even rg R1 RN
    rw [← hj] at m
    have U : (N : ℝ) * (N - 2 * t) + (Ust (hostGraph (rounds t F)) (ext F i) - N) =
        (N : ℝ) * (N - 2 * t) - N + ∑ p ∈ range t, ∑ q ∈ range t, Zc F i p q := by
      rw [Ust_rounds Fo tD]; ring
    rw [U] at m
    obtain ⟨T0, T1⟩ := Tst_bounds host (ext F i)
    set T := Tst (hostGraph (rounds t F)) (ext F i) with hT
    have second : |2 * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2 + T) / j ^ 3| ≤
        100 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
      have num : |2 * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2 + T)| ≤ 10 * N * ((t : ℝ) + 1) := by
        have tt : (t : ℝ) ^ 2 ≤ N * t := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) t0
        have z : (0 : ℝ) ≤ N * t := by positivity
        have z2 : (0 : ℝ) ≤ (t : ℝ) ^ 2 := sq_nonneg _
        rw [abs_le]; constructor <;> nlinarith
      rw [abs_div, abs_of_pos (pow_pos j0 3), div_le_div_iff₀ (pow_pos j0 3) (pow_pos hN0 2)]
      refine (mul_le_mul_of_nonneg_right num (sq_nonneg _)).trans ?_
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
      have m1 := mul_le_mul_of_nonneg_left p (show (0 : ℝ) ≤ 100 * ((t : ℝ) + 1) by positivity)
      have z : (0 : ℝ) ≤ ((t : ℝ) + 1) * (N : ℝ) ^ 3 := by positivity
      have e1 : 10 * (N : ℝ) * ((t : ℝ) + 1) * (N : ℝ) ^ 2 = 10 * (((t : ℝ) + 1) * (N : ℝ) ^ 3) := by ring
      have e2 : 100 * ((t : ℝ) + 1) * (998 / 1000 * (N : ℝ)) ^ 3 =
          100 * (998 / 1000) ^ 3 * (((t : ℝ) + 1) * (N : ℝ) ^ 3) := by ring
      rw [e1]; rw [e2] at m1
      norm_num at m1
      linarith
    have err : 8000000 * max (t : ℝ) 1 / (N : ℝ) ^ 2 ≤ 8000000 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
      exact max_le (by linarith) (by linarith)
    have z : (0 : ℝ) ≤ ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by positivity
    have a1 := abs_le.1 (m.trans err)
    have a2 := abs_le.1 second
    have e1 : 9000000 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 = 9000000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) := by ring
    have e2 : 8000000 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 = 8000000 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) := by ring
    have e3 : 100 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 = 100 * (((t : ℝ) + 1) / (N : ℝ) ^ 2) := by ring
    rw [e2] at a1
    rw [e3] at a2
    rw [e1, hM, abs_le]
    dsimp only
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have E1 := abs_EU_sub_le ne near
  -- the mean of the main term
  set V := ((t : ℝ) - 1) * gam N + ((t : ℝ) - 1) * ((t : ℝ) - 2) * bet N with hV
  have EM : EU N M = ((N : ℝ) * (N - 2 * t) + V) * (1 + 2 * ((t : ℝ) / N) / j) / j ^ 2 := by
    have e : M = fun F => (1 + 2 * ((t : ℝ) / N) / j) / j ^ 2 * (((N : ℝ) * (N - 2 * t) - N) +
        ∑ p ∈ range t, ∑ q ∈ range t, Zc F i p q) := by
      funext F; rw [hM]; ring
    have h5 : 4 ≤ N - 1 := by omega
    rw [e, EU_const_mul, EU_add, EU_const ne, EU_sum_Zc ne (by omega) tD hi, hV]
    ring
  have main : |EU N M - (1 + 2 / (N : ℝ))| ≤ 100 * ((t : ℝ) + 1) * (1 + gam N) / (N : ℝ) ^ 2 := by
    obtain ⟨g0, gN⟩ := gam_bounds ne
    set g := gam N with hg
    have B := bet_eq ne (show 4 ≤ N - 1 by omega)
    rw [← hg] at B
    have n3 : (0 : ℝ) < (N : ℝ) - 3 := by linarith
    have bv : bet N = 1 + (3 - g) / ((N : ℝ) - 3) := by
      have : bet N = (N - g) / ((N : ℝ) - 3) := by
        rw [eq_div_iff n3.ne', mul_comm]; exact B
      rw [this, eq_comm, ← sub_eq_zero]
      field_simp
      ring
    set u := (t : ℝ) + 1 with hu
    have u1 : 1 ≤ u := by linarith
    have uN : u ≤ N / 999 := by rw [hu]; linarith
    set e := V - (t : ℝ) ^ 2 with he
    have eb : |e| ≤ 10 * u * (1 + g) := by
      have e' : e = ((t : ℝ) - 1) * g - 3 * t + 2 + ((t : ℝ) - 1) * ((t : ℝ) - 2) / ((N : ℝ) - 3) * (3 - g) := by
        rw [he, hV, bv]; ring
      have r : |((t : ℝ) - 1) * ((t : ℝ) - 2) / ((N : ℝ) - 3)| ≤ u := by
        rw [abs_div, abs_of_pos n3, div_le_iff₀ n3, abs_mul]
        have a1 : |(t : ℝ) - 1| ≤ u := by rw [abs_le]; constructor <;> linarith
        have a2 : |(t : ℝ) - 2| ≤ (N : ℝ) - 3 := by rw [abs_le]; constructor <;> linarith
        exact mul_le_mul a1 a2 (abs_nonneg _) (by linarith)
      have a1 : |((t : ℝ) - 1) * g| ≤ u * g := by
        rw [abs_mul, abs_of_nonneg g0]
        exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) g0
      have a3 : |((t : ℝ) - 1) * ((t : ℝ) - 2) / ((N : ℝ) - 3) * (3 - g)| ≤ u * (3 + g) := by
        rw [abs_mul]
        exact mul_le_mul r (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by linarith)
      have ug : 0 ≤ u * g := mul_nonneg (by linarith) g0
      have b1 := abs_le.1 a1
      have b3 := abs_le.1 a3
      rw [e', abs_le]
      constructor <;> nlinarith [b1.1, b1.2, b3.1, b3.2]
    have j2 : 99 / 100 * (N : ℝ) ^ 2 ≤ j ^ 2 := by
      have p := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
      have z : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
      rw [mul_pow] at p
      norm_num at p ⊢
      linarith
    have j20 : 0 < j ^ 2 := pow_pos j0 2
    have N20 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN0 2
    have P : ((N : ℝ) * (N - 2 * t) + V) * (1 + 2 * ((t : ℝ) / N) / j) / j ^ 2 =
        (1 + 2 / j + (1 + e) / j ^ 2) * (1 + 2 * t / (N * j)) := by
      have q : (N : ℝ) * (N - 2 * t) + V = j ^ 2 + 2 * j + 1 + e := by rw [he, hj]; ring
      rw [q]
      field_simp
      ring
    rw [EM, P]
    set z := (1 + e) / j ^ 2 with hz
    have zb : |z| ≤ 12 * u * (1 + g) / (N : ℝ) ^ 2 := by
      rw [hz, abs_div, abs_of_pos j20, div_le_div_iff₀ j20 N20]
      have a : |1 + e| ≤ 11 * u * (1 + g) := by
        have := abs_add_le 1 e
        rw [abs_one] at this
        have ug : 1 ≤ u * (1 + g) := by nlinarith
        linarith
      refine (mul_le_mul_of_nonneg_right a N20.le).trans ?_
      have m := mul_le_mul_of_nonneg_left j2 (show (0 : ℝ) ≤ 12 * u * (1 + g) by positivity)
      have zz : (0 : ℝ) ≤ u * (1 + g) * (N : ℝ) ^ 2 := by positivity
      nlinarith
    have first : |2 / j - 2 / (N : ℝ)| ≤ 3 * u / (N : ℝ) ^ 2 := by
      have e1 : 2 / j - 2 / (N : ℝ) = 2 * u / (j * N) := by
        rw [hu, div_sub_div _ _ j0.ne' hN0.ne', hj]; ring
      rw [e1, abs_of_nonneg (by positivity), div_le_div_iff₀ (mul_pos j0 hN0) N20]
      have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right jN hN0.le) (show (0 : ℝ) ≤ 3 * u by positivity)
      have zz : (0 : ℝ) ≤ u * (N : ℝ) ^ 2 := by positivity
      nlinarith
    set c := 2 * (t : ℝ) / (N * j) with hc
    have c0 : 0 ≤ c := div_nonneg (by positivity) (mul_pos hN0 j0).le
    have cb : c ≤ 3 * u / (N : ℝ) ^ 2 := by
      rw [hc, div_le_div_iff₀ (mul_pos hN0 j0) N20]
      have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left jN hN0.le) (show (0 : ℝ) ≤ 3 * u by positivity)
      have zz : (0 : ℝ) ≤ u * (N : ℝ) ^ 2 := by positivity
      have m2 := mul_le_mul_of_nonneg_right (show 2 * (t : ℝ) ≤ 2 * u by linarith) N20.le
      nlinarith
    have S : |1 + 2 / j + z| ≤ 2 := by
      have a : 2 / j ≤ 1 / 10 := by
        rw [div_le_iff₀ j0]; linarith
      have a0 : 0 ≤ 2 / j := by positivity
      have b : 12 * u * (1 + g) / (N : ℝ) ^ 2 ≤ 1 / 10 := by
        rw [div_le_iff₀ N20]
        have m : u * (1 + g) ≤ N / 999 * (1 + N) :=
          mul_le_mul uN (by linarith) (by linarith) (by positivity)
        have l : (N : ℝ) ≤ (N : ℝ) ^ 2 / 10000000000 := by
          rw [le_div_iff₀ (by norm_num), sq]
          exact mul_le_mul_of_nonneg_left hN hN0.le
        have e2 : (N : ℝ) / 999 * (1 + N) = (N + (N : ℝ) ^ 2) / 999 := by ring
        rw [e2] at m
        linarith
      have := abs_le.1 (zb.trans b)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have split : (1 + 2 / j + z) * (1 + c) - (1 + 2 / (N : ℝ)) = (2 / j - 2 / N) + z + (1 + 2 / j + z) * c := by
      ring
    rw [split]
    have t3 : |(1 + 2 / j + z) * c| ≤ 2 * (3 * u / (N : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg c0]
      exact mul_le_mul S cb c0 (by norm_num)
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add first zb) t3).trans ?_)
    have e4 : 3 * u / (N : ℝ) ^ 2 + 12 * u * (1 + g) / (N : ℝ) ^ 2 + 2 * (3 * u / (N : ℝ) ^ 2) =
        (9 * u + 12 * u * (1 + g)) / (N : ℝ) ^ 2 := by ring
    rw [e4]
    refine div_le_div_of_nonneg_right ?_ N20.le
    have ug : 0 ≤ u * g := mul_nonneg (by linarith) g0
    nlinarith
  obtain ⟨g0, -⟩ := gam_bounds ne
  have a1 := abs_le.1 E1
  have a2 := abs_le.1 main
  have tot : 9000000 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 + 100 * ((t : ℝ) + 1) * (1 + gam N) / (N : ℝ) ^ 2 ≤
      10000000 * ((t : ℝ) + 1) * (1 + gam N) / (N : ℝ) ^ 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have z : 0 ≤ ((t : ℝ) + 1) * gam N := mul_nonneg (by linarith) g0
    nlinarith
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end Schedules
