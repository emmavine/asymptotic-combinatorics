module

public import Schedules.Lemma5

/-!
# Lemma 5: conclusion
`Q(Reg(t) for all t ≤ N / 1000) ≥ 1 - exp(-N^(1/20))` for `N` large, with `R = N^(3/5)`.
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter

variable {N : ℕ}

theorem mean_congr_next {h : List (Perm (Fin N))} (hne : (nextSet h).Nonempty) {f g : Perm (Fin N) → ℝ}
    (H : ∀ a ∈ nextSet h, f a = g a) : (qKern N).mean f h = (qKern N).mean g h := by
  rw [mean_qKern hne, mean_qKern hne, sum_congr rfl H]

/-- Number of new candidates for a double codegree. -/
theorem card_sdiff_c2 {h : List (Perm (Fin N))} (hh : Sched h) {u v : Fin N} (huv : u ≠ v) :
    ((fN (hostGraph h) v \ insert u (fN (hostGraph h) u)).card : ℝ) =
      h.length - c2 h u v - (if u ∈ fN (hostGraph h) v then 1 else 0) := by
  have H := isHost_of_sched hh
  have e := card_sdiff_add_card_inter (fN (hostGraph h) v) (insert u (fN (hostGraph h) u))
  rw [card_fN H] at e
  have uu : u ∉ fN (hostGraph h) u := fun q => (mem_fN.1 q).1 rfl
  have i : (fN (hostGraph h) v ∩ insert u (fN (hostGraph h) u)).card =
      c2 h u v + if u ∈ fN (hostGraph h) v then 1 else 0 := by
    unfold c2
    rw [inter_comm (fN (hostGraph h) u)]
    split_ifs with q
    · rw [inter_insert_of_mem q, card_insert_of_notMem fun m => uu (mem_inter.1 m).2]
    · rw [inter_insert_of_notMem q, add_zero]
  rw [i] at e
  have : ((fN (hostGraph h) v \ insert u (fN (hostGraph h) u)).card : ℝ) +
      (c2 h u v + if u ∈ fN (hostGraph h) v then 1 else 0) = h.length := by
    have := congrArg (fun n : ℕ => (n : ℝ)) e
    push_cast at this
    exact this
  linarith

theorem card_sdiff_c3 {h : List (Perm (Fin N))} {u v w : Fin N} :
    (((fN (hostGraph h) v ∩ fN (hostGraph h) w) \ insert u (fN (hostGraph h) u)).card : ℝ) =
      c2 h v w - c3 h u v w - (if u ∈ fN (hostGraph h) v ∩ fN (hostGraph h) w then 1 else 0) := by
  set P := fN (hostGraph h) v ∩ fN (hostGraph h) w with hP
  have e := card_sdiff_add_card_inter P (insert u (fN (hostGraph h) u))
  have uu : u ∉ fN (hostGraph h) u := fun q => (mem_fN.1 q).1 rfl
  have t3 : P ∩ fN (hostGraph h) u = fN (hostGraph h) u ∩ fN (hostGraph h) v ∩ fN (hostGraph h) w := by
    rw [hP, inter_comm, inter_assoc]
  have i : (P ∩ insert u (fN (hostGraph h) u)).card = c3 h u v w + if u ∈ P then 1 else 0 := by
    unfold c3
    rw [← t3]
    split_ifs with q
    · rw [inter_insert_of_mem q, card_insert_of_notMem fun m => uu (mem_inter.1 m).2]
    · rw [inter_insert_of_notMem q, add_zero]
  rw [i] at e
  have : ((P \ insert u (fN (hostGraph h) u)).card : ℝ) + (c3 h u v w + if u ∈ P then 1 else 0) = c2 h v w := by
    have := congrArg (fun n : ℕ => (n : ℝ)) e
    push_cast at this
    exact this
  linarith

/-! ## The two recursions -/

/-- `z_2 = c_2 - t^2 / N`. -/
noncomputable def z2 (u v : Fin N) (h : List (Perm (Fin N))) : ℝ := c2 h u v - (h.length : ℝ) ^ 2 / N

noncomputable def z3 (u v w : Fin N) (h : List (Perm (Fin N))) : ℝ :=
  c3 h u v w - (h.length : ℝ) ^ 3 / (N : ℝ) ^ 2

theorem c2_nil (u v : Fin N) : c2 ([] : List (Perm (Fin N))) u v = 0 := by
  unfold c2
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨σ, hσ, -⟩ := (mem_fN_host sched_nil).1 (mem_inter.1 hw).1
  simp at hσ

theorem c3_nil (u v w : Fin N) : c3 ([] : List (Perm (Fin N))) u v w = 0 := by
  have := c2_nil u v
  unfold c2 at this
  unfold c3
  rw [card_eq_zero] at this ⊢
  rw [this, empty_inter]

/-- The products `∏ (1 - k / j)^{-1}` stay between `1` and `1.1`. -/
theorem lam_bounds {T : ℕ} (s : Sizes N T) (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ 3) :
    (∀ t < T, 0 ≤ k / ((N : ℝ) - 1 - t) ∧ k / ((N : ℝ) - 1 - t) ≤ 1 / 2) ∧
      (∀ t ≤ T, 1 ≤ ∏ r ∈ range t, (1 - k / ((N : ℝ) - 1 - r))⁻¹ ∧
        ∏ r ∈ range t, (1 - k / ((N : ℝ) - 1 - r))⁻¹ ≤ 11 / 10) := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have each : ∀ t < T, 0 ≤ k / ((N : ℝ) - 1 - t) ∧ k / ((N : ℝ) - 1 - t) ≤ 4 / N := by
    intro t ht
    have : (t : ℝ) ≤ T := by exact_mod_cast ht.le
    have j0 : (0 : ℝ) < (N : ℝ) - 1 - t := by linarith
    refine ⟨div_nonneg hk0 j0.le, ?_⟩
    rw [div_le_div_iff₀ j0 hN0]
    have := mul_le_mul_of_nonneg_right hk hN0.le
    linarith
  have h1 : ∀ t < T, 0 ≤ k / ((N : ℝ) - 1 - t) ∧ k / ((N : ℝ) - 1 - t) ≤ 1 / 2 := fun t ht =>
    ⟨(each t ht).1, (each t ht).2.trans (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)⟩
  refine ⟨h1, fun t ht => ?_⟩
  have sum : ∑ r ∈ range T, k / ((N : ℝ) - 1 - r) ≤ 4 / 1000 := by
    refine (sum_le_card_nsmul _ _ (4 / (N : ℝ)) fun r hr => (each r (mem_range.1 hr)).2).trans ?_
    rw [card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  obtain ⟨a, b⟩ := prod_inv_bounds (lam := fun r => k / ((N : ℝ) - 1 - r)) h1 sum t ht
  refine ⟨a, b.trans ?_⟩
  refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem pairs_tail {T : ℕ} (s : Sizes N T) (hev : Even N) {u v : Fin N} (huv : u ≠ v) {x : ℝ} (hx : 0 ≤ x)
    (t : ℕ) (ht : t ≤ T) :
    (qKern N).pr t (fun h => x + 1 < |z2 u v h|) ≤ 2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨l1, l2⟩ := lam_bounds s 2 (by norm_num) (by norm_num)
  have sz : ∀ h : List (Perm (Fin N)), h.length < T → Sizes N h.length := fun h hh =>
    ⟨s.large, by have := s.small; omega⟩
  have main := stopped_azuma s hev (z2 u v) (fun t => 2 / ((N : ℝ) - 1 - t)) (fun _ => True) 4 (4 / N) x (11 / 10)
    (by norm_num) (by positivity) hx l1 (fun t ht => (l2 t ht).2) (fun t ht => (l2 t ht).1)
    (by simp [z2, c2_nil]) (fun h hh hl a ha => ?_) (fun h hh hl _ => ?_) t ht
  · refine le_trans ?_ main
    unfold Kern.pr
    refine (qKern N).E_mono fun h hl => ?_
    by_cases q : x + 1 < |z2 u v h|
    swap
    · rw [if_neg q]; split_ifs <;> norm_num
    rw [if_pos q, if_pos]
    refine ⟨fun _ _ => trivial, lt_of_le_of_lt (add_le_add le_rfl ?_) q⟩
    have : (t : ℝ) ≤ T := by exact_mod_cast ht
    rw [mul_div_assoc', div_le_one hN0]; linarith
  · have hl' : (h.length : ℝ) + 1 ≤ T := by exact_mod_cast hl
    have e : z2 u v (h ++ [a]) - z2 u v h = (if a u ∈ fN (hostGraph h) v then 1 else 0) +
        (if a v ∈ fN (hostGraph h) u then 1 else 0) - (2 * (h.length : ℝ) + 1) / N := by
      unfold z2
      rw [c2_snoc hh ha huv, List.length_append, List.length_singleton]
      push_cast; ring
    have q0 : 0 ≤ (2 * (h.length : ℝ) + 1) / N := by positivity
    have q1 : (2 * (h.length : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN0]; have : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _; linarith
    rw [e, abs_le]
    constructor <;> split_ifs <;> linarith
  · have hl' : (h.length : ℝ) ≤ T := by exact_mod_cast hl.le
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    set j := (N : ℝ) - 1 - h.length with hj
    have j0 : 0 < j := by rw [hj]; linarith
    have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
    have ne := nextSet_nonempty hh (sz h hl) hev
    have mean : (qKern N).mean (fun a => z2 u v (h ++ [a])) h = c2 h u v +
        (qKern N).mean (fun a => if a u ∈ fN (hostGraph h) v then (1 : ℝ) else 0) h +
        (qKern N).mean (fun a => if a v ∈ fN (hostGraph h) u then (1 : ℝ) else 0) h -
        ((h.length : ℝ) + 1) ^ 2 / N := by
      rw [mean_congr_next ne (g := fun a => (c2 h u v : ℝ) +
        (if a u ∈ fN (hostGraph h) v then (1 : ℝ) else 0) +
        (if a v ∈ fN (hostGraph h) u then (1 : ℝ) else 0) - ((h.length : ℝ) + 1) ^ 2 / N) (fun a ha => by
          unfold z2
          rw [c2_snoc hh ha huv, List.length_append, List.length_singleton]
          push_cast; ring)]
      rw [Kern.mean_sub, Kern.mean_add, Kern.mean_add, Kern.mean_const, Kern.mean_const]
    have H := isHost_of_sched hh
    have m1 := abs_mean_mem_sub_le hh (sz h hl) hev u (fN (hostGraph h) v) (card_fN H v).le
    have m2 := abs_mean_mem_sub_le hh (sz h hl) hev v (fN (hostGraph h) u) (card_fN H u).le
    rw [card_sdiff_c2 hh huv, ← hj] at m1
    rw [card_sdiff_c2 hh huv.symm, ← hj] at m2
    have sym : c2 h v u = c2 h u v := by unfold c2; rw [inter_comm]
    rw [sym] at m2
    set p1 := (qKern N).mean (fun a => if a u ∈ fN (hostGraph h) v then (1 : ℝ) else 0) h with hp1
    set p2 := (qKern N).mean (fun a => if a v ∈ fN (hostGraph h) u then (1 : ℝ) else 0) h with hp2
    set d1 : ℝ := if u ∈ fN (hostGraph h) v then 1 else 0 with hd1
    set d2 : ℝ := if v ∈ fN (hostGraph h) u then 1 else 0 with hd2
    have d10 : 0 ≤ d1 ∧ d1 ≤ 1 := by rw [hd1]; split_ifs <;> norm_num
    have d20 : 0 ≤ d2 ∧ d2 ≤ 1 := by rw [hd2]; split_ifs <;> norm_num
    set c := (c2 h u v : ℝ) with hc
    set r := (h.length : ℝ) with hr
    have key : (qKern N).mean (fun a => z2 u v (h ++ [a])) h - (1 - 2 / j) * z2 u v h =
        (p1 - (r - c - d1) / j) + (p2 - (r - c - d2) / j) + (2 * r / (N * j) - 1 / N - (d1 + d2) / j) := by
      have er : (N : ℝ) = j + 1 + r := by rw [hj]; ring
      rw [mean]
      unfold z2
      rw [← hc, ← hr, er]
      have := j0.ne'
      have : j + 1 + r ≠ 0 := by rw [← er]; exact hN0.ne'
      field_simp
      ring
    rw [key]
    have a1 : 2 * r / (N * j) ≤ 1 / (100 * N) := by
      rw [div_le_div_iff₀ (mul_pos hN0 j0) (by positivity)]
      have : 200 * r ≤ j := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this hN0.le]
    have a0 : 0 ≤ 2 * r / (N * j) := div_nonneg (by linarith) (mul_pos hN0 j0).le
    have a2 : (d1 + d2) / j ≤ 201 / 100 / N := by
      rw [div_le_div_iff₀ j0 hN0]
      have := mul_le_mul_of_nonneg_right (show d1 + d2 ≤ 2 by linarith [d10.2, d20.2]) hN0.le
      linarith
    have a3 : 0 ≤ (d1 + d2) / j := div_nonneg (by linarith [d10.1, d20.1]) j0.le
    have a4 : 82 / (1000 * j) ≤ 9 / 100 / N := by
      rw [div_le_div_iff₀ (by positivity) hN0]; linarith
    have rest : |2 * r / (N * j) - 1 / N - (d1 + d2) / j| ≤ 1 / (100 * N) + 1 / N + 201 / 100 / N := by
      have z : (0 : ℝ) ≤ 1 / N := by positivity
      rw [abs_le]; constructor <;> linarith
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add m1 m2)) rest).trans ?_)
    have e : (4 : ℝ) / N = 9 / 100 / N + 9 / 100 / N + (1 / (100 * N) + 1 / N + 201 / 100 / N) + 80 / 100 / N := by
      field_simp; ring
    have z : (0 : ℝ) ≤ 80 / 100 / N := by positivity
    rw [e]; linarith

/-- All double codegrees are within `x + 1` of `t^2 / N`. -/
def PairsGood (x : ℝ) (h : List (Perm (Fin N))) : Prop := ∀ u v : Fin N, u ≠ v → |z2 u v h| ≤ x + 1

set_option maxHeartbeats 1600000 in
theorem triples_tail {T : ℕ} (s : Sizes N T) (hev : Even N) {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) {x : ℝ} (hx : 20 ≤ x) (t : ℕ) (ht : t ≤ T) :
    (qKern N).pr t (fun h => (∀ r < t, PairsGood x (h.take r)) ∧ x + x < |z3 u v w h|) ≤
      2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) := by
  classical
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨l1, l2⟩ := lam_bounds s 3 (by norm_num) (by norm_num)
  have sz : ∀ h : List (Perm (Fin N)), h.length < T → Sizes N h.length := fun h hh =>
    ⟨s.large, by have := s.small; omega⟩
  have x0 : 0 ≤ x := by linarith
  have main := stopped_azuma s hev (z3 u v w) (fun t => 3 / ((N : ℝ) - 1 - t)) (PairsGood x) 4 (4 * x / N) x (11 / 10)
    (by norm_num) (by positivity) x0 l1 (fun t ht => (l2 t ht).2) (fun t ht => (l2 t ht).1)
    (by simp [z3, c3_nil]) (fun h hh hl a ha => ?_) (fun h hh hl good => ?_) t ht
  · refine le_trans ?_ main
    unfold Kern.pr
    refine (qKern N).E_mono fun h hl => ?_
    by_cases q : (∀ r < t, PairsGood x (h.take r)) ∧ x + x < |z3 u v w h|
    swap
    · rw [if_neg q]; split_ifs <;> norm_num
    rw [if_pos q, if_pos]
    refine ⟨q.1, lt_of_le_of_lt (add_le_add le_rfl ?_) q.2⟩
    have : (t : ℝ) ≤ T := by exact_mod_cast ht
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right (show 11 / 10 * (t : ℝ) * 4 ≤ N by linarith) x0
    linarith
  · have hl' : (h.length : ℝ) + 1 ≤ T := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    have e : z3 u v w (h ++ [a]) - z3 u v w h =
        (if a u ∈ fN (hostGraph h) v ∩ fN (hostGraph h) w then 1 else 0) +
        (if a v ∈ fN (hostGraph h) u ∩ fN (hostGraph h) w then 1 else 0) +
        (if a w ∈ fN (hostGraph h) u ∩ fN (hostGraph h) v then 1 else 0) -
          (3 * (h.length : ℝ) ^ 2 + 3 * h.length + 1) / (N : ℝ) ^ 2 := by
      unfold z3
      rw [c3_snoc hh ha huv huw hvw, List.length_append, List.length_singleton]
      push_cast; ring
    have q0 : 0 ≤ (3 * (h.length : ℝ) ^ 2 + 3 * h.length + 1) / (N : ℝ) ^ 2 := by positivity
    have q1 : (3 * (h.length : ℝ) ^ 2 + 3 * h.length + 1) / (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have a : 1000 * ((h.length : ℝ) + 1) ≤ N := by linarith
      have := mul_le_mul a a (by positivity) hN0.le
      nlinarith
    rw [e, abs_le]
    constructor <;> split_ifs <;> linarith
  · have hl' : (h.length : ℝ) ≤ T := by exact_mod_cast hl.le
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    set j := (N : ℝ) - 1 - h.length with hj
    have j0 : 0 < j := by rw [hj]; linarith
    have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
    have ne := nextSet_nonempty hh (sz h hl) hev
    set Su := fN (hostGraph h) v ∩ fN (hostGraph h) w with hSu
    set Sv := fN (hostGraph h) u ∩ fN (hostGraph h) w with hSv
    set Sw := fN (hostGraph h) u ∩ fN (hostGraph h) v with hSw
    have mean : (qKern N).mean (fun a => z3 u v w (h ++ [a])) h = c3 h u v w +
        (qKern N).mean (fun a => if a u ∈ Su then (1 : ℝ) else 0) h +
        (qKern N).mean (fun a => if a v ∈ Sv then (1 : ℝ) else 0) h +
        (qKern N).mean (fun a => if a w ∈ Sw then (1 : ℝ) else 0) h -
        ((h.length : ℝ) + 1) ^ 3 / (N : ℝ) ^ 2 := by
      rw [mean_congr_next ne (g := fun a => (c3 h u v w : ℝ) +
        (if a u ∈ Su then (1 : ℝ) else 0) + (if a v ∈ Sv then (1 : ℝ) else 0) +
        (if a w ∈ Sw then (1 : ℝ) else 0) - ((h.length : ℝ) + 1) ^ 3 / (N : ℝ) ^ 2) (fun a ha => by
          unfold z3
          rw [c3_snoc hh ha huv huw hvw, List.length_append, List.length_singleton]
          push_cast; ring)]
      rw [Kern.mean_sub, Kern.mean_add, Kern.mean_add, Kern.mean_add, Kern.mean_const, Kern.mean_const]
    have H := isHost_of_sched hh
    have su : Su.card ≤ h.length := (card_le_card inter_subset_left).trans (card_fN H v).le
    have sv : Sv.card ≤ h.length := (card_le_card inter_subset_left).trans (card_fN H u).le
    have sw : Sw.card ≤ h.length := (card_le_card inter_subset_left).trans (card_fN H u).le
    have m1 := abs_mean_mem_sub_le hh (sz h hl) hev u Su su
    have m2 := abs_mean_mem_sub_le hh (sz h hl) hev v Sv sv
    have m3 := abs_mean_mem_sub_le hh (sz h hl) hev w Sw sw
    have k1 : ((Su \ insert u (fN (hostGraph h) u)).card : ℝ) =
        c2 h v w - c3 h u v w - (if u ∈ Su then 1 else 0) := card_sdiff_c3
    have k2 : ((Sv \ insert v (fN (hostGraph h) v)).card : ℝ) =
        c2 h u w - c3 h v u w - (if v ∈ Sv then 1 else 0) := card_sdiff_c3
    have k3 : ((Sw \ insert w (fN (hostGraph h) w)).card : ℝ) =
        c2 h u v - c3 h w u v - (if w ∈ Sw then 1 else 0) := card_sdiff_c3
    have s2 : c3 h v u w = c3 h u v w := by
      unfold c3; rw [inter_comm (fN (hostGraph h) v)]
    have s3 : c3 h w u v = c3 h u v w := by
      unfold c3; rw [inter_assoc, inter_comm]
    rw [k1, ← hj] at m1
    rw [k2, s2, ← hj] at m2
    rw [k3, s3, ← hj] at m3
    set p1 := (qKern N).mean (fun a => if a u ∈ Su then (1 : ℝ) else 0) h with hp1
    set p2 := (qKern N).mean (fun a => if a v ∈ Sv then (1 : ℝ) else 0) h with hp2
    set p3 := (qKern N).mean (fun a => if a w ∈ Sw then (1 : ℝ) else 0) h with hp3
    set d1 : ℝ := if u ∈ Su then 1 else 0 with hd1
    set d2 : ℝ := if v ∈ Sv then 1 else 0 with hd2
    set d3 : ℝ := if w ∈ Sw then 1 else 0 with hd3
    have d10 : 0 ≤ d1 ∧ d1 ≤ 1 := by rw [hd1]; split_ifs <;> norm_num
    have d20 : 0 ≤ d2 ∧ d2 ≤ 1 := by rw [hd2]; split_ifs <;> norm_num
    have d30 : 0 ≤ d3 ∧ d3 ≤ 1 := by rw [hd3]; split_ifs <;> norm_num
    have g1 := good v w hvw
    have g2 := good u w huw
    have g3 := good u v huv
    set c := (c3 h u v w : ℝ) with hc
    set a1 := (c2 h v w : ℝ) with ha1
    set a2 := (c2 h u w : ℝ) with ha2
    set a3 := (c2 h u v : ℝ) with ha3
    set r := (h.length : ℝ) with hr
    have y1 : |a1 - r ^ 2 / N| ≤ x + 1 := by simpa [z2, ← ha1, ← hr] using g1
    have y2 : |a2 - r ^ 2 / N| ≤ x + 1 := by simpa [z2, ← ha2, ← hr] using g2
    have y3 : |a3 - r ^ 2 / N| ≤ x + 1 := by simpa [z2, ← ha3, ← hr] using g3
    set Y := (a1 - r ^ 2 / N) + (a2 - r ^ 2 / N) + (a3 - r ^ 2 / N) with hY
    have Yb : |Y| ≤ 3 * (x + 1) := by
      refine (abs_add_le _ _).trans ?_
      have := (abs_add_le (a1 - r ^ 2 / N) (a2 - r ^ 2 / N)).trans (add_le_add y1 y2)
      linarith
    have key : (qKern N).mean (fun a => z3 u v w (h ++ [a])) h - (1 - 3 / j) * z3 u v w h =
        (p1 - (a1 - c - d1) / j) + (p2 - (a2 - c - d2) / j) + (p3 - (a3 - c - d3) / j) +
          (3 * r ^ 2 / ((N : ℝ) ^ 2 * j) - (3 * r + 1) / (N : ℝ) ^ 2 + (Y - (d1 + d2 + d3)) / j) := by
      have er : (N : ℝ) = j + 1 + r := by rw [hj]; ring
      rw [mean]
      unfold z3
      rw [hY, ← hc, ← hr, er]
      have := j0.ne'
      have : j + 1 + r ≠ 0 := by rw [← er]; exact hN0.ne'
      field_simp
      ring
    rw [key]
    have rN : 1000 * r ≤ N := by linarith
    have b1 : 0 ≤ 3 * r ^ 2 / ((N : ℝ) ^ 2 * j) ∧ 3 * r ^ 2 / ((N : ℝ) ^ 2 * j) ≤ 1 / N := by
      refine ⟨div_nonneg (by positivity) (mul_pos (pow_pos hN0 2) j0).le, ?_⟩
      rw [div_le_div_iff₀ (mul_pos (pow_pos hN0 2) j0) hN0]
      have q := mul_le_mul rN rN (by positivity) hN0.le
      have : 3 * r ^ 2 ≤ N * j := by
        have := mul_le_mul_of_nonneg_left jN hN0.le
        nlinarith
      have := mul_le_mul_of_nonneg_right this hN0.le
      nlinarith
    have b2 : 0 ≤ (3 * r + 1) / (N : ℝ) ^ 2 ∧ (3 * r + 1) / (N : ℝ) ^ 2 ≤ 1 / N := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (pow_pos hN0 2) hN0]
      have := mul_le_mul_of_nonneg_right (show 3 * r + 1 ≤ N by linarith) hN0.le
      nlinarith
    have b3 : |(Y - (d1 + d2 + d3)) / j| ≤ (3 * x + 6) * (101 / 100) / N := by
      have top : |Y - (d1 + d2 + d3)| ≤ 3 * x + 6 := by
        have := abs_le.1 Yb
        rw [abs_le]; constructor <;> linarith [d10.1, d10.2, d20.1, d20.2, d30.1, d30.2]
      rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 hN0]
      have h1 := mul_le_mul_of_nonneg_right top hN0.le
      have h2 := mul_le_mul_of_nonneg_left jN (show 0 ≤ (3 * x + 6) * (101 / 100) by positivity)
      nlinarith [mul_nonneg x0 hN0.le]
    have a4 : 82 / (1000 * j) ≤ 9 / 100 / N := by
      rw [div_le_div_iff₀ (by positivity) hN0]; linarith
    have rest : |3 * r ^ 2 / ((N : ℝ) ^ 2 * j) - (3 * r + 1) / (N : ℝ) ^ 2 + (Y - (d1 + d2 + d3)) / j| ≤
        1 / N + (3 * x + 6) * (101 / 100) / N := by
      refine (abs_add_le _ _).trans (add_le_add ?_ b3)
      rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add m1 m2)) m3)) rest).trans ?_)
    have e : 4 * x / N = 9 / 100 / N + 9 / 100 / N + 9 / 100 / N + (1 / N + (3 * x + 6) * (101 / 100) / N) +
        (97 * x / 100 - 733 / 100) / N := by
      field_simp; ring
    have z : (0 : ℝ) ≤ (97 * x / 100 - 733 / 100) / N := div_nonneg (by linarith) hN0.le
    rw [e]; linarith

/-! ## The union bound -/

theorem pr_exists_le {α : Type} [Fintype α] (K : Kern α) {ι : Type*} (I : Finset ι) (n : ℕ)
    (P : ι → List α → Prop) (Q : List α → Prop)
    (H : ∀ h : List α, h.length = n → Q h → ∃ i ∈ I, P i h) : K.pr n Q ≤ ∑ i ∈ I, K.pr n (P i) := by
  classical
  unfold Kern.pr
  rw [← K.E_sum]
  refine K.E_mono fun h hl => ?_
  have z : ∀ i ∈ I, (0 : ℝ) ≤ if P i h then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  by_cases q : Q h
  · obtain ⟨i, hi, p⟩ := H h (by simpa using hl) q
    rw [if_pos q]
    exact le_trans (by rw [if_pos p]) (single_le_sum z hi)
  · rw [if_neg q]; exact sum_nonneg z

theorem pr_take {α : Type} [Fintype α] (K : Kern α) {t T : ℕ} (h : t ≤ T) (P : List α → Prop) :
    K.pr T (fun l => P (l.take t)) = K.pr t P := by
  classical
  unfold Kern.pr
  exact K.E_take (F := ℝ) h (fun l => if P l then (1 : ℝ) else 0)

theorem large_enough : ∀ᶠ N : ℕ in atTop, 10000000000 ≤ N ∧ 20 ≤ (N : ℝ) ^ ((11 : ℝ) / 20) ∧
    2 * (N : ℝ) ^ ((11 : ℝ) / 20) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) ∧
    4 * (N : ℝ) ^ 4 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 10)) ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) := by
  have cast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big : ∀ a : ℝ, 0 < a → ∀ c : ℝ, ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ a := fun a ha c =>
    ((tendsto_rpow_atTop ha).comp cast).eventually_ge_atTop c
  have small : ∀ᶠ N : ℕ in atTop, Real.log N ≤ 1 / 10 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 20) (by norm_num)).def (show (0 : ℝ) < 1 / 10 by norm_num)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun N h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  filter_upwards [eventually_ge_atTop 10000000000, big (11 / 20) (by norm_num) 20, big (1 / 20) (by norm_num) 2, small]
    with N h1 h2 h3 h4
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have pow : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := fun a b => (Real.rpow_add hN0 a b).symm
  refine ⟨h1, h2, ?_, ?_⟩
  · have e : (N : ℝ) ^ ((3 : ℝ) / 5) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((11 : ℝ) / 20) := by
      rw [pow]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN0.le _)
  · have e : (N : ℝ) ^ ((1 : ℝ) / 10) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [pow]; norm_num
    set y := (N : ℝ) ^ ((1 : ℝ) / 20) with hy
    have c : 4 * (N : ℝ) ^ 4 ≤ Real.exp (5 * Real.log N) := by
      have : Real.exp (5 * Real.log N) = (N : ℝ) ^ 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
      rw [this, pow_succ (N : ℝ) 4, mul_comm ((N : ℝ) ^ 4)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine (mul_le_mul_of_nonneg_right c (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, e]
    have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ y by linarith)
    linarith

/-- **Lemma 5.** Under `Q`, regularity holds during the first `N / 1000` rounds with overwhelming probability. -/
theorem lemma5 : ∀ᶠ N : ℕ in atTop, Even N →
    (qKern N).pr (N / 1000) (fun h => ∃ t ≤ N / 1000, ¬ Reg (hostGraph (h.take t)) N t ((N : ℝ) ^ ((3 : ℝ) / 5))) ≤
      Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) := by
  refine large_enough.mono fun N hN hev => ?_
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hN
  set T := N / 1000 with hT
  have s : Sizes N T := ⟨h1, by omega⟩
  have hNr : (10000000000 : ℝ) ≤ N := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have htN : 1000 * (T : ℝ) ≤ N := by exact_mod_cast s.small
  set x := (N : ℝ) ^ ((11 : ℝ) / 20) with hx
  set R := (N : ℝ) ^ ((3 : ℝ) / 5) with hR
  set D := 2 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 10)) with hD
  have D0 : 0 ≤ D := by positivity
  have x2 : x ^ 2 = N * (N : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN0]; norm_num
  have tail : ∀ t : ℕ, 1 ≤ t → t ≤ T → 2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) ≤ D := by
    intro t t1 tT
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have tr : (1 : ℝ) ≤ t := by exact_mod_cast t1
    have tr' : (t : ℝ) ≤ T := by exact_mod_cast tT
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), x2, mul_comm (N : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have e2 : ∀ (p : Fin N × Fin N), p.1 ≠ p.2 → ∀ t ≤ T,
      (qKern N).pr t (fun h => x + 1 < |z2 p.1 p.2 h|) ≤ D := by
    intro p hp t tT
    rcases Nat.eq_zero_or_pos t with rfl | t1
    · have : (qKern N).pr 0 (fun h => x + 1 < |z2 p.1 p.2 h|) = 0 := by
        unfold Kern.pr
        rw [Kern.E_zero, if_neg]
        dsimp only
        have : z2 p.1 p.2 ([] : List (Perm (Fin N))) = 0 := by simp [z2, c2_nil]
        rw [this, abs_zero, not_lt]; linarith
      rw [this]; exact D0
    · exact (pairs_tail s hev hp (by linarith) t tT).trans (tail t t1 tT)
  have e3 : ∀ (p : Fin N × Fin N × Fin N), p.1 ≠ p.2.1 → p.1 ≠ p.2.2 → p.2.1 ≠ p.2.2 → ∀ t ≤ T,
      (qKern N).pr t (fun h => (∀ r < t, PairsGood x (h.take r)) ∧ x + x < |z3 p.1 p.2.1 p.2.2 h|) ≤ D := by
    intro p a b c t tT
    rcases Nat.eq_zero_or_pos t with rfl | t1
    · have : (qKern N).pr 0 (fun h => (∀ r < 0, PairsGood x (h.take r)) ∧ x + x < |z3 p.1 p.2.1 p.2.2 h|) = 0 := by
        unfold Kern.pr
        rw [Kern.E_zero, if_neg]
        dsimp only
        have : z3 p.1 p.2.1 p.2.2 ([] : List (Perm (Fin N))) = 0 := by simp [z3, c3_nil]
        rw [this, abs_zero, not_and, not_lt]; intro _; linarith
      rw [this]; exact D0
    · exact (triples_tail s hev a b c h2 t tT).trans (tail t t1 tT)
  set P2 := (range (T + 1) ×ˢ (univ : Finset (Fin N × Fin N))).filter fun i => i.2.1 ≠ i.2.2 with hP2
  set P3 := (range (T + 1) ×ˢ (univ : Finset (Fin N × Fin N × Fin N))).filter
    fun i => i.2.1 ≠ i.2.2.1 ∧ i.2.1 ≠ i.2.2.2 ∧ i.2.2.1 ≠ i.2.2.2 with hP3
  have split : (qKern N).pr T (fun h => ∃ t ≤ T, ¬ Reg (hostGraph (h.take t)) N t R) ≤
      ∑ i ∈ P2.disjSum P3, (qKern N).pr T (Sum.elim
        (fun i h => x + 1 < |z2 i.2.1 i.2.2 (h.take i.1)|)
        (fun i h => (∀ r < i.1, PairsGood x ((h.take i.1).take r)) ∧
          x + x < |z3 i.2.1 i.2.2.1 i.2.2.2 (h.take i.1)|) i) := by
    refine pr_exists_le (qKern N) _ T _ _ fun h hl ⟨t, tT, bad⟩ => ?_
    have pairs : ∀ r ≤ T, ¬ PairsGood x (h.take r) → ∃ i ∈ P2.disjSum P3, Sum.elim
        (fun i h => x + 1 < |z2 i.2.1 i.2.2 (h.take i.1)|)
        (fun i h => (∀ r < i.1, PairsGood x ((h.take i.1).take r)) ∧
          x + x < |z3 i.2.1 i.2.2.1 i.2.2.2 (h.take i.1)|) i h := by
      intro r rT nb
      unfold PairsGood at nb
      push Not at nb
      obtain ⟨u, v, uv, big⟩ := nb
      refine ⟨Sum.inl (r, u, v), inl_mem_disjSum.2 (mem_filter.2 ⟨mem_product.2
        ⟨mem_range.2 (by omega), mem_univ _⟩, uv⟩), big⟩
    by_cases good : ∀ r ≤ t, PairsGood x (h.take r)
    swap
    · push Not at good
      obtain ⟨r, rt, nb⟩ := good
      exact pairs r (rt.trans tT) nb
    have len : (h.take t).length = t := by rw [List.length_take]; omega
    have two : ∀ u v : Fin N, u ≠ v →
        |((fN (hostGraph (h.take t)) u ∩ fN (hostGraph (h.take t)) v).card : ℝ) - (t : ℝ) ^ 2 / N| ≤ R := by
      intro u v uv
      have q := good t le_rfl u v uv
      unfold z2 c2 at q
      rw [len] at q
      exact q.trans (by linarith)
    have three : ∃ u v w : Fin N, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ R < |z3 u v w (h.take t)| := by
      by_contra none
      refine bad ⟨two, fun u v w uv uw vw => ?_⟩
      by_contra c
      refine none ⟨u, v, w, uv, uw, vw, ?_⟩
      unfold z3 c3
      rw [len]
      exact not_le.1 c
    obtain ⟨u, v, w, uv, uw, vw, big⟩ := three
    refine ⟨Sum.inr (t, u, v, w), inr_mem_disjSum.2 (mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 (by omega), mem_univ _⟩, uv, uw, vw⟩), ?_, ?_⟩
    · intro r hr
      rw [List.take_take, min_eq_left hr.le]
      exact good r hr.le
    · exact lt_of_le_of_lt (by linarith) big
  refine split.trans ?_
  have each : ∀ i ∈ P2.disjSum P3, (qKern N).pr T (Sum.elim
      (fun i h => x + 1 < |z2 i.2.1 i.2.2 (h.take i.1)|)
      (fun i h => (∀ r < i.1, PairsGood x ((h.take i.1).take r)) ∧
        x + x < |z3 i.2.1 i.2.2.1 i.2.2.2 (h.take i.1)|) i) ≤ D := by
    rintro (⟨t, u, v⟩ | ⟨t, u, v, w⟩) hi
    · obtain ⟨hm, uv⟩ := mem_filter.1 (inl_mem_disjSum.1 hi)
      have tT : t ≤ T := by have := mem_range.1 (mem_product.1 hm).1; simp only at this; omega
      simp only [Sum.elim_inl]
      rw [pr_take (qKern N) tT (fun h => x + 1 < |z2 u v h|)]
      exact e2 (u, v) uv t tT
    · obtain ⟨hm, uv, uw, vw⟩ := mem_filter.1 (inr_mem_disjSum.1 hi)
      have tT : t ≤ T := by have := mem_range.1 (mem_product.1 hm).1; simp only at this; omega
      simp only [Sum.elim_inr]
      rw [pr_take (qKern N) tT (fun h => (∀ r < t, PairsGood x (h.take r)) ∧ x + x < |z3 u v w h|)]
      exact e3 (u, v, w) uv uw vw t tT
  refine (sum_le_card_nsmul _ _ D each).trans ?_
  rw [nsmul_eq_mul]
  have count : (P2.disjSum P3).card ≤ 2 * N ^ 4 := by
    rw [card_disjSum]
    have c2' : P2.card ≤ (T + 1) * (N * N) := (card_filter_le _ _).trans (by simp)
    have c3' : P3.card ≤ (T + 1) * (N * (N * N)) := (card_filter_le _ _).trans (by simp)
    have T1 : 2 * (T + 1) ≤ N := by omega
    have N1 : 1 ≤ N := by omega
    have a : (T + 1) * (N * N) ≤ N * (N * (N * N)) :=
      Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ N1)
    have b : (T + 1) * (N * (N * N)) ≤ N * (N * (N * N)) := Nat.mul_le_mul_right _ (by omega)
    have e : 2 * N ^ 4 = N * (N * (N * N)) + N * (N * (N * N)) := by ring
    omega
  have : ((P2.disjSum P3).card : ℝ) ≤ 2 * (N : ℝ) ^ 4 := by exact_mod_cast count
  refine (mul_le_mul_of_nonneg_right this D0).trans (le_trans (le_of_eq ?_) h4)
  rw [hD]; ring

end Schedules
