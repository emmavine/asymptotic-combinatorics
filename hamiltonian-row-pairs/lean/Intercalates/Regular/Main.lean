module

public import Intercalates.Regular.Base

@[expose] public section

/-!
# Under `Q`, regularity holds during the first `n / 1000` rows (`StepRegular`)

`z₂ = c₂ - t²/n` and `z₃ = c₃ - t³/n²` satisfy linear recursions with an error `O(1/n)`, respectively `O(x/n)` as long as
the double codegrees are within `x` of their mean; `x = n^(11/20)`.
-/

namespace Intercalates.Regular

open Finset Equiv Filter
open Schedules (Kern prod_inv_bounds pr_exists_le pr_take large_enough)

variable {n : ℕ}

/-- What is used about `n`: its size and lemma 1. -/
structure Ok (n T : ℕ) (K : ℝ) : Prop where
  large : 1000 ≤ n
  small : 1000 * T ≤ n
  pos : 0 ≤ K
  edge : ∀ h : List (Perm (Fin n)), Rect h → h.length ≤ T →
    ∀ e ∈ edges (hostG h), |((n : ℝ) - h.length) * PrS (hostG h) {e} - 1| ≤ K / n

theorem Ok.facts {T : ℕ} {K : ℝ} (w : Ok n T K) : (1000 : ℝ) ≤ n ∧ 1000 * (T : ℝ) ≤ n ∧ (0 : ℝ) < n := by
  have h1 : (1000 : ℝ) ≤ n := by exact_mod_cast w.large
  exact ⟨h1, by exact_mod_cast w.small, by linarith⟩

theorem card_sdiff_c2 {h : List (Perm (Fin n))} (hh : Rect h) (u v : Fin n) :
    ((fC (hostG h) v \ fC (hostG h) u).card : ℝ) = h.length - c2 h u v := by
  have e := card_sdiff_add_card_inter (fC (hostG h) v) (fC (hostG h) u)
  rw [(isHost_of_rect hh).col, inter_comm] at e
  have : ((fC (hostG h) v \ fC (hostG h) u).card : ℝ) + c2 h u v = h.length := by exact_mod_cast e
  linarith

theorem card_sdiff_c3 (h : List (Perm (Fin n))) (u v w : Fin n) :
    (((fC (hostG h) v ∩ fC (hostG h) w) \ fC (hostG h) u).card : ℝ) = c2 h v w - c3 h u v w := by
  have e := card_sdiff_add_card_inter (fC (hostG h) v ∩ fC (hostG h) w) (fC (hostG h) u)
  have t3 : fC (hostG h) v ∩ fC (hostG h) w ∩ fC (hostG h) u =
      fC (hostG h) u ∩ fC (hostG h) v ∩ fC (hostG h) w := by rw [inter_comm, inter_assoc]
  rw [t3] at e
  have : (((fC (hostG h) v ∩ fC (hostG h) w) \ fC (hostG h) u).card : ℝ) + c3 h u v w = c2 h v w := by exact_mod_cast e
  linarith

/-! ## The two recursions -/

/-- `z₂ = c₂ - t²/n`. -/
noncomputable def z2 (u v : Fin n) (h : List (Perm (Fin n))) : ℝ := c2 h u v - (h.length : ℝ) ^ 2 / n

noncomputable def z3 (u v w : Fin n) (h : List (Perm (Fin n))) : ℝ := c3 h u v w - (h.length : ℝ) ^ 3 / (n : ℝ) ^ 2

theorem c2_nil (u v : Fin n) : c2 ([] : List (Perm (Fin n))) u v = 0 := by
  unfold c2
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨σ, hσ, -⟩ := not_hostG.1 (mem_fC.1 (mem_inter.1 hw).1)
  simp at hσ

theorem c3_nil (u v w : Fin n) : c3 ([] : List (Perm (Fin n))) u v w = 0 := by
  have := c2_nil u v
  unfold c2 at this
  unfold c3
  rw [card_eq_zero] at this ⊢
  rw [this, empty_inter]

/-- The products `∏ (1 - k / j)⁻¹` stay between `1` and `1.1`. -/
theorem lam_bounds {T : ℕ} {K : ℝ} (s : Ok n T K) (k : ℝ) (hk0 : 0 ≤ k) (hk : k ≤ 3) :
    (∀ t < T, 0 ≤ k / ((n : ℝ) - t) ∧ k / ((n : ℝ) - t) ≤ 1 / 2) ∧
      (∀ t ≤ T, 1 ≤ ∏ r ∈ range t, (1 - k / ((n : ℝ) - r))⁻¹ ∧
        ∏ r ∈ range t, (1 - k / ((n : ℝ) - r))⁻¹ ≤ 11 / 10) := by
  obtain ⟨hN, htN, hN0⟩ := s.facts
  have each : ∀ t < T, 0 ≤ k / ((n : ℝ) - t) ∧ k / ((n : ℝ) - t) ≤ 4 / n := by
    intro t ht
    have : (t : ℝ) ≤ T := by exact_mod_cast ht.le
    have j0 : (0 : ℝ) < (n : ℝ) - t := by linarith
    refine ⟨div_nonneg hk0 j0.le, ?_⟩
    rw [div_le_div_iff₀ j0 hN0]
    have := mul_le_mul_of_nonneg_right hk hN0.le
    linarith
  have h1 : ∀ t < T, 0 ≤ k / ((n : ℝ) - t) ∧ k / ((n : ℝ) - t) ≤ 1 / 2 := fun t ht =>
    ⟨(each t ht).1, (each t ht).2.trans (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith)⟩
  refine ⟨h1, fun t ht => ?_⟩
  have sum : ∑ r ∈ range T, k / ((n : ℝ) - r) ≤ 4 / 1000 := by
    refine (sum_le_card_nsmul _ _ (4 / (n : ℝ)) fun r hr => (each r (mem_range.1 hr)).2).trans ?_
    rw [card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ hN0 (by norm_num)]
    linarith
  obtain ⟨a, b⟩ := prod_inv_bounds (lam := fun r => k / ((n : ℝ) - r)) h1 sum t ht
  refine ⟨a, b.trans ?_⟩
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem pairs_tail {T : ℕ} {K : ℝ} (s : Ok n T K) {u v : Fin n} (huv : u ≠ v) {x : ℝ} (hx : 0 ≤ x)
    (t : ℕ) (ht : t ≤ T) :
    (qKern n).pr t (fun h => x + (2 * K + 1) < |z2 u v h|) ≤
      2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) := by
  classical
  obtain ⟨hN, htN, hN0⟩ := s.facts
  have K0 := s.pos
  obtain ⟨l1, l2⟩ := lam_bounds s 2 (by norm_num) (by norm_num)
  have main := stopped_azuma (T := T) (by have := s.small; have := s.large; omega) (z2 u v)
    (fun t => 2 / ((n : ℝ) - t)) (fun _ => True) 4 ((2 * K + 1) / n) x (11 / 10)
    (by norm_num) (by positivity) hx l1 (fun t ht => (l2 t ht).2) (fun t ht => (l2 t ht).1)
    (by simp [z2, c2_nil]) (fun h hh hl a ha => ?_) (fun h hh hl _ => ?_) t ht
  · refine le_trans ?_ main
    unfold Kern.pr
    refine (qKern n).E_mono fun h hl => ?_
    by_cases q : x + (2 * K + 1) < |z2 u v h|
    swap
    · rw [if_neg q]; split_ifs <;> norm_num
    rw [if_pos q, if_pos]
    refine ⟨fun _ _ => trivial, lt_of_le_of_lt (add_le_add le_rfl ?_) q⟩
    have : (t : ℝ) ≤ T := by exact_mod_cast ht
    rw [mul_div_assoc', div_le_iff₀ hN0, mul_comm (2 * K + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hl' : (h.length : ℝ) + 1 ≤ T := by exact_mod_cast hl
    have e : z2 u v (h ++ [a]) - z2 u v h = (if a u ∈ fC (hostG h) v then 1 else 0) +
        (if a v ∈ fC (hostG h) u then 1 else 0) - (2 * (h.length : ℝ) + 1) / n := by
      unfold z2
      rw [c2_snoc ha huv, List.length_append, List.length_singleton]
      push_cast; ring
    have q0 : 0 ≤ (2 * (h.length : ℝ) + 1) / n := by positivity
    have q1 : (2 * (h.length : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hN0]; have : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _; linarith
    rw [e, abs_le]
    constructor <;> split_ifs <;> linarith
  · have hl' : (h.length : ℝ) ≤ T := by exact_mod_cast hl.le
    set j := (n : ℝ) - h.length with hj
    have j0 : 0 < j := by rw [hj]; linarith
    have ne := nextSet_nonempty hh (by have := s.small; have := s.large; omega)
    have mean : (qKern n).mean (fun a => z2 u v (h ++ [a])) h = c2 h u v +
        (qKern n).mean (fun a => if a u ∈ fC (hostG h) v then (1 : ℝ) else 0) h +
        (qKern n).mean (fun a => if a v ∈ fC (hostG h) u then (1 : ℝ) else 0) h -
        ((h.length : ℝ) + 1) ^ 2 / n := by
      rw [mean_congr_next ne (g := fun a => (c2 h u v : ℝ) +
        (if a u ∈ fC (hostG h) v then (1 : ℝ) else 0) +
        (if a v ∈ fC (hostG h) u then (1 : ℝ) else 0) - ((h.length : ℝ) + 1) ^ 2 / n) (fun a ha => by
          unfold z2
          rw [c2_snoc ha huv, List.length_append, List.length_singleton]
          push_cast; ring)]
      rw [Kern.mean_sub, Kern.mean_add, Kern.mean_add, Kern.mean_const, Kern.mean_const]
    have H := isHost_of_rect hh
    have sm : 1000 * h.length ≤ n := by have := s.small; omega
    have n0 : 0 < n := by have := s.large; omega
    have m1 := abs_mean_mem_sub_le hh K0 sm n0 (s.edge h hh hl.le) u (fC (hostG h) v) (H.col v).le
    have m2 := abs_mean_mem_sub_le hh K0 sm n0 (s.edge h hh hl.le) v (fC (hostG h) u) (H.col u).le
    rw [card_sdiff_c2 hh, ← hj] at m1 m2
    have sym : c2 h v u = c2 h u v := by unfold c2; rw [inter_comm]
    rw [sym] at m2
    set p1 := (qKern n).mean (fun a => if a u ∈ fC (hostG h) v then (1 : ℝ) else 0) h with hp1
    set p2 := (qKern n).mean (fun a => if a v ∈ fC (hostG h) u then (1 : ℝ) else 0) h with hp2
    set c := (c2 h u v : ℝ) with hc
    set r := (h.length : ℝ) with hr
    have key : (qKern n).mean (fun a => z2 u v (h ++ [a])) h - (1 - 2 / j) * z2 u v h =
        (p1 - (r - c) / j) + (p2 - (r - c) / j) - 1 / n := by
      have er : (n : ℝ) = j + r := by rw [hj]; ring
      rw [mean]
      unfold z2
      rw [← hc, ← hr, er]
      have := j0.ne'
      have : j + r ≠ 0 := by rw [← er]; exact hN0.ne'
      field_simp
      ring
    rw [key]
    have z : (0 : ℝ) ≤ 1 / n := by positivity
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add m1 m2))
      (le_of_eq (abs_of_nonneg z))).trans (le_of_eq ?_))
    ring

/-- All double codegrees are within `y` of `t²/n`. -/
def PairsGood (y : ℝ) (h : List (Perm (Fin n))) : Prop := ∀ u v : Fin n, u ≠ v → |z2 u v h| ≤ y

set_option maxHeartbeats 1600000 in
-- one long chain of explicit estimates, as in the model
theorem triples_tail {T : ℕ} {K : ℝ} (s : Ok n T K) {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) {x : ℝ} (hx : 20 * K + 20 ≤ x) (t : ℕ) (ht : t ≤ T) :
    (qKern n).pr t (fun h => (∀ r < t, PairsGood (x + (2 * K + 1)) (h.take r)) ∧ x + x < |z3 u v w h|) ≤
      2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) := by
  classical
  obtain ⟨hN, htN, hN0⟩ := s.facts
  have K0 := s.pos
  obtain ⟨l1, l2⟩ := lam_bounds s 3 (by norm_num) (by norm_num)
  have x0 : 0 ≤ x := by linarith
  have main := stopped_azuma (T := T) (by have := s.small; have := s.large; omega) (z3 u v w)
    (fun t => 3 / ((n : ℝ) - t)) (PairsGood (x + (2 * K + 1))) 4 (4 * x / n) x (11 / 10)
    (by norm_num) (by positivity) x0 l1 (fun t ht => (l2 t ht).2) (fun t ht => (l2 t ht).1)
    (by simp [z3, c3_nil]) (fun h hh hl a ha => ?_) (fun h hh hl good => ?_) t ht
  · refine le_trans ?_ main
    unfold Kern.pr
    refine (qKern n).E_mono fun h hl => ?_
    by_cases q : (∀ r < t, PairsGood (x + (2 * K + 1)) (h.take r)) ∧ x + x < |z3 u v w h|
    swap
    · rw [if_neg q]; split_ifs <;> norm_num
    rw [if_pos q, if_pos]
    refine ⟨q.1, lt_of_le_of_lt (add_le_add le_rfl ?_) q.2⟩
    have : (t : ℝ) ≤ T := by exact_mod_cast ht
    rw [mul_div_assoc', div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right (show 11 / 10 * (t : ℝ) * 4 ≤ n by linarith) x0
    linarith
  · have hl' : (h.length : ℝ) + 1 ≤ T := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    have e : z3 u v w (h ++ [a]) - z3 u v w h =
        (if a u ∈ fC (hostG h) v ∩ fC (hostG h) w then 1 else 0) +
        (if a v ∈ fC (hostG h) u ∩ fC (hostG h) w then 1 else 0) +
        (if a w ∈ fC (hostG h) u ∩ fC (hostG h) v then 1 else 0) -
          (3 * (h.length : ℝ) ^ 2 + 3 * h.length + 1) / (n : ℝ) ^ 2 := by
      unfold z3
      rw [c3_snoc ha huv huw hvw, List.length_append, List.length_singleton]
      push_cast; ring
    have q0 : 0 ≤ (3 * (h.length : ℝ) ^ 2 + 3 * h.length + 1) / (n : ℝ) ^ 2 := by positivity
    have q1 : (3 * (h.length : ℝ) ^ 2 + 3 * h.length + 1) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have a : 1000 * ((h.length : ℝ) + 1) ≤ n := by linarith
      have := mul_le_mul a a (by positivity) hN0.le
      nlinarith
    rw [e, abs_le]
    constructor <;> split_ifs <;> linarith
  · have hl' : (h.length : ℝ) ≤ T := by exact_mod_cast hl.le
    have h0 : (0 : ℝ) ≤ h.length := Nat.cast_nonneg _
    set j := (n : ℝ) - h.length with hj
    have j0 : 0 < j := by rw [hj]; linarith
    have jN : 999 / 1000 * (n : ℝ) ≤ j := by rw [hj]; linarith
    have ne := nextSet_nonempty hh (by have := s.small; have := s.large; omega)
    set Su := fC (hostG h) v ∩ fC (hostG h) w with hSu
    set Sv := fC (hostG h) u ∩ fC (hostG h) w with hSv
    set Sw := fC (hostG h) u ∩ fC (hostG h) v with hSw
    have mean : (qKern n).mean (fun a => z3 u v w (h ++ [a])) h = c3 h u v w +
        (qKern n).mean (fun a => if a u ∈ Su then (1 : ℝ) else 0) h +
        (qKern n).mean (fun a => if a v ∈ Sv then (1 : ℝ) else 0) h +
        (qKern n).mean (fun a => if a w ∈ Sw then (1 : ℝ) else 0) h -
        ((h.length : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 := by
      rw [mean_congr_next ne (g := fun a => (c3 h u v w : ℝ) +
        (if a u ∈ Su then (1 : ℝ) else 0) + (if a v ∈ Sv then (1 : ℝ) else 0) +
        (if a w ∈ Sw then (1 : ℝ) else 0) - ((h.length : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) (fun a ha => by
          unfold z3
          rw [c3_snoc ha huv huw hvw, List.length_append, List.length_singleton]
          push_cast; ring)]
      rw [Kern.mean_sub, Kern.mean_add, Kern.mean_add, Kern.mean_add, Kern.mean_const, Kern.mean_const]
    have H := isHost_of_rect hh
    have sm : 1000 * h.length ≤ n := by have := s.small; omega
    have n0 : 0 < n := by have := s.large; omega
    have su : Su.card ≤ h.length := (card_le_card inter_subset_left).trans (H.col v).le
    have sv : Sv.card ≤ h.length := (card_le_card inter_subset_left).trans (H.col u).le
    have sw : Sw.card ≤ h.length := (card_le_card inter_subset_left).trans (H.col u).le
    have m1 := abs_mean_mem_sub_le hh K0 sm n0 (s.edge h hh hl.le) u Su su
    have m2 := abs_mean_mem_sub_le hh K0 sm n0 (s.edge h hh hl.le) v Sv sv
    have m3 := abs_mean_mem_sub_le hh K0 sm n0 (s.edge h hh hl.le) w Sw sw
    have s2 : c3 h v u w = c3 h u v w := by unfold c3; rw [inter_comm (fC (hostG h) v)]
    have s3 : c3 h w u v = c3 h u v w := by unfold c3; rw [inter_assoc, inter_comm]
    rw [hSu, card_sdiff_c3, ← hSu, ← hj] at m1
    rw [hSv, card_sdiff_c3, ← hSv, s2, ← hj] at m2
    rw [hSw, card_sdiff_c3, ← hSw, s3, ← hj] at m3
    set p1 := (qKern n).mean (fun a => if a u ∈ Su then (1 : ℝ) else 0) h with hp1
    set p2 := (qKern n).mean (fun a => if a v ∈ Sv then (1 : ℝ) else 0) h with hp2
    set p3 := (qKern n).mean (fun a => if a w ∈ Sw then (1 : ℝ) else 0) h with hp3
    have y1 := good v w hvw
    have y2 := good u w huw
    have y3 := good u v huv
    unfold z2 at y1 y2 y3
    set c := (c3 h u v w : ℝ) with hc
    set a1 := (c2 h v w : ℝ) with ha1
    set a2 := (c2 h u w : ℝ) with ha2
    set a3 := (c2 h u v : ℝ) with ha3
    set r := (h.length : ℝ) with hr
    set Y := (a1 - r ^ 2 / n) + (a2 - r ^ 2 / n) + (a3 - r ^ 2 / n) with hY
    have Yb : |Y| ≤ 3 * (x + (2 * K + 1)) := by
      refine (abs_add_le _ _).trans ?_
      have := (abs_add_le (a1 - r ^ 2 / n) (a2 - r ^ 2 / n)).trans (add_le_add y1 y2)
      linarith
    have key : (qKern n).mean (fun a => z3 u v w (h ++ [a])) h - (1 - 3 / j) * z3 u v w h =
        (p1 - (a1 - c) / j) + (p2 - (a2 - c) / j) + (p3 - (a3 - c) / j) + (Y / j - (3 * r + 1) / (n : ℝ) ^ 2) := by
      have er : (n : ℝ) = j + r := by rw [hj]; ring
      rw [mean]
      unfold z3
      rw [hY, ← hc, ← hr, er]
      have := j0.ne'
      have : j + r ≠ 0 := by rw [← er]; exact hN0.ne'
      field_simp
      ring
    rw [key]
    have b2 : 0 ≤ (3 * r + 1) / (n : ℝ) ^ 2 ∧ (3 * r + 1) / (n : ℝ) ^ 2 ≤ 1 / n := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (pow_pos hN0 2) hN0]
      have := mul_le_mul_of_nonneg_right (show 3 * r + 1 ≤ n by linarith) hN0.le
      nlinarith
    have b3 : |Y / j| ≤ 3 * (x + (2 * K + 1)) * (101 / 100) / n := by
      rw [abs_div, abs_of_pos j0, div_le_div_iff₀ j0 hN0]
      have h1 := mul_le_mul_of_nonneg_right Yb hN0.le
      have p0 : 0 ≤ x + (2 * K + 1) := by linarith
      have h2 := mul_le_mul_of_nonneg_left jN (show 0 ≤ 3 * (x + (2 * K + 1)) * (101 / 100) by positivity)
      nlinarith [mul_nonneg p0 hN0.le]
    have rest : |Y / j - (3 * r + 1) / (n : ℝ) ^ 2| ≤ 3 * (x + (2 * K + 1)) * (101 / 100) / n + 1 / n := by
      refine (abs_sub _ _).trans (add_le_add b3 ?_)
      rw [abs_of_nonneg b2.1]; exact b2.2
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add m1 m2)) m3)) rest).trans ?_)
    have e : K / n + K / n + K / n + (3 * (x + (2 * K + 1)) * (101 / 100) / n + 1 / n) =
        (3 * K + 3 * (x + (2 * K + 1)) * (101 / 100) + 1) / n := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hN0.le

/-! ## The union bound -/

/-- Regularity of the columns. -/
def ColReg (h : List (Perm (Fin n))) (t : ℕ) (R : ℝ) : Prop :=
  (∀ u v : Fin n, u ≠ v → |(c2 h u v : ℝ) - (t : ℝ) ^ 2 / n| ≤ R) ∧
    ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → |(c3 h u v w : ℝ) - (t : ℝ) ^ 3 / (n : ℝ) ^ 2| ≤ R

theorem reg_of_col {h : List (Perm (Fin n))} {t : ℕ} {R : ℝ} (h1 : ColReg h t R) (h2 : ColReg (tr h) t R) :
    Reg (hostG h) n t R := by
  refine ⟨h1.1, h1.2, fun u v uv => ?_, fun u v w uv uw vw => ?_⟩
  · rw [fS_eq, fS_eq]; exact h2.1 u v uv
  · rw [fS_eq, fS_eq, fS_eq]; exact h2.2 u v w uv uw vw

theorem col_tail {K : ℝ} (s : Ok n (n / 1000) K) {x R D : ℝ} (hx : 20 * K + 20 ≤ x) (hR : x + x ≤ R) (D0 : 0 ≤ D)
    (tail : ∀ t : ℕ, 1 ≤ t → t ≤ n / 1000 → 2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) ≤ D) :
    (qKern n).pr (n / 1000) (fun h => ∃ t ≤ n / 1000, ¬ColReg (h.take t) t R) ≤ (n : ℝ) ^ 4 * D := by
  classical
  have K0 := s.pos
  have x0 : 0 ≤ x := by linarith
  have large := s.large
  set T := n / 1000 with hT
  set y := x + (2 * K + 1) with hy
  have e2 : ∀ (p : Fin n × Fin n), p.1 ≠ p.2 → ∀ t ≤ T, (qKern n).pr t (fun h => y < |z2 p.1 p.2 h|) ≤ D := by
    intro p hp t tT
    rcases Nat.eq_zero_or_pos t with rfl | t1
    · have : (qKern n).pr 0 (fun h => y < |z2 p.1 p.2 h|) = 0 := by
        unfold Kern.pr
        rw [Kern.E_zero, if_neg]
        dsimp only
        have : z2 p.1 p.2 ([] : List (Perm (Fin n))) = 0 := by simp [z2, c2_nil]
        rw [this, abs_zero, not_lt]; linarith
      rw [this]; exact D0
    · exact (pairs_tail s hp x0 t tT).trans (tail t t1 tT)
  have e3 : ∀ (p : Fin n × Fin n × Fin n), p.1 ≠ p.2.1 → p.1 ≠ p.2.2 → p.2.1 ≠ p.2.2 → ∀ t ≤ T,
      (qKern n).pr t (fun h => (∀ r < t, PairsGood y (h.take r)) ∧ x + x < |z3 p.1 p.2.1 p.2.2 h|) ≤ D := by
    intro p a b c t tT
    rcases Nat.eq_zero_or_pos t with rfl | t1
    · have : (qKern n).pr 0 (fun h => (∀ r < 0, PairsGood y (h.take r)) ∧ x + x < |z3 p.1 p.2.1 p.2.2 h|) = 0 := by
        unfold Kern.pr
        rw [Kern.E_zero, if_neg]
        dsimp only
        have : z3 p.1 p.2.1 p.2.2 ([] : List (Perm (Fin n))) = 0 := by simp [z3, c3_nil]
        rw [this, abs_zero, not_and, not_lt]; intro _; linarith
      rw [this]; exact D0
    · exact (triples_tail s a b c hx t tT).trans (tail t t1 tT)
  set P2 := (range (T + 1) ×ˢ (univ : Finset (Fin n × Fin n))).filter fun i => i.2.1 ≠ i.2.2 with hP2
  set P3 := (range (T + 1) ×ˢ (univ : Finset (Fin n × Fin n × Fin n))).filter
    fun i => i.2.1 ≠ i.2.2.1 ∧ i.2.1 ≠ i.2.2.2 ∧ i.2.2.1 ≠ i.2.2.2 with hP3
  have split : (qKern n).pr T (fun h => ∃ t ≤ T, ¬ColReg (h.take t) t R) ≤
      ∑ i ∈ P2.disjSum P3, (qKern n).pr T (Sum.elim
        (fun i h => y < |z2 i.2.1 i.2.2 (h.take i.1)|)
        (fun i h => (∀ r < i.1, PairsGood y ((h.take i.1).take r)) ∧
          x + x < |z3 i.2.1 i.2.2.1 i.2.2.2 (h.take i.1)|) i) := by
    refine pr_exists_le (qKern n) _ T _ _ fun h hl ⟨t, tT, bad⟩ => ?_
    have pairs : ∀ r ≤ T, ¬PairsGood y (h.take r) → ∃ i ∈ P2.disjSum P3, Sum.elim
        (fun i h => y < |z2 i.2.1 i.2.2 (h.take i.1)|)
        (fun i h => (∀ r < i.1, PairsGood y ((h.take i.1).take r)) ∧
          x + x < |z3 i.2.1 i.2.2.1 i.2.2.2 (h.take i.1)|) i h := by
      intro r rT nb
      unfold PairsGood at nb
      push Not at nb
      obtain ⟨u, v, uv, big⟩ := nb
      refine ⟨Sum.inl (r, u, v), inl_mem_disjSum.2 (mem_filter.2 ⟨mem_product.2
        ⟨mem_range.2 (by omega), mem_univ _⟩, uv⟩), big⟩
    by_cases good : ∀ r ≤ t, PairsGood y (h.take r)
    swap
    · push Not at good
      obtain ⟨r, rt, nb⟩ := good
      exact pairs r (rt.trans tT) nb
    have len : (h.take t).length = t := by rw [List.length_take]; omega
    have two : ∀ u v : Fin n, u ≠ v → |(c2 (h.take t) u v : ℝ) - (t : ℝ) ^ 2 / n| ≤ R := by
      intro u v uv
      have q := good t le_rfl u v uv
      unfold z2 at q
      rw [len] at q
      exact q.trans (by linarith)
    have three : ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ R < |z3 u v w (h.take t)| := by
      by_contra none
      refine bad ⟨two, fun u v w uv uw vw => ?_⟩
      by_contra c
      refine none ⟨u, v, w, uv, uw, vw, ?_⟩
      unfold z3
      rw [len]
      exact not_le.1 c
    obtain ⟨u, v, w, uv, uw, vw, big⟩ := three
    refine ⟨Sum.inr (t, u, v, w), inr_mem_disjSum.2 (mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 (by omega), mem_univ _⟩, uv, uw, vw⟩), ?_, lt_of_le_of_lt hR big⟩
    intro r hr
    rw [List.take_take, min_eq_left hr.le]
    exact good r hr.le
  refine split.trans ?_
  have each : ∀ i ∈ P2.disjSum P3, (qKern n).pr T (Sum.elim
      (fun i h => y < |z2 i.2.1 i.2.2 (h.take i.1)|)
      (fun i h => (∀ r < i.1, PairsGood y ((h.take i.1).take r)) ∧
        x + x < |z3 i.2.1 i.2.2.1 i.2.2.2 (h.take i.1)|) i) ≤ D := by
    rintro (⟨t, u, v⟩ | ⟨t, u, v, w⟩) hi
    · obtain ⟨hm, uv⟩ := mem_filter.1 (inl_mem_disjSum.1 hi)
      have tT : t ≤ T := by have := mem_range.1 (mem_product.1 hm).1; simp only at this; omega
      simp only [Sum.elim_inl]
      rw [pr_take (qKern n) tT (fun h => y < |z2 u v h|)]
      exact e2 (u, v) uv t tT
    · obtain ⟨hm, uv, uw, vw⟩ := mem_filter.1 (inr_mem_disjSum.1 hi)
      have tT : t ≤ T := by have := mem_range.1 (mem_product.1 hm).1; simp only at this; omega
      simp only [Sum.elim_inr]
      rw [pr_take (qKern n) tT (fun h => (∀ r < t, PairsGood y (h.take r)) ∧ x + x < |z3 u v w h|)]
      exact e3 (u, v, w) uv uw vw t tT
  refine (sum_le_card_nsmul _ _ D each).trans ?_
  rw [nsmul_eq_mul]
  have count : (P2.disjSum P3).card ≤ n ^ 4 := by
    rw [card_disjSum]
    have c2' : P2.card ≤ (T + 1) * (n * n) := (card_filter_le _ _).trans (by simp)
    have c3' : P3.card ≤ (T + 1) * (n * (n * n)) := (card_filter_le _ _).trans (by simp)
    have a : (T + 1) * (n * n) ≤ (T + 1) * (n * (n * n)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have b : 2 * (T + 1) * (n * (n * n)) ≤ n * (n * (n * n)) := Nat.mul_le_mul_right _ (by omega)
    have e : n ^ 4 = n * (n * (n * n)) := by ring
    have e' : 2 * (T + 1) * (n * (n * n)) = (T + 1) * (n * (n * n)) + (T + 1) * (n * (n * n)) := by ring
    omega
  have : ((P2.disjSum P3).card : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast count
  exact mul_le_mul_of_nonneg_right this D0

/-- Proof of `StepRegular`. -/
theorem stepRegular : StepRegular := by
  rintro ⟨C, n₀, ep⟩
  set K := max C 0 with hK
  have lim : ∀ᶠ n : ℕ in atTop, 20 * K + 20 ≤ (n : ℝ) ^ ((11 : ℝ) / 20) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 11 / 20 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n₁, H⟩ := eventually_atTop.1 (large_enough.and lim)
  refine ⟨max n₀ n₁, fun n hn => ?_⟩
  classical
  obtain ⟨⟨h1, -, h3, h4⟩, h5⟩ := H n ((le_max_right _ _).trans hn)
  have hNr : (10000000000 : ℝ) ≤ n := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < n := by linarith
  have s : Ok n (n / 1000) K := by
    refine ⟨by omega, by omega, le_max_right _ _, fun h hh hl e he => ?_⟩
    exact (ep n ((le_max_left _ _).trans hn) (hostG h) h.length (isHost_of_rect hh) (by omega) e he).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hN0.le)
  set T := n / 1000 with hT
  have htN : 1000 * (T : ℝ) ≤ n := by exact_mod_cast s.small
  set x := (n : ℝ) ^ ((11 : ℝ) / 20) with hx
  set D := 2 * Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 10)) with hD
  have D0 : 0 ≤ D := by positivity
  have x2 : x ^ 2 = n * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hN0]; norm_num
  have tail : ∀ t : ℕ, 1 ≤ t → t ≤ T → 2 * Real.exp (-x ^ 2 / (2 * t * (2 * (11 / 10) * 4) ^ 2)) ≤ D := by
    intro t t1 tT
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have tr : (1 : ℝ) ≤ t := by exact_mod_cast t1
    have tr' : (t : ℝ) ≤ T := by exact_mod_cast tT
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), x2, mul_comm (n : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have col := col_tail s h5 (show x + x ≤ Rn n by unfold Rn; linarith) D0 tail
  have sym : (qKern n).pr T (fun h => ∃ t ≤ T, ¬ColReg (tr (h.take t)) t (Rn n)) ≤ (n : ℝ) ^ 4 * D := by
    refine le_trans (le_of_eq ?_) col
    rw [← pr_tr T fun h => ∃ t ≤ T, ¬ColReg (h.take t) t (Rn n)]
    simp only [tr_take]
  have split : (qKern n).pr T (fun h => ∃ t ≤ T, ¬Reg (hostG (h.take t)) n t (Rn n)) ≤
      ∑ i : Bool, (qKern n).pr T (if i then fun h => ∃ t ≤ T, ¬ColReg (h.take t) t (Rn n)
        else fun h => ∃ t ≤ T, ¬ColReg (tr (h.take t)) t (Rn n)) := by
    have := pr_exists_le (qKern n) (univ : Finset Bool) T
      (fun i => if i then fun h => ∃ t ≤ T, ¬ColReg (h.take t) t (Rn n)
        else fun h => ∃ t ≤ T, ¬ColReg (tr (h.take t)) t (Rn n))
      (fun h => ∃ t ≤ T, ¬Reg (hostG (h.take t)) n t (Rn n)) fun h _ ⟨t, tT, bad⟩ => ?_
    · exact this
    · by_cases q : ColReg (h.take t) t (Rn n)
      · exact ⟨false, mem_univ _, by simpa using ⟨t, tT, fun q' => bad (reg_of_col q q')⟩⟩
      · exact ⟨true, mem_univ _, by simpa using ⟨t, tT, q⟩⟩
  refine split.trans ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  refine (add_le_add col sym).trans (le_trans (le_of_eq ?_) h4)
  rw [hD]; ring

end Intercalates.Regular
