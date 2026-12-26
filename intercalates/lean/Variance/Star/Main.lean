module

public import Variance.Star.Count
public import Discrepancy.Weights

@[expose] public section

/-!
# `StarTail` (proposition 7)

If the entries with more than `w = n^η` petals have `u` petals in all, then every set `H` of fewer than `(u/2)^(2/3)`
entries leaves a heavy entry with `q = ⌈w/2⌉` petals outside `H` (Loomis-Whitney). Hence at least `(q!)^r` extraction
sequences, `r = ⌈(u/2)^(2/3) / (4q)⌉`, whose mean number is at most `(4 n² 63^q)^r`.
-/

namespace Variance.Star

open Finset Equiv Intercalates Filter
open Schedules (Kern)

variable {n T : ℕ} {D : Finset (Fin n)} {H R : Finset (Ent n)}

/-- The petals of `e` inside `R`. -/
def inR (T : ℕ) (D : Finset (Fin n)) (R : Finset (Ent n)) (e : Ent n) : Finset (Ent n) :=
  (Un T D).filter fun x => Vld e x ∧ pet e x ⊆ R

theorem petals_eq {h : List (Perm (Fin n))} (hl : h.length = T) {k : ℕ} (hk : k < T) {c : Fin n} (hc : c ∈ D) :
    petals D h k c = (inR T D (gr T D h) (k, c, row h k c)).card := by
  unfold petals inR
  refine card_bij' (fun p _ => (p.1, p.2, row h k p.2)) (fun x _ => (x.1, x.2.1)) (fun p hp => ?_) (fun x hx => ?_)
    (fun p _ => rfl) (fun x hx => ?_)
  · obtain ⟨m, q1, q2, q3, q4⟩ := mem_filter.1 hp
    obtain ⟨m1, m2⟩ := mem_product.1 m
    rw [mem_range, hl] at m1
    refine mem_filter.2 ⟨mem_Un.2 ⟨m1, m2⟩, ⟨q1, q2, fun e => q2 ((row h k).injective e)⟩, ?_⟩
    exact pet_subset.2 ⟨mem_gr.2 ⟨⟨hk, m2⟩, rfl⟩, mem_gr.2 ⟨⟨m1, hc⟩, q3.symm⟩, mem_gr.2 ⟨⟨m1, m2⟩, q4.symm⟩⟩
  · obtain ⟨m, v, s⟩ := mem_filter.1 hx
    obtain ⟨m1, m2⟩ := mem_Un.1 m
    obtain ⟨s1, s2, s3⟩ := pet_subset.1 s
    have r1 : row h k x.2.1 = x.2.2 := (mem_gr.1 s1).2
    have r2 : row h x.1 c = x.2.2 := (mem_gr.1 s2).2
    have r3 : row h x.1 x.2.1 = row h k c := (mem_gr.1 s3).2
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (hl ▸ m1), m2⟩, v.1, v.2.1, r1.trans r2.symm, r3.symm⟩
  · obtain ⟨-, -, s⟩ := mem_filter.1 hx
    have r1 : row h k x.2.1 = x.2.2 := (mem_gr.1 (pet_subset.1 s).1).2
    exact Prod.ext rfl (Prod.ext rfl r1)

/-- The excess as a sum over the entries. -/
theorem sum_exc_eq {h : List (Perm (Fin n))} (hl : h.length = T) (w : ℝ) : ∑ k ∈ range T, excRow w D h k =
    ∑ e ∈ gr T D h, if w < (inR T D (gr T D h) e).card then ((inR T D (gr T D h) e).card : ℝ) else 0 := by
  unfold excRow
  rw [← sum_product (s := range T) (t := D) (f := fun p => if w < petals D h p.1 p.2 then (petals D h p.1 p.2 : ℝ) else 0)]
  refine sum_nbij' (fun p => (p.1, p.2, row h p.1 p.2)) (fun x => (x.1, x.2.1)) (fun p hp => ?_) (fun x hx => ?_)
    (fun p _ => rfl) (fun x hx => ?_) (fun p hp => ?_)
  · obtain ⟨m1, m2⟩ := mem_product.1 hp
    exact mem_gr.2 ⟨⟨mem_range.1 m1, m2⟩, rfl⟩
  · obtain ⟨⟨m1, m2⟩, -⟩ := mem_gr.1 hx
    exact mem_product.2 ⟨mem_range.2 m1, m2⟩
  · exact Prod.ext rfl (Prod.ext rfl (mem_gr.1 hx).2)
  · obtain ⟨m1, m2⟩ := mem_product.1 hp
    rw [petals_eq hl (mem_range.1 m1) m2]

/-- **Every small set leaves a star outside.** -/
theorem star_exists (L : Lat T D R) {w u : ℝ} (w0 : 0 < w) (u0 : 0 < u)
    (hu : u ≤ ∑ e ∈ R, if w < (inR T D R e).card then ((inR T D R e).card : ℝ) else 0) :
    ∀ H ⊆ R, (H.card : ℝ) < (u / 2) ^ (2 / 3 : ℝ) → ∃ e ∈ R, ∃ P ⊆ Un T D, ⌈w / 2⌉₊ ≤ P.card ∧
      ∀ x ∈ P, Vld e x ∧ pet e x ⊆ R ∧ ¬pet e x ⊆ H := by
  intro H HR small
  by_contra none
  push Not at none
  set P : Finset (Ent n × Ent n) := (R ×ˢ Un T D).filter fun p => pet p.1 p.2 ⊆ H with hP
  have cP : (P.card : ℝ) = ∑ e ∈ R, (((Un T D).filter fun x => pet e x ⊆ H).card : ℝ) := by
    rw [hP, card_filter, sum_product]
    push_cast
    exact sum_congr rfl fun e _ => by rw [card_filter]; push_cast; rfl
  have each : ∀ e ∈ R, (if w < (inR T D R e).card then ((inR T D R e).card : ℝ) else 0) ≤
      2 * (((Un T D).filter fun x => pet e x ⊆ H).card : ℝ) := by
    intro e he
    split_ifs with hw
    swap
    · positivity
    set O := (inR T D R e).filter fun x => ¬pet e x ⊆ H with hO
    have few : O.card < ⌈w / 2⌉₊ := by
      by_contra c
      obtain ⟨x, hx, bad⟩ := none e he O (fun x hx => (mem_filter.1 (mem_filter.1 hx).1).1) (not_lt.1 c)
      obtain ⟨m, nH⟩ := mem_filter.1 hx
      obtain ⟨-, v, s⟩ := mem_filter.1 m
      exact nH (bad v s)
    have few' : (O.card : ℝ) < w / 2 := Nat.lt_ceil.1 few
    have split := card_filter_add_card_filter_not (s := inR T D R e) (fun x => pet e x ⊆ H)
    have sub : ((inR T D R e).filter fun x => pet e x ⊆ H).card ≤ ((Un T D).filter fun x => pet e x ⊆ H).card :=
      card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hx).1).1, (mem_filter.1 hx).2⟩
    have split' : (((inR T D R e).filter fun x => pet e x ⊆ H).card : ℝ) + O.card = (inR T D R e).card := by
      exact_mod_cast split
    have sub' : (((inR T D R e).filter fun x => pet e x ⊆ H).card : ℝ) ≤ ((Un T D).filter fun x => pet e x ⊆ H).card := by
      exact_mod_cast sub
    linarith
  have up : u ≤ 2 * P.card := by
    rw [cP, mul_sum]; exact hu.trans (sum_le_sum each)
  have lw : ((P.card : ℝ)) ^ 2 ≤ (H.card : ℝ) ^ 3 := by
    exact_mod_cast count_petals (L.mono HR) P fun p hp => (mem_filter.1 hp).2
  have u2 : 0 ≤ u / 2 := by positivity
  have cube : ((u / 2) ^ (2 / 3 : ℝ)) ^ 3 = (u / 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul u2, ← Real.rpow_natCast]; norm_num
  have lt : (H.card : ℝ) ^ 3 < (u / 2) ^ 2 := by
    rw [← cube]; exact pow_lt_pow_left₀ small (Nat.cast_nonneg _) (by norm_num)
  have : (u / 2) ^ 2 ≤ (P.card : ℝ) ^ 2 := pow_le_pow_left₀ u2 (by linarith) 2
  linarith

/-- `n` is large for the exponent `η`. -/
theorem eventually_big {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1000 ≤ n ∧ (4000 : ℝ) ≤ (n : ℝ) ^ η ∧
    4 * (n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) ^ η / 2) := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 1 / 8 * (n : ℝ) ^ η := by
    have := (isLittleO_log_rpow_atTop hη).def (show (0 : ℝ) < 1 / 8 by norm_num)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun n h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1000, ((tendsto_rpow_atTop hη).comp cast).eventually_ge_atTop 4000, small]
    with n h1 h2 h3
  have h2 : (4000 : ℝ) ≤ (n : ℝ) ^ η := h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨h1, h2, ?_⟩
  have e : 4 * (n : ℝ) ^ 2 = Real.exp (Real.log 4 + 2 * Real.log n) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
      Real.exp_nat_mul, Real.exp_log n0]
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith

/-- The gain of one star. -/
theorem star_factor {q : ℕ} {w : ℝ} (hw : 4000 ≤ w) (hq : w / 2 ≤ q) (hn : 4 * (n : ℝ) ^ 2 ≤ Real.exp (w / 2)) :
    4 * (n : ℝ) ^ 2 * 63 ^ q ≤ Real.exp (-(q : ℝ)) * q.factorial := by
  have q0 : (2000 : ℝ) ≤ q := by linarith
  have q1 : (0 : ℝ) < q := by linarith
  have st := Discrepancy.pow_le_exp_factorial q
  have e3 : 63 * Real.exp 3 ≤ q := by
    have h := Real.exp_one_lt_d9
    have p := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 3
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    refine le_trans ?_ q0
    refine (mul_le_mul_of_nonneg_left p (by norm_num)).trans (by norm_num)
  have a : (63 : ℝ) ^ q * Real.exp (3 * q) ≤ (q : ℝ) ^ q := by
    have := pow_le_pow_left₀ (by positivity) e3 q
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (q : ℝ) 3] at this
    exact this
  have b : 4 * (n : ℝ) ^ 2 ≤ Real.exp q := hn.trans (Real.exp_le_exp.2 hq)
  have c : (63 : ℝ) ^ q ≤ Real.exp (-(2 * (q : ℝ))) * q.factorial := by
    have h := a.trans st
    have ex : Real.exp (3 * (q : ℝ)) = Real.exp (2 * q) * Real.exp q := by rw [← Real.exp_add]; congr 1; ring
    rw [ex, ← mul_assoc, mul_comm (Real.exp (q : ℝ))] at h
    have h' := le_of_mul_le_mul_right h (Real.exp_pos (q : ℝ))
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
    exact h'
  refine (mul_le_mul b c (by positivity) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Proposition 7.** -/
theorem starTail : StarTail := by
  intro η hη _
  obtain ⟨n₀, big⟩ := eventually_big hη
  refine ⟨1 / 8, by norm_num, n₀, fun n hn T hT D hD u u0 => ?_⟩
  obtain ⟨n1, w1, w2⟩ := big n hn
  classical
  set w : ℝ := (n : ℝ) ^ η with hw
  have w0 : 0 < w := by linarith
  set q : ℕ := ⌈w / 2⌉₊ with hq
  have hq' : w / 2 ≤ q := Nat.le_ceil _
  have q1 : (1 : ℝ) ≤ q := by linarith
  set h0 : ℝ := (u / 2) ^ (2 / 3 : ℝ) with hh0
  have h00 : 0 < h0 := Real.rpow_pos_of_pos (by positivity) _
  set r : ℕ := ⌈h0 / (4 * q)⌉₊ with hr
  have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hr' : h0 / (4 * q) ≤ r := Nat.le_ceil _
  have fq : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  -- the first moment
  have low : ∀ h : List (Perm (Fin n)), h.length = T → Rect h →
      (if u ≤ ∑ k ∈ range T, excRow w D h k then (1 : ℝ) else 0) ≤
        ((q.factorial : ℝ) ^ r)⁻¹ * CA T D q r (fun H => if H ⊆ gr T D h then 1 else 0) ∅ := by
    intro h hl hh
    have L := lat_gr (D := D) hh hl
    have nn := CA_nonneg (T := T) (D := D) q (w := fun H => if H ⊆ gr T D h then (1 : ℝ) else 0)
      (fun H => by split_ifs <;> norm_num) r ∅
    split_ifs with hu
    swap
    · positivity
    rw [sum_exc_eq hl] at hu
    have c := CA_lower L q (star_exists L w0 u0 hu) r ∅ (empty_subset _) fun j hj => by
      have j1 : (j : ℝ) < h0 / (4 * q) := Nat.lt_ceil.1 hj
      rw [lt_div_iff₀ (by positivity)] at j1
      rw [card_empty, Nat.cast_zero, zero_add]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)) j1
      linarith
    rw [inv_mul_eq_div, one_le_div (pow_pos fq _)]
    exact c
  have first := E_CA_le (D := D) n1 hT hD q r
  have pr : (qKern n).pr T (fun h => u ≤ ∑ k ∈ range T, excRow w D h k) ≤ Real.exp (-((q : ℝ) * r)) := by
    unfold Kern.pr
    have m := E_mono_rect (T := T) (by omega) (f := fun h => if u ≤ ∑ k ∈ range T, excRow w D h k then (1 : ℝ) else 0) low
    rw [(qKern n).E_mul] at m
    refine le_trans (le_of_eq ?_) (m.trans ?_)
    · congr 1
    refine (mul_le_mul_of_nonneg_left first (by positivity)).trans ?_
    have f := pow_le_pow_left₀ (by positivity) (star_factor (n := n) w1 hq' w2) r
    rw [mul_pow (Real.exp _), ← Real.exp_nat_mul] at f
    rw [inv_mul_eq_div, div_le_iff₀ (pow_pos fq _)]
    refine f.trans (le_of_eq ?_)
    congr 2; ring
  refine pr.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have b1 : w ≤ 8 * ((q : ℝ) * r) := by
    have := mul_le_mul_of_nonneg_left r1' (show (0 : ℝ) ≤ q by linarith)
    linarith
  have b2 : u ^ (2 / 3 : ℝ) ≤ 8 * ((q : ℝ) * r) := by
    rw [div_le_iff₀ (by positivity)] at hr'
    have two : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (2 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have e : u ^ (2 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * h0 := by
      rw [hh0, ← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right two h00.le
    linarith
  have := max_le b2 b1
  linarith

end Variance.Star
