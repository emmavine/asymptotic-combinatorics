module

public import RuskeySavage.Ordering.ActivatingSquares

@[expose] public section

/-!
# A common ceiling at both ends
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset SimpleGraph RuskeySavage Combined.Ranks

noncomputable section

variable {n : ℕ} (l : Sym2 (V n) → ℝ) (ρ : ℝ)

/-- `l' = min (l, ρ a_v a_w)`. -/
def lp (a : V n → ℝ) (e : Sym2 (V n)) : ℝ := min (l e) (ρ * prodEnds a e)

open Classical in
/-- Halve one `a_v` that violates the bound. -/
def stp (a : V n → ℝ) : V n → ℝ :=
  if h : ∃ v, 2 * max (ρ ^ 2) (wdeg (lp l ρ a) v) < a v then
    Function.update a h.choose (a h.choose / 2) else a

def sq_ (k : ℕ) : V n → ℝ := (stp l ρ)^[k] (fun _ => 1)

lemma sq_succ (k : ℕ) : sq_ l ρ (k + 1) = stp l ρ (sq_ l ρ k) :=
  Function.iterate_succ_apply' _ _ _

lemma stp_cases (a : V n → ℝ) (w : V n) :
    stp l ρ a w = a w ∨
      (stp l ρ a w = a w / 2 ∧ 2 * max (ρ ^ 2) (wdeg (lp l ρ a) w) < a w) := by
  classical
  unfold stp
  split_ifs with h
  · by_cases hw : w = h.choose
    · refine Or.inr ?_
      rw [Function.update_apply, if_pos hw, ← hw]
      exact ⟨rfl, by rw [hw]; exact h.choose_spec⟩
    · exact Or.inl (Function.update_of_ne hw _ _)
  · exact Or.inl rfl

structure Good (a : V n → ℝ) : Prop where
  low : ∀ v, ρ ^ 2 ≤ a v
  high : ∀ v, a v ≤ 1
  deg : ∀ v, wdeg (lp l ρ a) v ≤ a v

variable {l ρ} (l0 : ∀ e, 0 ≤ l e) (ldeg : ∀ v, wdeg l v ≤ 1) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1 / 2)

include ρ0 in
lemma lp_mono {a b : V n → ℝ} (h0 : ∀ v, 0 ≤ a v) (h : ∀ v, a v ≤ b v) (e : Sym2 (V n)) :
    lp l ρ a e ≤ lp l ρ b e := by
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ ρ0.le)
  induction e using Sym2.ind with
  | h x y => exact mul_le_mul (h x) (h y) (h0 y) ((h0 x).trans (h x))

include ldeg ρ0 ρ1 in
lemma good (k : ℕ) : Good l ρ (sq_ l ρ k) := by
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ ρ0.le (by linarith)
  induction k with
  | zero =>
    refine ⟨fun _ => hρ2, fun _ => le_rfl, fun v => ?_⟩
    exact (wdeg_le_wdeg (fun e => min_le_left _ _) v).trans (ldeg v)
  | succ k ih =>
    rw [sq_succ]
    set a := sq_ l ρ k with ha
    have a0 : ∀ v, 0 ≤ a v := fun v => (sq_nonneg ρ).trans (ih.low v)
    have key : ∀ w, ρ ^ 2 ≤ stp l ρ a w ∧ stp l ρ a w ≤ a w := by
      intro w
      rcases stp_cases l ρ a w with h | ⟨h, hb⟩
      · rw [h]; exact ⟨ih.low w, le_rfl⟩
      · rw [h]
        have := le_max_left (ρ ^ 2) (wdeg (lp l ρ a) w)
        exact ⟨by linarith, by linarith [a0 w]⟩
    have mono : ∀ v, wdeg (lp l ρ (stp l ρ a)) v ≤ wdeg (lp l ρ a) v := fun v =>
      wdeg_le_wdeg (lp_mono ρ0 (fun w => (sq_nonneg ρ).trans (key w).1) (fun w => (key w).2)) v
    refine ⟨fun w => (key w).1, fun w => (key w).2.trans (ih.high w), fun v => (mono v).trans ?_⟩
    rcases stp_cases l ρ a v with h | ⟨h, hb⟩
    · rw [h]; exact ih.deg v
    · rw [h]
      have := le_max_right (ρ ^ 2) (wdeg (lp l ρ a) v)
      linarith

include ldeg ρ0 ρ1 in
/-- The halving process stops. -/
lemma stops : ∃ K, ∀ v, sq_ l ρ K v ≤ 2 * max (ρ ^ 2) (wdeg (lp l ρ (sq_ l ρ K)) v) := by
  classical
  by_contra h
  push Not at h
  have dec : ∀ k, ∑ v, sq_ l ρ (k + 1) v ≤ ∑ v, sq_ l ρ k v - ρ ^ 2 := by
    intro k
    have hk := h k
    set a := sq_ l ρ k with ha
    have g := good ldeg ρ0 ρ1 k
    have e : sq_ l ρ (k + 1) = Function.update a hk.choose (a hk.choose / 2) := by
      rw [sq_succ, ← ha]
      unfold stp
      rw [dif_pos hk]
    have hb := hk.choose_spec
    have h2 := le_max_left (ρ ^ 2) (wdeg (lp l ρ a) hk.choose)
    have e1 : ∑ v, sq_ l ρ (k + 1) v = ∑ v, a v - a hk.choose / 2 := by
      rw [e, sum_update_of_mem (mem_univ _),
        ← sum_sdiff (singleton_subset_iff.2 (mem_univ hk.choose)) (f := a), sum_singleton]
      ring
    rw [e1]
    linarith
  have bound : ∀ k : ℕ, ∑ v, sq_ l ρ k v ≤ ∑ v, sq_ l ρ 0 v - k * ρ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (dec k).trans ?_
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((∑ v, sq_ l ρ 0 v) / ρ ^ 2)
  have h1 := bound k
  have h2 : 0 ≤ ∑ v, sq_ l ρ k v :=
    sum_nonneg fun v _ => (sq_nonneg ρ).trans ((good ldeg ρ0 ρ1 k).low v)
  rw [div_lt_iff₀ (pow_pos ρ0 2)] at hk
  linarith

/-- The moment of the first halving of `a_v`: then `a_v = 1` and `deg l'(v) < 1/2`. -/
lemma first {K : ℕ} {v : V n} (hρ : ρ ≤ 1 / 2) (h : sq_ l ρ K v < 1) :
    ∃ t, sq_ l ρ t v = 1 ∧ wdeg (lp l ρ (sq_ l ρ t)) v < 1 / 2 := by
  classical
  have hex : ∃ t, sq_ l ρ (t + 1) v ≠ 1 := by
    by_contra c
    push Not at c
    have : ∀ k, sq_ l ρ k v = 1 := fun k => by
      cases k with
      | zero => rfl
      | succ k => exact c k
    rw [this K] at h
    exact lt_irrefl _ h
  set t := Nat.find hex with ht
  have h1 : sq_ l ρ t v = 1 := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0]; rfl
    · have := Nat.find_min hex (show t - 1 < t by omega)
      rw [not_not, Nat.sub_add_cancel h0] at this
      exact this
  refine ⟨t, h1, ?_⟩
  have h2 : sq_ l ρ (t + 1) v ≠ 1 := Nat.find_spec hex
  rw [sq_succ] at h2
  rcases stp_cases l ρ (sq_ l ρ t) v with c | ⟨_, c⟩
  · exact absurd (c.trans h1) h2
  · rw [h1] at c
    have := le_max_right (ρ ^ 2) (wdeg (lp l ρ (sq_ l ρ t)) v)
    linarith

include l0 ldeg ρ0 ρ1 in
/-- **The lemma on the weight above the cap**: losses at the first halving. -/
theorem lem_plaf (w : V n) (m : V n → ℝ) (m0 : ∀ v, 0 ≤ m v) (ml : ∀ v, m v ≤ l s(w, v))
    (J : Finset (V n)) (t : V n → ℕ) (ht : ∀ v ∈ J, sq_ l ρ (t v) v = 1)
    (hJ : ∀ v ∈ J, ρ * sq_ l ρ (t v) w < m v) :
    ∑ v ∈ J, m v ≤ 3 * (∑ v, m v ^ 2) / (ρ ^ 2 * ∑ v, m v) := by
  classical
  set A := ∑ v, m v with hA
  set P := ∑ v, m v ^ 2 with hP
  have A0 : 0 ≤ A := sum_nonneg fun v _ => m0 v
  have P0 : 0 ≤ P := sum_nonneg fun v _ => sq_nonneg _
  have J0 : 0 ≤ ∑ v ∈ J, m v := sum_nonneg fun v _ => m0 v
  rcases A0.lt_or_eq with Apos | Azero
  swap
  · have : ∀ v ∈ J, m v = 0 := fun v _ =>
      (sum_eq_zero_iff_of_nonneg fun v _ => m0 v).1 Azero.symm v (mem_univ _)
    rw [sum_eq_zero this, ← Azero]; simp
  have A1 : A ≤ 1 := (sum_le_sum fun v _ => ml v).trans (ldeg w)
  have ρ2 : ρ ≤ 1 := by linarith
  have aw : ∀ k, ρ ^ 2 ≤ sq_ l ρ k w := fun k => (good ldeg ρ0 ρ1 k).low w
  have aw0 : ∀ k, 0 < sq_ l ρ k w := fun k => lt_of_lt_of_le (pow_pos ρ0 2) (aw k)
  have degw : ∀ k, ∑ v, min (l s(w, v)) (ρ * (sq_ l ρ k w * sq_ l ρ k v)) ≤ sq_ l ρ k w :=
    fun k => (good ldeg ρ0 ρ1 k).deg w
  rw [le_div_iff₀ (mul_pos (pow_pos ρ0 2) Apos)]
  by_cases hcase : P ≤ ρ ^ 3 * A ^ 2 / 4
  · -- `a_w` stays above `A / 2`
    have stay : ∀ k, A / 2 ≤ sq_ l ρ k w := by
      intro k
      induction k with
      | zero => change A / 2 ≤ 1; linarith
      | succ k ih =>
        rw [sq_succ]
        rcases stp_cases l ρ (sq_ l ρ k) w with h | ⟨h, hb⟩
        · rw [h]; exact ih
        have h1 : ∑ v, min (m v) (ρ ^ 3 * A / 2) ≤ wdeg (lp l ρ (sq_ l ρ k)) w := by
          refine sum_le_sum fun v _ => min_le_min (ml v) ?_
          have : ρ ^ 2 * (A / 2) ≤ sq_ l ρ k w * sq_ l ρ k v := by
            rw [mul_comm]
            exact mul_le_mul ih ((good ldeg ρ0 ρ1 k).low v) (sq_nonneg _) (aw0 k).le
          have := mul_le_mul_of_nonneg_left this ρ0.le
          change ρ ^ 3 * A / 2 ≤ ρ * (sq_ l ρ k w * sq_ l ρ k v)
          linear_combination this
        have h2 : A / 2 ≤ ∑ v, min (m v) (ρ ^ 3 * A / 2) := by
          set c := ρ ^ 3 * A / 2 with hc
          have c0 : 0 < c := by
            have := mul_pos (pow_pos ρ0 3) Apos
            simp only [hc]; linarith
          have h3 : A - P / c ≤ ∑ v, min (m v) c := by
            rw [hA, hP, sum_div, ← sum_sub_distrib]
            refine sum_le_sum fun v _ => le_min ?_ ?_
            · have := div_nonneg (sq_nonneg (m v)) c0.le
              linarith
            · have : m v - c ≤ m v ^ 2 / c := by
                rw [le_div_iff₀ c0]
                nlinarith [sq_nonneg (m v - c), sq_nonneg (m v), mul_nonneg (m0 v) c0.le]
              linarith
          have h4 : P / c ≤ A / 2 := by
            rw [div_le_iff₀ c0]
            refine hcase.trans (le_of_eq ?_)
            simp only [hc]; ring
          linarith
        have h5 := le_max_right (ρ ^ 2) (wdeg (lp l ρ (sq_ l ρ k)) w)
        rw [h]
        linarith
    have each : ∀ v ∈ J, ρ * A / 2 * m v ≤ m v ^ 2 := by
      intro v hv
      have h1 := hJ v hv
      have h2 := mul_le_mul_of_nonneg_left (stay (t v)) ρ0.le
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ (m0 v)
      linear_combination h2 + h1.le
    have h3 : ρ * A / 2 * ∑ v ∈ J, m v ≤ P := by
      rw [mul_sum]
      exact (sum_le_sum each).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * ρ by linarith)
    have h5 : 2 * ρ * P ≤ 3 * P := mul_le_mul_of_nonneg_right (by linarith) P0
    linear_combination h4 + h5
  · -- the first halvings bound the small terms
    push Not at hcase
    have small : ∀ x, 0 < x → ∑ v ∈ J.filter (fun v => m v ≤ x), m v ≤ x / ρ := by
      intro x x0
      set Jx := J.filter (fun v => m v ≤ x) with hJx
      rcases Jx.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; exact div_nonneg x0.le ρ0.le
      obtain ⟨v0, hv0, hmin⟩ := exists_min_image Jx t h
      obtain ⟨hv0J, hv0x⟩ := mem_filter.1 hv0
      set k := t v0 with hk
      have anti : ∀ v, Antitone fun k => sq_ l ρ k v := by
        intro v
        refine antitone_nat_of_succ_le fun j => ?_
        rw [sq_succ]
        rcases stp_cases l ρ (sq_ l ρ j) v with c | ⟨c, _⟩
        · rw [c]
        · rw [c]
          have := (sq_nonneg ρ).trans ((good ldeg ρ0 ρ1 j).low v)
          linarith
      have one : ∀ v ∈ Jx, sq_ l ρ k v = 1 := by
        intro v hv
        refine le_antisymm ((good ldeg ρ0 ρ1 k).high v) ?_
        rw [← ht v (mem_filter.1 hv).1]
        exact anti v (hmin v hv)
      have hx : ρ * sq_ l ρ k w < x := lt_of_lt_of_le (hJ v0 hv0J) hv0x
      have h1 : ∑ v ∈ Jx, m v * (ρ * sq_ l ρ k w / x) ≤ sq_ l ρ k w := by
        refine le_trans ?_ (degw k)
        refine le_trans (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ Jx)
          fun v _ _ => le_min (l0 _) (mul_nonneg ρ0.le (mul_nonneg (aw0 k).le
            ((sq_nonneg ρ).trans ((good ldeg ρ0 ρ1 k).low v)))))
        rw [one v hv, mul_one]
        have q1 : ρ * sq_ l ρ k w / x ≤ 1 := (div_le_one x0).2 hx.le
        refine le_min ((mul_le_of_le_one_right (m0 v) q1).trans (ml v)) ?_
        rw [mul_div_assoc', div_le_iff₀ x0, mul_comm]
        exact mul_le_mul_of_nonneg_left (mem_filter.1 hv).2 (mul_nonneg ρ0.le (aw0 k).le)
      rw [← sum_mul, mul_div_assoc', div_le_iff₀ x0] at h1
      rw [le_div_iff₀ ρ0]
      refine le_of_mul_le_mul_right ?_ (aw0 k)
      linear_combination h1
    have order : ∀ s : Finset (V n), (∑ v ∈ s, m v) ^ 2
        ≤ 2 * ∑ v ∈ s, m v * ∑ u ∈ s.filter (fun u => m u ≤ m v), m u := by
      intro s
      have e1 : ∑ v ∈ s, m v * ∑ u ∈ s.filter (fun u => m u ≤ m v), m u
          = ∑ v ∈ s, ∑ u ∈ s, if m u ≤ m v then m v * m u else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum, sum_filter]
      have e2 : ∑ v ∈ s, ∑ u ∈ s, (if m u ≤ m v then m v * m u else 0)
          = ∑ v ∈ s, ∑ u ∈ s, if m v ≤ m u then m v * m u else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
        rw [mul_comm]
      rw [e1, two_mul]
      conv_rhs => arg 2; rw [e2]
      rw [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      have := mul_nonneg (m0 v) (m0 u)
      rcases le_total (m u) (m v) with h | h
      · rw [if_pos h]; split_ifs <;> linarith
      · rw [if_pos h]; split_ifs <;> linarith
    have sqb : (∑ v ∈ J, m v) ^ 2 ≤ 2 * P / ρ := by
      refine (order J).trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [hP, sum_div]
      refine (sum_le_sum fun v _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun v _ _ =>
          div_nonneg (sq_nonneg _) ρ0.le)
      rcases (m0 v).lt_or_eq with h | h
      · have := mul_le_mul_of_nonneg_left (small (m v) h) (m0 v)
        refine this.trans (le_of_eq ?_)
        ring
      · rw [← h]; simp
    set s := ∑ v ∈ J, m v with hs
    have h1 : s ^ 2 * ρ ≤ 2 * P := (le_div_iff₀ ρ0).1 sqb
    have h2 : (s * (ρ ^ 2 * A)) ^ 2 ≤ (3 * P) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ρ ^ 3 * A ^ 2 by
        have := ρ0.le; positivity)
      have h4 := mul_le_mul_of_nonneg_left hcase.le (show 0 ≤ 8 * P by linarith)
      nlinarith [h3, h4, sq_nonneg P]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h2

end

end Combined.Reserve
