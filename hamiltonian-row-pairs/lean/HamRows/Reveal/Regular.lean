module

public import HamRows.Reveal.Tools

/-!
# The process stays regular

`a` is the number of remaining non-neighbours of a given vertex. One of them disappears with probability exactly `a / M`. With
`q_M = m / M`, `(1 + q_M)^a` is a supermartingale: it starts below `(1 + m / n)^(κ n) ≤ exp (κ m)` and it is `2^a` when `m` columns
remain.
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n : ℕ} {G : Fin n → Fin n → Prop} {l : List (Stp n)}

/-- One step: `E (1 + q')^{a'} ≤ (1 + q' (M - 1) / M)^a`. -/
theorem step_pow {q M : ℝ} (hq : 0 ≤ q) (hM : 1 ≤ M) (a : ℕ) :
    (1 + q) ^ a * (1 - q / (1 + q) * (a / M)) ≤ (1 + q * (M - 1) / M) ^ a := by
  have q1 : 0 < 1 + q := by linarith
  have M0 : 0 < M := by linarith
  set z := q / (1 + q) / M with hz
  have z1 : z ≤ 1 := by
    rw [hz, div_div, div_le_one (by positivity)]
    nlinarith
  have b := one_add_mul_le_pow (a := -z) (by linarith) a
  have e1 : 1 - q / (1 + q) * (a / M) = 1 + (a : ℝ) * -z := by rw [hz]; ring
  have e2 : 1 + q * (M - 1) / M = (1 + q) * (1 + -z) := by rw [hz]; field_simp; ring
  rw [e1, e2, mul_pow]
  exact mul_le_mul_of_nonneg_left b (pow_nonneg q1.le _)

/-- The value after the loss of one neighbour, or of none. -/
theorem pow_loss {q : ℝ} (hq : 0 ≤ q) {a a' : ℕ} {P : Prop} [Decidable P] (h : a' + (if P then 1 else 0) = a) :
    (1 + q) ^ a' = (1 + q) ^ a * (1 - q / (1 + q) * if P then 1 else 0) := by
  have q1 : (1 + q) ≠ 0 := by positivity
  rw [← h]
  split_ifs
  · rw [pow_succ]; field_simp; ring
  · simp

/-- The potential of a vertex: `X` tells if it remains, `a` is the number of its non-neighbours which remain. -/
def pot (m : ℝ) (X : Prop) (M : ℝ) (a : ℕ) : ℝ := if X then (1 + m / M) ^ a else 0

theorem pot_nonneg {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) {X : Prop} {a : ℕ} : 0 ≤ pot m X M a := by
  unfold pot; split_ifs <;> positivity

theorem pot_le {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) {X : Prop} {a : ℕ} : pot m X M a ≤ (1 + m / M) ^ a := by
  unfold pot; split_ifs
  · exact le_rfl
  · positivity

theorem dec_num {m M : ℝ} (hm : 0 ≤ m) (hM : 1 < M) (a : ℕ) :
    (1 + m / (M - 1)) ^ a * (1 - m / (M - 1) / (1 + m / (M - 1)) * (a / M)) ≤ (1 + m / M) ^ a := by
  have h := step_pow (q := m / (M - 1)) (div_nonneg hm (by linarith)) hM.le a
  have e : m / (M - 1) * (M - 1) / M = m / M := by rw [div_mul_cancel₀ _ (by linarith : M - 1 ≠ 0)]
  rwa [e] at h

/-- The number of remaining non-neighbours of the column `c`. -/
theorem dec_col {m : ℝ} (hm : 0 ≤ m) (h : Ok G l) (hl : l.length < n) (hM : 1 < ((st l).1.card : ℝ)) (c : Fin n) :
    (rKern G).mean (fun a => pot m (c ∈ (st (l ++ [a])).1) (st (l ++ [a])).1.card (mC G (st (l ++ [a])).1 (st (l ++ [a])).2 c).card) l ≤
      pot m (c ∈ (st l).1) (st l).1.card (mC G (st l).1 (st l).2 c).card := by
  set A := (st l).1 with hA
  set ρ := (st l).2 with hρ
  set M : ℝ := ((A.card : ℕ) : ℝ) with hMd
  set q := m / (M - 1) with hq
  have q0 : 0 ≤ q := div_nonneg hm (by linarith)
  set a := (mC G A ρ c).card with ha
  by_cases hc : c ∈ A
  · set f : Fin n → Fin n → ℝ := fun _ y => (1 + q) ^ a * (1 + -(q / (1 + q)) * if y ∈ mC G A ρ c then 1 else 0) with hf
    refine (mean_le_mn (f := f) h hl fun x hx y hy _ => ?_).trans ?_
    · have loss : (mC G (st (l ++ [some (x, y)])).1 (st (l ++ [some (x, y)])).2 c).card + (if y ∈ mC G A ρ c then 1 else 0) = a := by
        have : mC G (st (l ++ [some (x, y)])).1 (st (l ++ [some (x, y)])).2 c = (mC G A ρ c).erase y := by
          unfold mC; rw [syms_next hx hy, filter_erase]
        rw [this]
        split_ifs with hyc
        · rw [card_erase_of_mem hyc]; have := card_pos.2 ⟨y, hyc⟩; omega
        · rw [erase_eq_of_notMem hyc, add_zero]
      refine (pot_le hm (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [card_next y hx, pow_loss (P := y ∈ mC G A ρ c) q0 loss]
      simp only [hf]
      rw [neg_mul, ← sub_eq_add_neg]
    · rw [hf, mn_mul, mn_add, mn_const h hl, mn_mul, mn_sym h fun y => if y ∈ mC G A ρ c then (1 : ℝ) else 0]
      have : ∑ y ∈ syms A ρ, (if y ∈ mC G A ρ c then (1 : ℝ) else 0) = a := by
        rw [sum_boole, ha]
        congr 2
        ext y; rw [mem_filter]; exact ⟨fun p => p.2, fun p => ⟨(mem_filter.1 p).1, p⟩⟩
      rw [this]
      unfold pot
      rw [if_pos hc]
      refine le_trans (le_of_eq ?_) (dec_num hm hM a)
      ring
  · have z : ∀ X M', pot m (c ∈ (st l).1) X M' = 0 := fun _ _ => if_neg hc
    rw [z]
    refine (mean_le_mn (f := fun _ _ => 0) h hl fun x hx y hy _ => ?_).trans (mn_const h hl 0).le
    unfold pot
    rw [if_neg]
    rw [st_some]; exact fun p => hc (mem_erase.1 p).2

/-- The number of remaining non-neighbours of the symbol `s`. -/
theorem dec_sym {m : ℝ} (hm : 0 ≤ m) (h : Ok G l) (hl : l.length < n) (hM : 1 < ((st l).1.card : ℝ)) (s : Fin n) :
    (rKern G).mean (fun a => pot m (s ∈ syms (st (l ++ [a])).1 (st (l ++ [a])).2) (st (l ++ [a])).1.card
      (mS G (st (l ++ [a])).1 s).card) l ≤ pot m (s ∈ syms (st l).1 (st l).2) (st l).1.card (mS G (st l).1 s).card := by
  set A := (st l).1 with hA
  set ρ := (st l).2 with hρ
  set M : ℝ := ((A.card : ℕ) : ℝ) with hMd
  set q := m / (M - 1) with hq
  have q0 : 0 ≤ q := div_nonneg hm (by linarith)
  set a := (mS G A s).card with ha
  by_cases hc : s ∈ syms A ρ
  · set f : Fin n → Fin n → ℝ := fun x _ => (1 + q) ^ a * (1 + -(q / (1 + q)) * if x ∈ mS G A s then 1 else 0) with hf
    refine (mean_le_mn (f := f) h hl fun x hx y hy _ => ?_).trans ?_
    · have loss : (mS G (st (l ++ [some (x, y)])).1 s).card + (if x ∈ mS G A s then 1 else 0) = a := by
        have : mS G (st (l ++ [some (x, y)])).1 s = (mS G A s).erase x := by
          unfold mS; rw [st_some, filter_erase]
        rw [this]
        split_ifs with hyc
        · rw [card_erase_of_mem hyc]; have := card_pos.2 ⟨x, hyc⟩; omega
        · rw [erase_eq_of_notMem hyc, add_zero]
      refine (pot_le hm (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [card_next y hx, pow_loss (P := x ∈ mS G A s) q0 loss]
      simp only [hf]
      rw [neg_mul, ← sub_eq_add_neg]
    · rw [hf, mn_mul, mn_add, mn_const h hl, mn_mul, mn_col h fun x => if x ∈ mS G A s then (1 : ℝ) else 0]
      have : ∑ x ∈ A, (if x ∈ mS G A s then (1 : ℝ) else 0) = a := by
        rw [sum_boole, ha]
        congr 2
        ext y; rw [mem_filter]; exact ⟨fun p => p.2, fun p => ⟨(mem_filter.1 p).1, p⟩⟩
      rw [this]
      unfold pot
      rw [if_pos hc]
      refine le_trans (le_of_eq ?_) (dec_num hm hM a)
      ring
  · have z : ∀ X M', pot m (s ∈ syms (st l).1 (st l).2) X M' = 0 := fun _ _ => if_neg hc
    rw [z]
    refine (mean_le_mn (f := fun _ _ => 0) h hl fun x hx y hy _ => ?_).trans (mn_const h hl 0).le
    unfold pot
    rw [if_neg]
    rw [syms_next hx hy]; exact fun p => hc (mem_erase.1 p).2

/-! ## The tail -/

theorem final_num {κ m : ℝ} (hκ : 0 < κ) (hm : 0 ≤ m) {a : ℕ} (h : 2 * κ * m < a) :
    1 ≤ Real.exp (-(4 / 3 * κ * m)) * (2 : ℝ) ^ a := by
  have l2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have : Real.exp (4 / 3 * κ * m) ≤ (2 : ℝ) ^ a := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    nlinarith [mul_nonneg hκ.le hm]
  calc (1 : ℝ) = Real.exp (-(4 / 3 * κ * m)) * Real.exp (4 / 3 * κ * m) := by rw [← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

theorem start_num {κ m : ℝ} {n : ℕ} (hn : 0 < n) (hm : 0 ≤ m) {a : ℕ} (h : (a : ℝ) ≤ κ * n) :
    (1 + m / n) ^ a ≤ Real.exp (κ * m) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (1 + m / n) ≤ Real.exp (m / n) := by linarith [Real.add_one_le_exp (m / n)]
  refine (pow_le_pow_left₀ (by positivity) this a).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  calc (a : ℝ) * (m / n) ≤ κ * n * (m / n) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = κ * m := by field_simp

/-- At the time `s`, one vertex: the tail bound for the family `X`, `a` of a vertex. -/
theorem tail_vertex {κ : ℝ} (hκ : 0 < κ) (hn : 0 < n) (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) {s : ℕ} (hs : s < n)
    (X : List (Stp n) → Prop) (a : List (Stp n) → ℕ) (h0 : (a [] : ℝ) ≤ κ * n)
    (dec : ∀ l, l.length < s → Ok G l →
      (rKern G).mean (fun x => pot ((n - s : ℕ) : ℝ) (X (l ++ [x])) (st (l ++ [x])).1.card (a (l ++ [x]))) l ≤
        pot ((n - s : ℕ) : ℝ) (X l) (st l).1.card (a l)) :
    (rKern G).pr s (fun l => X l ∧ 2 * κ * (st l).1.card < a l) ≤ Real.exp (-(κ / 3 * ((n - s : ℕ) : ℝ))) := by
  set m : ℝ := ((n - s : ℕ) : ℝ) with hm
  have m0 : 0 < m := by rw [hm]; exact_mod_cast (by omega : 0 < n - s)
  refine (tail_le (rKern G) (I := Ok G) (φ := fun l => pot m (X l) (st l).1.card (a l)) s (ok_nil ne)
    (fun l x hl i p => ok_step i (by omega) p) dec (fun l => pot_nonneg m0.le (Nat.cast_nonneg _))
    (w := Real.exp (-(4 / 3 * κ * m))) (Real.exp_pos _).le fun l hl i q => ?_).trans ?_
  · have e : ((st l).1.card : ℝ) = m := by rw [hm]; exact_mod_cast (by have := i.1; omega : (st l).1.card = n - s)
    change 1 ≤ _ * pot m (X l) (st l).1.card (a l)
    unfold pot
    rw [if_pos q.1, e, div_self m0.ne', one_add_one_eq_two]
    exact final_num hκ m0.le (by rw [← e]; exact q.2)
  · have st0 : pot m (X []) (st ([] : List (Stp n))).1.card (a []) ≤ Real.exp (κ * m) := by
      unfold pot
      split_ifs
      · rw [st_nil, card_univ, Fintype.card_fin]; exact start_num hn m0.le h0
      · exact (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left st0 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring

theorem tail_col {κ : ℝ} (hκ : 0 < κ) {t : ℕ} (host : IsHost G n t) (ht : (t : ℝ) ≤ κ * n) (hn : 0 < n)
    (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) {s : ℕ} (hs : s < n) (c : Fin n) :
    (rKern G).pr s (fun l => c ∈ (st l).1 ∧ 2 * κ * (st l).1.card < (mC G (st l).1 (st l).2 c).card) ≤
      Real.exp (-(κ / 3 * ((n - s : ℕ) : ℝ))) := by
  refine tail_vertex hκ hn ne hs (fun l => c ∈ (st l).1) (fun l => (mC G (st l).1 (st l).2 c).card) ?_ fun l hl i => ?_
  · refine le_trans (le_of_eq ?_) ht
    rw [← host.col c]
    refine congrArg _ (congrArg card ?_)
    rw [st_nil, mC_univ]
  · exact dec_col (Nat.cast_nonneg _) i (by omega) (by exact_mod_cast (by have := i.1; omega : 1 < (st l).1.card)) c

theorem tail_sym {κ : ℝ} (hκ : 0 < κ) {t : ℕ} (host : IsHost G n t) (ht : (t : ℝ) ≤ κ * n) (hn : 0 < n)
    (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) {s : ℕ} (hs : s < n) (c : Fin n) :
    (rKern G).pr s (fun l => c ∈ syms (st l).1 (st l).2 ∧ 2 * κ * (st l).1.card < (mS G (st l).1 c).card) ≤
      Real.exp (-(κ / 3 * ((n - s : ℕ) : ℝ))) := by
  refine tail_vertex hκ hn ne hs (fun l => c ∈ syms (st l).1 (st l).2) (fun l => (mS G (st l).1 c).card) ?_ fun l hl i => ?_
  · refine le_trans (le_of_eq ?_) ht
    rw [← host.sym c]
    refine congrArg _ (congrArg card ?_)
    rw [st_nil]; rfl
  · exact dec_sym (Nat.cast_nonneg _) i (by omega) (by exact_mod_cast (by have := i.1; omega : 1 < (st l).1.card)) c

theorem regular_host {κ : ℝ} (hκ : 0 < κ) {t : ℕ} (host : IsHost G n t) (ht : (t : ℝ) ≤ κ * n) (hn : 0 < n)
    (ne : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) {s : ℕ} (hs : s < n) :
    (rKern G).pr s (fun l => ¬RegAt κ G l) ≤ 2 * n * Real.exp (-(κ / 3 * ((n - s : ℕ) : ℝ))) := by
  refine (Schedules.pr_exists_le (rKern G) (univ : Finset (Fin n ⊕ Fin n)) s
    (fun v l => Sum.elim (fun c => c ∈ (st l).1 ∧ 2 * κ * (st l).1.card < (mC G (st l).1 (st l).2 c).card)
      (fun c => c ∈ syms (st l).1 (st l).2 ∧ 2 * κ * (st l).1.card < (mS G (st l).1 c).card) v) _ fun l _ q => ?_).trans ?_
  · unfold RegAt at q
    rw [not_and_or] at q
    push Not at q
    rcases q with ⟨c, hc, q⟩ | ⟨c, hc, q⟩
    · exact ⟨.inl c, mem_univ _, hc, q⟩
    · exact ⟨.inr c, mem_univ _, hc, q⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (add_le_add (sum_le_sum fun c _ => tail_col hκ host ht hn ne hs c) (sum_le_sum fun c _ => tail_sym hκ host ht hn ne hs c)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `IsHost` does not depend on the way in which the graph is decided. -/
theorem host_inst {i j : DecidableRel G} {t : ℕ} (h : @IsHost _ _ G i n t) : @IsHost _ _ G j n t := by
  rwa [Subsingleton.elim j i]

/-- The number of the times and of the vertices. -/
theorem cube_num {n m : ℕ} (hn : 4 ≤ n) (hm : m ≤ n) {E : ℝ} (hE : 0 ≤ E) : (((n - m : ℕ) : ℝ) + 1) * (2 * n * E) ≤ (n : ℝ) ^ 3 * E := by
  have n4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have a : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
  have b : (((n - m : ℕ) : ℝ) + 1) * (2 * n) ≤ (n : ℝ) ^ 3 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n)]
  nlinarith

theorem rect_matching {h : List (Perm (Fin n))} (hh : Rect h) (ht : 2 * h.length < n) : ∃ σ : Perm (Fin n), ∀ c, hostG h c (σ c) := by
  obtain ⟨σ, hσ⟩ := matchings_nonempty (isHost_of_rect hh) ht
  exact ⟨σ, mem_matchings'.1 hσ⟩

theorem two_len {κ : ℝ} (h1 : κ ≤ 1 / 1000) {t : ℕ} (hn : 0 < n) (ht : (t : ℝ) ≤ κ * n) : 2 * t < n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have : (2 * t : ℝ) < n := by nlinarith
  exact_mod_cast this

/-- **Regularity.** -/
theorem regularReveal : RegularReveal := by
  intro κ hκ h1
  refine ⟨κ / 3, by positivity, 4, fun n hn h hh ht m hm => ?_⟩
  have n0 : 0 < n := by omega
  have ne := rect_matching hh (two_len h1 n0 ht)
  refine (pr_exists_time (rKern (hostG h)) (T := n - m) (Q := fun _ l => ¬RegAt κ (hostG h) l)
    (B := 2 * n * Real.exp (-(κ / 3 * m))) fun s hs => ?_).trans (cube_num hn hm (Real.exp_pos _).le)
  rcases Nat.lt_or_ge s n with sn | sn
  · refine (regular_host hκ (host_inst (isHost_of_rect hh)) ht n0 ne sn).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (m : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ n - s)
    nlinarith
  · have m0 : m = 0 := by omega
    refine (pr_le_one _ s _).trans ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
    rw [m0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]; linarith

end

end HamRows.Reveal
