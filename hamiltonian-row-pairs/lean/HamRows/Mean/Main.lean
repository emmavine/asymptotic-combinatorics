module

public import HamRows.Mean.Exp
public import HamRows.Trace.Exp

/-!
# Proposition 5.1 (`MeanSquare`) and Corollary 5.3 (`DeltaSmall`)
-/

@[expose] public section

namespace HamRows.Msq

open Finset Equiv Intercalates Filter
open Intercalates.Assembly (EU rounds length_rounds norm_EU_sub_le EU_const card_latin_ne)
open Variance.BlockUI (EU_add EU_mul)
open Schedules (Kern)
open scoped Classical Topology

variable {n : ℕ}

/-- The indicator of the exceptional event for the norms. -/
noncomputable def bad (C : ℝ) (s : ℕ) (h : List (Perm (Fin n))) : ℝ := if Spec C (h.take s) ∧ Spec C h then 0 else 1

theorem bad_nonneg (C : ℝ) (s : ℕ) (h : List (Perm (Fin n))) : 0 ≤ bad C s h := by unfold bad; split_ifs <;> norm_num

/-- **The exceptional event under the uniform law.** -/
theorem EU_bad {C : ℝ} {n₀ : ℕ} (T : ∀ n ≥ n₀, ∀ t : ℕ, 1000 * t ≤ n → (qKern n).pr t (fun h => ¬Spec C h) ≤ Real.exp (-(2 * n))) :
    ∀ ε > (0 : ℝ), ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ s : ℕ, 1000 * (s + 1) ≤ n → n * EU n (fun F => bad C s (rounds (s + 1) F)) ≤ ε := by
  intro ε hε
  obtain ⟨n₂, R⟩ := LatinSeq.theoremEntropyLinear (1 / 2) (by norm_num) (ε / 2) (by positivity)
  have lim : Tendsto (fun n : ℕ => 2 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 2
  obtain ⟨n₃, small⟩ := eventually_atTop.1 (lim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  refine ⟨max (max n₀ n₂) n₃, fun n hn s hs => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have r := R n hn2 (s + 1) (by
    have : 1000 * (((s + 1 : ℕ) : ℝ)) ≤ n := by exact_mod_cast hs
    have : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  have d := Variance.Laws.donsker n (s + 1) (by omega) (bad C s) n n0
  rw [le_div_iff₀ n0] at d
  rw [mul_comm]
  refine d.trans ?_
  have p1 := T n hn0 (s + 1) hs
  have p2 := T n hn0 s (by omega)
  rw [← Schedules.pr_take (qKern n) (Nat.le_succ s)] at p2
  have e : (qKern n).E (s + 1) (fun h => Real.exp (n * bad C s h)) [] ≤ 1 + 2 * Real.exp (-(n : ℝ)) := by
    have a : (qKern n).E (s + 1) (fun h => Real.exp (n * bad C s h)) [] ≤ (qKern n).E (s + 1)
        (fun h => 1 + Real.exp n * ((if ¬Spec C (h.take s) then (1 : ℝ) else 0) + (if ¬Spec C h then (1 : ℝ) else 0))) [] := by
      refine Kern.E_mono _ fun h _ => ?_
      have := Real.exp_pos (n : ℝ)
      unfold bad
      by_cases x : Spec C (h.take s) <;> by_cases y : Spec C h <;> simp only [x, y, and_self, and_false, false_and, if_true, if_false, not_true, not_false_eq_true,
        mul_zero, mul_one, Real.exp_zero, add_zero, zero_add] <;> linarith
    refine a.trans ?_
    rw [Kern.E_add, Kern.E_const, Kern.E_mul, Kern.E_add]
    unfold Kern.pr at p1 p2
    have p1 : (qKern n).E (s + 1) (fun h => if ¬Spec C h then (1 : ℝ) else 0) [] ≤ Real.exp (-(2 * n)) := by convert p1
    have p2 : (qKern n).E (s + 1) (fun h => if ¬Spec C (h.take s) then (1 : ℝ) else 0) [] ≤ Real.exp (-(2 * n)) := by convert p2
    have : Real.exp n * (Real.exp (-(2 * n)) + Real.exp (-(2 * n))) = 2 * Real.exp (-(n : ℝ)) := by
      rw [← two_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [← this]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add p2 p1) (Real.exp_pos _).le)
  have pos : 0 < (qKern n).E (s + 1) (fun h => Real.exp (n * bad C s h)) [] := by
    have : (qKern n).E (s + 1) (fun _ => (1 : ℝ)) [] ≤ (qKern n).E (s + 1) (fun h => Real.exp (n * bad C s h)) [] :=
      Kern.E_mono _ fun h _ => Real.one_le_exp (mul_nonneg n0.le (bad_nonneg C s h))
    rw [Kern.E_const] at this
    linarith
  have lg := Real.log_le_sub_one_of_pos pos
  have := small n ((le_max_right _ _).trans hn)
  linarith

/-- **Proposition 5.1.** -/
theorem stepMeanSquare : StepMeanSquare := by
  rintro - ⟨C₁, n₁, PF⟩ ⟨C₂, n₂, PN⟩ ⟨C, C0, n₃, T⟩ TM TE ε hε
  obtain ⟨K, K0, n₄, L⟩ := log_last C0
  have w2 : 0 < C₂ ^ 2 + 1 := by positivity
  obtain ⟨n₅, H1⟩ := EU_fL TM TE C0 (ε / 3 / 72) (by positivity)
  obtain ⟨n₆, H2⟩ := EU_bad T (ε / 3 / (C₂ ^ 2 + 1)) (by positivity)
  obtain ⟨n₇, hn₇⟩ := exists_nat_ge (2 * C₁ ^ 2 / (ε / 3))
  refine ⟨max (max (max n₁ n₂) (max n₄ n₅)) (max n₆ (max n₇ 1)), fun n hn t ht r hr => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (by simp) hn
  have hn2 : n₂ ≤ n := le_trans (by simp) hn
  have hn4 : n₄ ≤ n := le_trans (by simp) hn
  have hn5 : n₅ ≤ n := le_trans (by simp) hn
  have hn6 : n₆ ≤ n := le_trans (by simp) hn
  have hn7 : n₇ ≤ n := le_trans (by simp) hn
  have hn8 : 1 ≤ n := le_trans (by simp) hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn8
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [EU_last (by omega) hr fun x => (x - Real.exp 1 / n) ^ 2, ← EU_mul, Nat.add_sub_cancel]
  -- the pointwise bound
  have pt : ∀ F ∈ latinSquares n, (n : ℝ) ^ 3 * (pH (rounds (s + 1) F) s - Real.exp 1 / n) ^ 2 ≤
      (2 * C₁ ^ 2 / n + 72 * fL C s (rounds (s + 1) F)) + (C₂ ^ 2 + 1) * (n * bad C s (rounds (s + 1) F)) := by
    intro F hF
    have rect := rect_rounds (t := s + 1) (by omega) hF
    have len : (rounds (s + 1) F).length = s + 1 := length_rounds _ _
    have e : (n : ℝ) ^ 3 * (pH (rounds (s + 1) F) s - Real.exp 1 / n) ^ 2 = n * (n * pH (rounds (s + 1) F) s - Real.exp 1) ^ 2 := by
      field_simp
    rw [e]
    have near := PN n hn2 _ rect (by rw [len]; exact ht) s (by rw [len]; omega)
    have form := PF n hn1 _ rect (by rw [len]; exact ht) s (by rw [len]; omega)
    rw [len] at near
    -- the last row
    obtain ⟨h, hh⟩ : ∃ h, h = (rounds (s + 1) F).take s := ⟨_, rfl⟩
    have dec : rounds (s + 1) F = h ++ [row (rounds (s + 1) F) s] := by
      have g : row (rounds (s + 1) F) s = (rounds (s + 1) F)[s]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      rw [hh, g, List.take_append_getElem, List.take_of_length_le (by omega)]
    have hl : h.length = s := by rw [hh, List.length_take, len]; omega
    have hr' : Rect h := by rw [hh]; exact rect_take rect s
    by_cases good : Spec C ((rounds (s + 1) F).take s) ∧ Spec C (rounds (s + 1) F)
    · have mem : row (rounds (s + 1) F) s ∈ matchings (hostG h) := by
        refine mem_matchings.2 fun c => ?_
        by_contra q
        obtain ⟨i, hi, e⟩ := exists_row q
        rw [hl] at hi
        rw [hh, row_take hi] at e
        exact row_ne rect (by rw [len]; omega) (by rw [len]; omega) hi.ne c e
      obtain ⟨p, l1, -⟩ := L n hn4 h hr' (by rw [hl]; exact ht) _ mem (dec ▸ good.2)
      rw [← dec, hl] at p l1
      have b0 : bad C s (rounds (s + 1) F) = 0 := if_pos good
      have f0 : fL C s (rounds (s + 1) F) = n * (Real.log (detL (rounds (s + 1) F) s) - 1) ^ 2 := if_pos good
      rw [b0, f0]
      generalize pH (rounds (s + 1) F) s = x at form
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log (detL (rounds (s + 1) F) s) - 1 := ⟨_, rfl⟩
      have ed : detL (rounds (s + 1) F) s = Real.exp 1 * Real.exp y := by
        rw [← Real.exp_add, hy, add_sub_cancel, Real.exp_log p]
      rw [← hy] at l1
      rw [← hy]
      have b1 := Real.abs_exp_sub_one_le l1
      have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have d : |detL (rounds (s + 1) F) s - Real.exp 1| ≤ 6 * |y| := by
        rw [ed, show Real.exp 1 * Real.exp y - Real.exp 1 = Real.exp 1 * (Real.exp y - 1) by ring, abs_mul, abs_of_pos (Real.exp_pos 1)]
        calc _ ≤ 3 * (2 * |y|) := mul_le_mul e3 b1 (abs_nonneg _) (by norm_num)
          _ = _ := by ring
      have q1 : (n * x - detL (rounds (s + 1) F) s) ^ 2 ≤ (C₁ / n) ^ 2 := sq_le_sq' (abs_le.1 form).1 (abs_le.1 form).2
      have q2 : (detL (rounds (s + 1) F) s - Real.exp 1) ^ 2 ≤ 36 * y ^ 2 := by
        have := sq_le_sq' (abs_le.1 d).1 (abs_le.1 d).2
        rw [mul_pow, sq_abs] at this
        linarith
      have q3 : (n * x - Real.exp 1) ^ 2 ≤ 2 * (C₁ / n) ^ 2 + 72 * y ^ 2 := by
        nlinarith [sq_nonneg ((n * x - detL (rounds (s + 1) F) s) - (detL (rounds (s + 1) F) s - Real.exp 1))]
      calc _ ≤ n * (2 * (C₁ / n) ^ 2 + 72 * y ^ 2) := mul_le_mul_of_nonneg_left q3 n0.le
        _ = _ := by field_simp; ring
    · have b1 : bad C s (rounds (s + 1) F) = 1 := if_neg good
      rw [b1, mul_one]
      have t1 : (((s + 1 : ℕ) : ℝ) / n) ≤ 1 := by
        rw [div_le_one n0]; exact_mod_cast (by omega : s + 1 ≤ n)
      have t0 : 0 ≤ (((s + 1 : ℕ) : ℝ) / n) := by positivity
      have a : |n * pH (rounds (s + 1) F) s - Real.exp 1| ≤ |C₂| :=
        near.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₂) t0).trans (mul_le_of_le_one_right (abs_nonneg _) t1))
      have a2 := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2
      rw [sq_abs] at a2
      have a3 := mul_le_mul_of_nonneg_left a2 n0.le
      have f := fL_nonneg C s (rounds (s + 1) F)
      have : 0 ≤ 2 * C₁ ^ 2 / n := by positivity
      linarith
  refine (EU_mono_latin pt).trans ?_
  rw [EU_add, EU_add, EU_const, EU_mul, EU_mul, EU_mul]
  have h1 := H1 n hn5 s ht
  have h2 := H2 n hn6 s ht
  rw [le_div_iff₀ w2, mul_comm] at h2
  have h3 : 2 * C₁ ^ 2 / n ≤ ε / 3 := by
    have : 2 * C₁ ^ 2 / (ε / 3) ≤ n := hn₇.trans (by exact_mod_cast hn7)
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ n0]; linarith
  linarith

/-! ## The sums over the pairs of rows -/

/-- The mean of the square by Jensen. -/
theorem EU_sq_le (f : (Fin n → Perm (Fin n)) → ℝ) : EU n f ^ 2 ≤ EU n fun F => f F ^ 2 := by
  have h : 0 ≤ EU n fun F => (f F - EU n f) ^ 2 := by
    rw [← EU_const (n := n) (0 : ℝ)]
    exact EU_mono_latin fun F _ => sq_nonneg _
  have e : (fun F => (f F - EU n f) ^ 2) = fun F => (f F ^ 2 + (-2 * EU n f) * f F) + EU n f ^ 2 := by funext F; ring
  rw [e, EU_add, EU_add, EU_mul, EU_const] at h
  linarith

/-- The deviations of one pair. -/
noncomputable def dv (s r : ℕ) (F : Fin n → Perm (Fin n)) : ℝ := |pH (rounds s F) r - Real.exp 1 / n|

theorem DeltaL_rounds (m : ℕ) (F : Fin n → Perm (Fin n)) : DeltaL (rounds m F) = ∑ s ∈ range m, ∑ r ∈ range s, dv s r F := by
  unfold DeltaL
  rw [length_rounds]
  refine sum_congr rfl fun s hs => sum_congr rfl fun r _ => ?_
  unfold dv
  rw [Intercalates.Mean.rounds_take (mem_range.1 hs).le]

theorem DeltaL_nonneg (h : List (Perm (Fin n))) : 0 ≤ DeltaL h := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- A bound for each pair gives a bound for the sum. -/
theorem sum_pairs {f : ℕ → ℕ → ℝ} {m : ℕ} {b : ℝ} (b0 : 0 ≤ b) (h : ∀ s < m, ∀ r < s, f s r ≤ b) :
    ∑ s ∈ range m, ∑ r ∈ range s, f s r ≤ (m : ℝ) ^ 2 * b := by
  have one : ∀ s ∈ range m, ∑ r ∈ range s, f s r ≤ m * b := by
    intro s hs
    have hs := mem_range.1 hs
    refine (sum_le_sum fun r hr => h s hs r (mem_range.1 hr)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs.le) b0
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The bound for every history. -/
theorem DeltaL_le {C : ℝ} {n₀ : ℕ} (C0 : 0 ≤ C) (PN : ∀ n ≥ n₀, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n → ∀ r < h.length,
    |n * pH h r - Real.exp 1| ≤ C * (h.length / n)) (hn : n₀ ≤ n) (n0 : 0 < n) {h : List (Perm (Fin n))} (hh : Rect h) (ht : 1000 * h.length ≤ n) :
    DeltaL h ≤ (h.length : ℝ) ^ 2 * (C / n) := by
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  unfold DeltaL
  refine sum_pairs (by positivity) fun s hs r hr => ?_
  have len : (h.take s).length = s := by rw [List.length_take]; omega
  have a := PN n hn (h.take s) (rect_take hh s) (by rw [len]; omega) r (by rw [len]; exact hr)
  rw [len] at a
  have e : pH (h.take s) r - Real.exp 1 / n = (n * pH (h.take s) r - Real.exp 1) / n := by field_simp
  rw [e, abs_div, abs_of_pos nR]
  refine div_le_div_of_nonneg_right (a.trans (mul_le_of_le_one_right C0 ?_)) nR.le
  rw [div_le_one nR]; exact_mod_cast (by omega : s ≤ n)

/-- **Corollary 5.3.** -/
theorem stepDelta : StepDelta := by
  rintro ⟨C', n₁, PN'⟩ MS ε hε
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |C'| + 1 := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  have PN : ∀ n ≥ n₁, ∀ h : List (Perm (Fin n)), Rect h → 1000 * h.length ≤ n → ∀ r < h.length,
      |n * pH h r - Real.exp 1| ≤ C * (h.length / n) := fun n hn h hh ht r hr =>
    (PN' n hn h hh ht r hr).trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [le_abs_self C']) (by positivity))
  -- the accuracy of the mean square
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ε (min (ε ^ 2) ((ε / 2) ^ 2)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  have δ2 : δ ≤ ε ^ 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ (ε / 2) ^ 2 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n₂, M⟩ := MS δ δ0
  obtain ⟨n₃, TV⟩ := LatinSeq.theoremTVLinear (1 / 2) (by norm_num) (ε / 4 / C) (by positivity)
  refine ⟨max (max n₁ n₂) (max n₃ 1), fun n hn m hm => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (by simp) hn
  have hn2 : n₂ ≤ n := le_trans (by simp) hn
  have hn3 : n₃ ≤ n := le_trans (by simp) hn
  have hn4 : 1 ≤ n := le_trans (by simp) hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn4
  have n0 : (0 : ℝ) < n := by linarith
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n3 : 0 < (n : ℝ) ^ 3 := by positivity
  -- one pair
  have sq : ∀ s < m, ∀ r < s, EU n (fun F => dv s r F ^ 2) ≤ δ / (n : ℝ) ^ 3 := by
    intro s hs r hr
    have := M n hn2 s (by omega) r hr
    rw [le_div_iff₀ n3, mul_comm]
    unfold dv
    simpa only [sq_abs] using this
  have pw : ((n : ℝ) ^ (-(3 / 2) : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le, one_div, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_neg n0.le]; norm_num
  have p0 : 0 < (n : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos n0 _
  have one : ∀ {η : ℝ}, 0 ≤ η → δ ≤ η ^ 2 → ∀ s < m, ∀ r < s, EU n (dv s r) ≤ η * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro η η0 hη s hs r hr
    refine (abs_le_of_sq_le_sq' ((EU_sq_le _).trans ((sq s hs r hr).trans ?_)) (by positivity)).2
    rw [mul_pow, pw, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hη (by positivity)
  have first : ∀ {η : ℝ}, 0 ≤ η → δ ≤ η ^ 2 → EU n (fun F => DeltaL (rounds m F)) ≤ (m : ℝ) ^ 2 * (η * (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
    intro η η0 hη
    simp only [DeltaL_rounds]
    rw [EU_sum]
    refine le_trans (le_of_eq (sum_congr rfl fun s _ => EU_sum _ _)) ?_
    exact sum_pairs (by positivity) (one η0 hη)
  refine ⟨(first hε.le δ2).trans (le_of_eq (by ring)), ?_, ?_⟩
  · -- the square of the sum
    have cs : ∀ F : Fin n → Perm (Fin n), DeltaL (rounds m F) ^ 2 ≤ (m : ℝ) ^ 2 * ∑ s ∈ range m, ∑ r ∈ range s, dv s r F ^ 2 := by
      intro F
      rw [DeltaL_rounds, sum_sigma', sum_sigma']
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
      rw [card_sigma]
      push_cast
      have := sum_pairs (f := fun _ _ => (1 : ℝ)) (m := m) zero_le_one fun _ _ _ _ => le_rfl
      simpa using this
    refine (EU_mono_latin fun F _ => cs F).trans ?_
    rw [EU_mul, EU_sum]
    have b : ∑ s ∈ range m, EU n (fun F => ∑ r ∈ range s, dv s r F ^ 2) ≤ (m : ℝ) ^ 2 * (δ / (n : ℝ) ^ 3) := by
      refine le_trans (le_of_eq (sum_congr rfl fun s _ => EU_sum _ _)) ?_
      exact sum_pairs (by positivity) sq
    calc _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * (δ / (n : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = δ * ((m : ℝ) ^ 4 / (n : ℝ) ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right δ1 (by positivity)
  · -- the row by row law
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (m : ℝ) ^ 2 * (C / n) := ⟨_, rfl⟩
    have A0 : 0 ≤ A := by rw [hA]; positivity
    -- the truncated and normalised sum
    let g : List (Perm (Fin n)) → ℝ := fun h => if DeltaL h ≤ A then DeltaL h else 0
    have g0 : ∀ h, 0 ≤ g h := fun h => by simp only [g]; split_ifs <;> [exact DeltaL_nonneg h; exact le_rfl]
    have g1 : ∀ h, g h ≤ DeltaL h := fun h => by simp only [g]; split_ifs <;> [exact le_rfl; exact DeltaL_nonneg h]
    have gA : ∀ h, g h ≤ A := fun h => by simp only [g]; split_ifs with q <;> [exact q; exact A0]
    have e1 : (qKern n).E m DeltaL [] ≤ (qKern n).E m g [] := by
      refine E_mono_rect (by omega) fun h hl hh => ?_
      have := DeltaL_le C0.le PN hn1 hn4 hh (by omega)
      rw [hl, ← hA] at this
      simp only [g, if_pos this]; exact le_rfl
    have tv := TV n hn3 m (by
      have : 1000 * (m : ℝ) ≤ n := by exact_mod_cast hm
      linarith)
    have e2 : (qKern n).E m g [] ≤ EU n (fun F => g (rounds m F)) + 2 * (ε / 4 / C) * A := by
      rcases A0.eq_or_lt with z | z
      · have : g = fun _ => 0 := funext fun h => le_antisymm (by have := gA h; rwa [← z] at this) (g0 h)
        rw [this, Kern.E_const, EU_const, ← z]; simp
      · have c := norm_EU_sub_le (n := n) (t := m) (by omega) (fun h => 1 / A * g h) fun h => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (g0 h)), one_div, inv_mul_le_iff₀ z, mul_one]; exact gA h
        rw [EU_mul, Kern.E_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / A), one_div, inv_mul_le_iff₀ z] at c
        have c1 := (abs_le.1 c).1
        have c2 : A * (2 * LatinSeq.tvDist n m) ≤ 2 * (ε / 4 / C) * A := by
          rw [mul_comm A]; exact mul_le_mul_of_nonneg_right (by linarith) A0
        linarith
    have e3 : EU n (fun F => g (rounds m F)) ≤ (m : ℝ) ^ 2 * (ε / 2 * (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
      (EU_mono_latin fun F _ => g1 _).trans (first (by positivity) δ3)
    have p1 : (n : ℝ) ^ (-(3 / 2) : ℝ) ≤ 1 / n := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
    have e4 : (m : ℝ) ^ 2 * (ε / 2 * (n : ℝ) ^ (-(3 / 2) : ℝ)) ≤ (m : ℝ) ^ 2 * (ε / 2 * (1 / n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p1 (by positivity)) (by positivity)
    have e5 : 2 * (ε / 4 / C) * A = (m : ℝ) ^ 2 * (ε / 2 * (1 / n)) := by rw [hA]; field_simp; ring
    calc (qKern n).E m DeltaL [] ≤ (m : ℝ) ^ 2 * (ε / 2 * (1 / n)) + (m : ℝ) ^ 2 * (ε / 2 * (1 / n)) := by linarith
      _ = _ := by ring

/-! ## Without hypothesis -/

/-- **Proposition 5.1.** -/
theorem meanSquare : MeanSquare := stepMeanSquare Det.logDet Det.pairFormula Det.pairNear Nrm.specTail Trc.traceMoments Trc.traceExp

/-- **Corollary 5.3.** -/
theorem deltaSmall : DeltaSmall := stepDelta Det.pairNear meanSquare

end HamRows.Msq
