module

public import Superposition.Chain

/-!
# The conditions of the martingale limit theorem
-/

@[expose] public section

namespace Superposition

open Finset Equiv Filter Schedules
open scoped Topology

variable {n : ℕ}

theorem av3_mono {F G : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → ℝ} (h : ∀ U σ τ, F U σ τ ≤ G U σ τ) :
    av3 F ≤ av3 G := av_mono fun U => av2_mono fun σ τ => h U σ τ
theorem av3_add (F G : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → ℝ) :
    av3 (fun U σ τ => F U σ τ + G U σ τ) = av3 F + av3 G := by unfold av3; simp only [av2_add, av_add]
theorem av3_mul (c : ℝ) (F : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → ℝ) :
    av3 (fun U σ τ => c * F U σ τ) = c * av3 F := by unfold av3; simp only [av2_mul, av_mul]
theorem av3_const (c : ℝ) : av3 (fun _ _ _ : Perm (Fin n) => c) = c := by unfold av3; simp only [av2_const, av_const]
theorem av3_fst (F : Perm (Fin n) → ℝ) : av3 (fun U _ _ => F U) = av F := by unfold av3; simp only [av2_const]

/-- A function of the state at the time `t ≥ 1`, seen from the end. -/
theorem E_state_take (F : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → ℝ) {t : ℕ} (h0 : 0 < t) (h1 : t ≤ n) :
    (chain n).E n (fun h => F (hU h) (hs (h.take t)) (ht (h.take t))) [] = av3 F := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [← E_state F s h1, ← Kern.E_take (K := chain n) h1 fun h => F (hU h) (hs h) (ht h)]
  refine Kern.E_congr (K := chain n) fun h hl => ?_
  have hl' : h.length = n := by simpa using hl
  have : hU (h.take (s + 1)) = hU h := by
    cases h with
    | nil => rfl
    | cons a l => rfl
  rw [this]

/-- The conditional moments of the normalised increments at the time `t`. -/
theorem mean_pow_take (a b : Fin n → Perm (Fin n)) (s : ℝ) (m : ℕ) {h : List (Tri n)} (hl : h.length = n) {t : ℕ}
    (h0 : 0 < t) (h1 : t < n) : (chain n).mean (fun x => xiP a b s (h.take t) x ^ m) (h.take t) =
      freeMean (hs (h.take t)) (ht (h.take t)) t
        (fun y v => incr a b (hU h) (hs (h.take t)) (ht (h.take t)) t y v ^ m) / s ^ m := by
  have lt : (h.take t).length = t := by rw [List.length_take]; omega
  have ne : h.take t ≠ [] := by intro e; rw [e] at lt; simp at lt; omega
  have u : hU (h.take t) = hU h := by
    cases h with
    | nil => rw [List.take_nil]
    | cons a l => obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
                  rfl
  rw [mean_pow_step a b s m ne (by omega), u, lt]

/-- The conditional variance is bounded through the fourth moment. -/
theorem condVar_le (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} (h : t < n) :
    condVar a b U σ τ t ≤ ((n : ℝ) + (freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 4) / n) / 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold condVar
  have p : ∀ x : ℝ, x ^ 2 ≤ n / 2 + 1 / (2 * n) * x ^ 4 := by
    intro x
    have : n / 2 + 1 / (2 * n) * x ^ 4 - x ^ 2 = (n - x ^ 2) ^ 2 / (2 * n) := by field_simp; ring
    have h : 0 ≤ (n - x ^ 2) ^ 2 / (2 * n) := by positivity
    linarith
  refine (freeMean_mono σ τ t fun y v => p _).trans (le_of_eq ?_)
  rw [freeMean_add, freeMean_const σ τ h, freeMean_mul]
  field_simp

theorem condVar_nonneg (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) (t : ℕ) : 0 ≤ condVar a b U σ τ t :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem av3_condVar_le {C : ℝ} {a b : Fin n → Perm (Fin n)} {t : ℕ} (h : t < n)
    (F : av (fun U => av2 fun σ τ => freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 4) ≤ C * (n : ℝ) ^ 2) :
    av3 (fun U σ τ => condVar a b U σ τ t) ≤ (1 + C) / 2 * n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (av3_mono (G := fun U σ τ => n / 2 + 1 / (2 * n) * freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 4)
    fun U σ τ => (condVar_le a b U σ τ h).trans (le_of_eq (by field_simp))).trans ?_
  rw [av3_add, av3_const, av3_mul]
  have : 1 / (2 * (n : ℝ)) * av3 (fun U σ τ => freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 4) ≤
      1 / (2 * n) * (C * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left F (by positivity)
  have e : 1 / (2 * (n : ℝ)) * (C * (n : ℝ) ^ 2) = C / 2 * n := by field_simp
  linarith

/-- **The sum of the conditional variances** is close to the variance, in mean. -/
theorem sum_mean_sq (G : Centred) (F : FourthMoment) (Q : Concentration) (W : VarConc) : ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ a b : Fin n → Perm (Fin n), LatinSeq.IsLatinSquare a → LatinSeq.IsLatinSquare b → ∀ s : ℝ, 0 < s →
      (chain n).E n (fun h => |(∑ t ∈ range n, (chain n).mean (fun x => xiP a b s (h.take t) x ^ 2) (h.take t)) -
        av (varV a b) / s ^ 2|) [] ≤ η * (n : ℝ) ^ 2 / s ^ 2 := by
  intro η hη
  obtain ⟨C, C0, n₁, F⟩ := F
  set ε := η / (8 * (1 + C)) with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨n₂, Q⟩ := Q ε ε0 (η / 4) (by positivity)
  obtain ⟨n₃, W⟩ := W (η / 4) (by positivity)
  refine ⟨max (max n₁ n₂) (max n₃ (max 1 ⌈8 * (1 + C) / η * 2⌉₊)), fun n hn a b ha hb s hs0 => ?_⟩
  have h1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have h2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have h3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h4 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have h5 : 8 * (1 + C) / η * 2 ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have n0 : (0 : ℝ) < n := by exact_mod_cast h4
  have s2 : 0 < s ^ 2 := by positivity
  set m : ℕ → Perm (Fin n) → ℝ := fun t U => av2 fun σ τ => condVar a b U σ τ t with hm
  have m0 : ∀ t U, 0 ≤ m t U := fun t U => av2_nonneg fun σ τ => condVar_nonneg a b U σ τ t
  have mbar : ∀ t < n, av (m t) ≤ (1 + C) / 2 * n := fun t ht' => av3_condVar_le ht' (F n h1 a b ha hb t ht')
  -- pointwise bound
  have pt : ∀ h : List (Tri n), h.length = n →
      |(∑ t ∈ range n, (chain n).mean (fun x => xiP a b s (h.take t) x ^ 2) (h.take t)) - av (varV a b) / s ^ 2| ≤
        1 / s ^ 2 * (∑ t ∈ range n, (if t = 0 then av (m 0) + m 0 (hU h) else
          |condVar a b (hU h) (hs (h.take t)) (ht (h.take t)) t - m t (hU h)|) + |varV a b (hU h) - av (varV a b)|) := by
    intro h hl
    set Y : ℕ → ℝ := fun t => if t = 0 then av (m 0) else condVar a b (hU h) (hs (h.take t)) (ht (h.take t)) t with hY
    have e : ∀ t ∈ range n, (chain n).mean (fun x => xiP a b s (h.take t) x ^ 2) (h.take t) = Y t / s ^ 2 := by
      intro t ht'
      by_cases t0 : t = 0
      · subst t0
        simp only [hY, if_true, List.take_zero]
        exact mean_pow_first a b h4 s 2
      · simp only [hY, if_neg t0]
        exact mean_pow_take a b s 2 hl (Nat.pos_of_ne_zero t0) (mem_range.1 ht')
    rw [sum_congr rfl e, ← sum_div, ← sub_div, abs_div, abs_of_pos s2, div_eq_inv_mul, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have sv : ∑ t ∈ range n, m t (hU h) = varV a b (hU h) := sum_condVar G a b (hU h)
    have d : ∑ t ∈ range n, Y t - av (varV a b) = ∑ t ∈ range n, (Y t - m t (hU h)) +
        (varV a b (hU h) - av (varV a b)) := by rw [sum_sub_distrib, sv]; ring
    rw [d]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    simp only [hY]
    split_ifs with t0
    · subst t0
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (av_nonneg (m0 0)), abs_of_nonneg (m0 0 _)]
    · exact le_rfl
  refine (Kern.E_mono (K := chain n) (n := n) (h := []) fun h hl => pt h (by simpa using hl)).trans ?_
  rw [Kern.E_mul, Kern.E_add, Kern.E_sum]
  have first : (chain n).E n (fun h => |varV a b (hU h) - av (varV a b)|) [] ≤ η / 4 * (n : ℝ) ^ 2 := by
    have := E_state_take (fun U _ _ => |varV a b U - av (varV a b)|) (show 0 < n by omega) le_rfl
    rw [this, av3_fst]
    exact W n h3 a b ha hb
  -- the times
  have term : ∀ t ∈ range n, (chain n).E n (fun h => if t = 0 then av (m 0) + m 0 (hU h) else
      |condVar a b (hU h) (hs (h.take t)) (ht (h.take t)) t - m t (hU h)|) [] ≤
      η / 4 * n + if (t : ℝ) ≤ (1 - ε) * n ∧ t ≠ 0 then 0 else (1 + C) * n := by
    intro t ht'
    have tn := mem_range.1 ht'
    by_cases t0 : t = 0
    · subst t0
      simp only [if_true, ne_eq, not_true, and_false, if_false]
      rw [Kern.E_add, Kern.E_const]
      have := E_state_take (fun U _ _ => m 0 U) (show 0 < n by omega) le_rfl
      rw [this, av3_fst]
      have := mbar 0 tn
      have : 0 ≤ η / 4 * n := by positivity
      linarith
    simp only [if_neg t0]
    have := E_state_take (fun U σ τ => |condVar a b U σ τ t - m t U|) (Nat.pos_of_ne_zero t0) tn.le
    rw [this]
    by_cases c : (t : ℝ) ≤ (1 - ε) * n
    · rw [if_pos ⟨c, t0⟩, add_zero]
      exact Q n h2 a b ha hb t c
    · rw [if_neg fun q => c q.1]
      refine (av3_mono (G := fun U σ τ => condVar a b U σ τ t + m t U) fun U σ τ => ?_).trans ?_
      · refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_of_nonneg (condVar_nonneg a b U σ τ t), abs_of_nonneg (m0 t U)]
      · rw [av3_add, av3_fst]
        have a1 : av3 (fun U σ τ => condVar a b U σ τ t) ≤ (1 + C) / 2 * n := mbar t tn
        have a2 := mbar t tn
        have : 0 ≤ η / 4 * n := by positivity
        linarith
  have count : ∑ t ∈ range n, (if (t : ℝ) ≤ (1 - ε) * n ∧ t ≠ 0 then (0 : ℝ) else (1 + C) * n) ≤
      (ε * n + 2) * ((1 + C) * n) := by
    have e : ∀ t ∈ range n, (if (t : ℝ) ≤ (1 - ε) * n ∧ t ≠ 0 then (0 : ℝ) else (1 + C) * n) =
        if ¬((t : ℝ) ≤ (1 - ε) * n ∧ t ≠ 0) then (1 + C) * n else 0 := fun t _ => by split_ifs <;> tauto
    rw [sum_congr rfl e, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have sub : (range n).filter (fun t : ℕ => ¬((t : ℝ) ≤ (1 - ε) * n ∧ t ≠ 0)) ⊆
        insert 0 (Ico ⌈(1 - ε) * (n : ℝ)⌉₊ n) := by
      intro t h
      obtain ⟨h1, h2⟩ := mem_filter.1 h
      by_cases t0 : t = 0
      · rw [t0]; exact mem_insert_self _ _
      refine mem_insert_of_mem (mem_Ico.2 ⟨?_, mem_range.1 h1⟩)
      have : ¬(t : ℝ) ≤ (1 - ε) * n := fun q => h2 ⟨q, t0⟩
      exact Nat.ceil_le.2 (not_le.1 this).le
    have c := (card_le_card sub).trans (card_insert_le _ _)
    rw [Nat.card_Ico] at c
    have c' : (((range n).filter fun t : ℕ => ¬((t : ℝ) ≤ (1 - ε) * n ∧ t ≠ 0)).card : ℝ) ≤
        ((n - ⌈(1 - ε) * (n : ℝ)⌉₊ : ℕ) : ℝ) + 1 := by exact_mod_cast c
    refine c'.trans ?_
    rcases le_total ⌈(1 - ε) * (n : ℝ)⌉₊ n with q | q
    · rw [Nat.cast_sub q]
      have := Nat.le_ceil ((1 - ε) * (n : ℝ))
      linarith
    · rw [Nat.sub_eq_zero_of_le q, Nat.cast_zero]
      have : 0 ≤ ε * n := by positivity
      linarith
  have total := add_le_add (sum_le_sum term) first
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at total
  refine (mul_le_mul_of_nonneg_left total (by positivity)).trans ?_
  rw [one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ s2.le
  have x1 : ε * n * ((1 + C) * n) = η / 8 * (n : ℝ) ^ 2 := by rw [hε]; field_simp
  have x2 : 2 * ((1 + C) * n) ≤ η / 8 * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ η / 8 * n by positivity)
    have e : 8 * (1 + C) / η * 2 * (η / 8 * n) = 2 * ((1 + C) * n) := by field_simp
    rw [e] at this
    linarith [show (n : ℝ) * (η / 8 * n) = η / 8 * (n : ℝ) ^ 2 by ring]
  have x3 : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
  linarith [count, show (ε * (n : ℝ) + 2) * ((1 + C) * n) = ε * n * ((1 + C) * n) + 2 * ((1 + C) * n) by ring,
    show (n : ℝ) * (η / 4 * n) = η / 4 * (n : ℝ) ^ 2 by ring]

/-- **The sum of the fourth moments.** -/
theorem sum_mean_four (F : FourthMoment) : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a b : Fin n → Perm (Fin n),
    LatinSeq.IsLatinSquare a → LatinSeq.IsLatinSquare b → ∀ s : ℝ, 0 < s →
      (chain n).E n (fun h => ∑ t ∈ range n, (chain n).mean (fun x => xiP a b s (h.take t) x ^ 4) (h.take t)) [] ≤
        C * (n : ℝ) ^ 3 / s ^ 4 := by
  obtain ⟨C, C0, n₁, F⟩ := F
  refine ⟨C, C0, n₁, fun n hn a b ha hb s hs0 => ?_⟩
  rw [Kern.E_sum]
  have each : ∀ t ∈ range n, (chain n).E n (fun h => (chain n).mean (fun x => xiP a b s (h.take t) x ^ 4) (h.take t)) []
      ≤ C * (n : ℝ) ^ 2 / s ^ 4 := by
    intro t ht'
    have tn := mem_range.1 ht'
    by_cases t0 : t = 0
    · subst t0
      simp only [List.take_zero, Kern.E_const]
      rw [mean_pow_first a b (by omega) s 4]
      exact div_le_div_of_nonneg_right (F n hn a b ha hb 0 tn) (by positivity)
    · have e : (chain n).E n (fun h => (chain n).mean (fun x => xiP a b s (h.take t) x ^ 4) (h.take t)) [] =
          (chain n).E n (fun h => (fun U σ τ => 1 / s ^ 4 * freeMean σ τ t fun y v => incr a b U σ τ t y v ^ 4)
            (hU h) (hs (h.take t)) (ht (h.take t))) [] := by
        refine Kern.E_congr (K := chain n) fun h hl => ?_
        rw [mean_pow_take a b s 4 (by simpa using hl) (Nat.pos_of_ne_zero t0) tn]
        ring
      refine (le_of_eq (e.trans (E_state_take (fun U σ τ => 1 / s ^ 4 * freeMean σ τ t fun y v =>
        incr a b U σ τ t y v ^ 4) (Nat.pos_of_ne_zero t0) tn.le))).trans ?_
      rw [av3_mul, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (F n hn a b ha hb t tn) (by positivity)
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end Superposition
