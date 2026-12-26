module

public import Superposition.Conc.Moments

/-!
# The variance of the energy when `τ` varies
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- An exchange of two late values changes nothing. -/
theorem en_late (a b : Fin n → Perm (Fin n)) (U σ τ : Perm (Fin n)) {t : ℕ} {i j : Fin n} (hi : t ≤ i.val)
    (hj : t ≤ j.val) : en a b U σ (τ * swap i j) t = en a b U σ τ t := by
  have same : ∀ k : Fin n, k.val < t → (τ * swap i j) k = τ k := fun k hk => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => by rw [e] at hk; omega) fun e => by rw [e] at hk; omega]
  have un : unused (τ * swap i j) t = unused τ t := by
    ext v
    have e : (τ * swap i j).symm v = swap i j (τ.symm v) := by
      rw [symm_apply_eq, Perm.mul_apply, swap_apply_self, apply_symm_apply]
    rw [mem_unused, mem_unused, e, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact ⟨fun _ => hi, fun _ => hj⟩
    · rw [h2]; exact ⟨fun _ => hj, fun _ => hi⟩
    · exact Iff.rfl
  have ld : load a b U σ (τ * swap i j) t = load a b U σ τ t := by
    funext y v
    unfold load
    refine sum_congr rfl fun p _ => ?_
    have al : Alive a b U σ (τ * swap i j) t p ↔ Alive a b U σ τ t p :=
      forall_congr' fun k => forall_congr' fun hk => by rw [same k hk]
    have c : cells a b U σ (τ * swap i j) t p = cells a b U σ τ t p := by unfold cells; rw [un]
    rw [c]
    exact if_congr Iff.rfl (if_congr al rfl rfl) rfl
  simp only [en, dcl, rowm, colm, totm, un, ld]

/-- The cross terms of all the exchanges. -/
theorem sum_cross_sq {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U σ τ : Perm (Fin n)) {t : ℕ}
    (ht : t < n) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, ∑ j, (∑ p, dlt a b U σ τ t i j p * lineSum a b U (dcl a b U σ τ t) p) ^ 2 ≤
      (48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ)) ^ 2 *
        ((s + (n : ℝ) ^ 2 * if s ^ 3 < tr3 a b U then 1 else 0) * en a b U σ τ t) := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  set K : ℝ := 48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ) with hK
  have K0 : 0 ≤ K := by positivity
  set ζ := lineSum a b U (dcl a b U σ τ t) with hζ
  have one : ∀ i j, (∑ p, dlt a b U σ τ t i j p * ζ p) ^ 2 ≤ K * ∑ p, |dlt a b U σ τ t i j p| * ζ p ^ 2 := by
    intro i j
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun p => Real.sqrt |dlt a b U σ τ t i j p|)
      fun p => Real.sqrt |dlt a b U σ τ t i j p| * |ζ p|
    have e1 : ∀ p, Real.sqrt |dlt a b U σ τ t i j p| ^ 2 = |dlt a b U σ τ t i j p| := fun p => Real.sq_sqrt (abs_nonneg _)
    have e2 : ∀ p, (Real.sqrt |dlt a b U σ τ t i j p| * |ζ p|) ^ 2 = |dlt a b U σ τ t i j p| * ζ p ^ 2 := fun p => by
      rw [mul_pow, e1, sq_abs]
    have e3 : ∀ p, Real.sqrt |dlt a b U σ τ t i j p| * (Real.sqrt |dlt a b U σ τ t i j p| * |ζ p|) =
        |dlt a b U σ τ t i j p * ζ p| := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
    simp only [e1, e2, e3] at cs
    have l : (∑ p, dlt a b U σ τ t i j p * ζ p) ^ 2 ≤ (∑ p, |dlt a b U σ τ t i j p * ζ p|) ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le (∑ p, dlt a b U σ τ t i j p * ζ p),
        abs_sum_le_sum_abs (fun p => dlt a b U σ τ t i j p * ζ p) univ])
        ((le_abs_self _).trans (abs_sum_le_sum_abs _ _))
    refine l.trans (cs.trans (mul_le_mul_of_nonneg_right (sum_dlt_pairs hb U σ τ ht i j) ?_))
    exact sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => one i j).trans ?_
  simp only [← mul_sum]
  have sw : ∑ i, ∑ j, ∑ p, |dlt a b U σ τ t i j p| * ζ p ^ 2 ≤ K * ∑ p, ζ p ^ 2 := by
    have : ∑ i, ∑ j, ∑ p, |dlt a b U σ τ t i j p| * ζ p ^ 2 = ∑ p, (∑ i, ∑ j, |dlt a b U σ τ t i j p|) * ζ p ^ 2 := by
      have h1 : ∀ i, ∑ j, ∑ p, |dlt a b U σ τ t i j p| * ζ p ^ 2 = ∑ p, ∑ j, |dlt a b U σ τ t i j p| * ζ p ^ 2 :=
        fun i => sum_comm
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm
    rw [this, mul_sum]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (sum_dlt_swaps a b U σ τ ht p) (sq_nonneg _)
  have op := lineSum_le (a := a) hb U (by omega) (sum_dcl_zero (a := a) (b := b) (U := U) (σ := σ) (τ := τ) ht) hs
  calc K * ∑ i, ∑ j, ∑ p, |dlt a b U σ τ t i j p| * ζ p ^ 2 ≤ K * (K * ∑ p, ζ p ^ 2) :=
        mul_le_mul_of_nonneg_left sw K0
    _ ≤ K * (K * ((s + (n : ℝ) ^ 2 * if s ^ 3 < tr3 a b U then 1 else 0) * en a b U σ τ t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left op K0) K0
    _ = _ := by ring

/-- The variance of the energy in `τ`, for fixed `U` and `σ`. -/
theorem var_tau {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U σ : Perm (Fin n)) {t : ℕ}
    (ht : t < n) {s : ℝ} (hs : 0 ≤ s) : av (fun τ => (en a b U σ τ t - av fun τ => en a b U σ τ t) ^ 2) ≤
      1 / ((n - t : ℕ) : ℝ) * (16 * ((48 * (n : ℝ) ^ 2 / ((n - t : ℕ) : ℝ)) ^ 2 *
        ((s + (n : ℝ) ^ 2 * if s ^ 3 < tr3 a b U then 1 else 0) * av fun τ => en a b U σ τ t)) +
          4 * ∑ i, ∑ j, av fun τ => extra a b U σ τ t i j ^ 2) := by
  have N0 : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  set X : Fin n → Fin n → Perm (Fin n) → ℝ := fun i j τ =>
    ∑ p, dlt a b U σ τ t i j p * lineSum a b U (dcl a b U σ τ t) p with hX
  set Y : Fin n → Fin n → Perm (Fin n) → ℝ := fun i j τ => extra a b U σ τ t i j with hY
  -- one exchange
  have one : ∀ i j : Fin n, i.val < t → av (fun τ => (en a b U σ (sw τ i j) t - en a b U σ τ t) ^ 2) ≤
      16 * av (fun τ => X i j τ ^ 2) + 4 * av fun τ => Y i j τ ^ 2 := by
    intro i j hi
    set P : Perm (Fin n) → ℝ := fun τ => 2 * X i j τ + Y i j τ with hP
    have up : ∀ τ, en a b U σ (sw τ i j) t - en a b U σ τ t ≤ P τ := fun τ => en_change ht hi
    have down : ∀ τ, en a b U σ τ t - en a b U σ (sw τ i j) t ≤ P (sw τ i j) := by
      intro τ
      have := up (sw τ i j)
      have e : sw (sw τ i j) i j = τ := by unfold sw; rw [mul_assoc, swap_mul_self, mul_one]
      rwa [e] at this
    have pt : ∀ τ, (en a b U σ (sw τ i j) t - en a b U σ τ t) ^ 2 ≤ P τ ^ 2 + P (sw τ i j) ^ 2 := by
      intro τ
      rcases le_total (en a b U σ τ t) (en a b U σ (sw τ i j) t) with h | h
      · have := pow_le_pow_left₀ (sub_nonneg.2 h) (up τ) 2
        linarith [sq_nonneg (P (sw τ i j))]
      · have := pow_le_pow_left₀ (sub_nonneg.2 h) (down τ) 2
        have e : (en a b U σ (sw τ i j) t - en a b U σ τ t) ^ 2 = (en a b U σ τ t - en a b U σ (sw τ i j) t) ^ 2 := by ring
        rw [e]; linarith [sq_nonneg (P τ)]
    refine (av_mono pt).trans ?_
    rw [av_add, av_sw i j fun τ => P τ ^ 2]
    have q : av (fun τ => P τ ^ 2) ≤ 8 * av (fun τ => X i j τ ^ 2) + 2 * av fun τ => Y i j τ ^ 2 := by
      rw [← av_mul, ← av_mul, ← av_add]
      refine av_mono fun τ => ?_
      simp only [hP]; nlinarith [sq_nonneg (2 * X i j τ - Y i j τ)]
    linarith
  -- all of them
  refine (poincare fun τ => en a b U σ τ t).trans ?_
  have term : ∀ i : Fin n, energy i (fun τ => en a b U σ τ t) / ((n - i.val : ℕ) : ℝ) ≤
      1 / ((n - t : ℕ) : ℝ) * ∑ j, (16 * av (fun τ => X i j τ ^ 2) + 4 * av fun τ => Y i j τ ^ 2) := by
    intro i
    have nn : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ 16 * av (fun τ => X i j τ ^ 2) + 4 * av fun τ => Y i j τ ^ 2 := fun j _ =>
      add_nonneg (mul_nonneg (by norm_num) (av_nonneg fun _ => sq_nonneg _))
        (mul_nonneg (by norm_num) (av_nonneg fun _ => sq_nonneg _))
    by_cases hi : i.val < t
    · rw [div_eq_inv_mul, ← one_div]
      refine mul_le_mul ?_ ?_ ?_ (by positivity)
      · refine one_div_le_one_div_of_le N0 ?_
        exact_mod_cast (show n - t ≤ n - i.val by omega)
      · unfold energy
        exact (sum_le_sum fun j _ => one i j hi).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j hj _ => nn j hj)
      · exact sum_nonneg fun j _ => av_nonneg fun _ => sq_nonneg _
    · have z : energy i (fun τ => en a b U σ τ t) = 0 := by
        unfold energy
        refine sum_eq_zero fun j hj => ?_
        have h1 : t ≤ i.val := not_lt.1 hi
        have h2 : t ≤ j.val := h1.trans (mem_pos.1 hj)
        have : ∀ τ, (en a b U σ (sw τ i j) t - en a b U σ τ t) ^ 2 = 0 := fun τ => by
          unfold sw; rw [en_late a b U σ τ h1 h2]; ring
        simp only [this, av_const]
      rw [z, zero_div]
      exact mul_nonneg (by positivity) (sum_nonneg nn)
  refine (sum_le_sum fun i _ => term i).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [sum_add_distrib, ← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  have e : ∑ i, ∑ j, av (fun τ => X i j τ ^ 2) = av fun τ => ∑ i, ∑ j, X i j τ ^ 2 := by simp only [av_sum]
  rw [e]
  refine (av_mono fun τ => sum_cross_sq hb U σ τ ht hs).trans (le_of_eq ?_)
  rw [av_mul, av_mul]

end Superposition
