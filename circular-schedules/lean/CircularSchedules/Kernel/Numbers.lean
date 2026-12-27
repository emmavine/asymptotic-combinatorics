module

public import CircularSchedules.Kernel.Generic

/-! # Size of the rows, and of the probability `pp n` -/

@[expose] public section

namespace CircularSchedules.Kernel
open Finset Equiv Sequential
open scoped Classical

noncomputable section

variable {n a : ℕ} {T : Finset (Fin (2 * n) × Fin (2 * n))}

/-- With `a` prescribed edges a row has the expected size up to a factor `1 + 2a/n`. -/
theorem rr_bounds (hT : Valid T) (ha : 2 * T.card + 2 ≤ n) (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) :
    pp n * (Om T).card ≤ rr n T.card ∧ (rr n T.card : ℝ) ≤ (1 + 2 * T.card / n) * (pp n * (Om T).card) := by
  set a := T.card with hac
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e1 : ((Om T).card : ℝ) * ∏ i ∈ range a, ((2 * n - 2 * i - 1 : ℕ) : ℝ) = (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card := by
    exact_mod_cast card_Om a T hT rfl
  have e2 : (rr n 0 : ℝ) = (∏ i ∈ range a, ((2 * n - 2 * i - 2 : ℕ) : ℝ)) * rr n a := by
    exact_mod_cast rr_prod (n := n) a (by omega)
  have O0 : (0 : ℝ) < (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card := by exact_mod_cast card_pos.2 h0
  have e3 : pp n * (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card = rr n 0 := div_mul_cancel₀ _ O0.ne'
  set A := ∏ i ∈ range a, ((2 * n - 2 * i - 2 : ℕ) : ℝ) with hA
  set B := ∏ i ∈ range a, ((2 * n - 2 * i - 1 : ℕ) : ℝ) with hB
  have ge : ∀ i ∈ range a, (n : ℝ) ≤ ((2 * n - 2 * i - 2 : ℕ) : ℝ) := fun i hi => by
    have := mem_range.1 hi; exact_mod_cast (by omega : n ≤ 2 * n - 2 * i - 2)
  have st : ∀ i ∈ range a, ((2 * n - 2 * i - 1 : ℕ) : ℝ) = ((2 * n - 2 * i - 2 : ℕ) : ℝ) + 1 := fun i hi => by
    have := mem_range.1 hi; exact_mod_cast (by omega : 2 * n - 2 * i - 1 = 2 * n - 2 * i - 2 + 1)
  have A0 : 0 < A := prod_pos fun i hi => n0.trans_le (ge i hi)
  have AB : A ≤ B := prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi => by rw [st i hi]; linarith
  have BA : B ≤ (1 + 1 / (n : ℝ)) ^ a * A := by
    calc B ≤ ∏ i ∈ range a, ((1 + 1 / (n : ℝ)) * ((2 * n - 2 * i - 2 : ℕ) : ℝ)) :=
          prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i hi => by
            rw [st i hi, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
            have : 1 ≤ ((2 * n - 2 * i - 2 : ℕ) : ℝ) / n := (one_le_div n0).2 (ge i hi)
            linarith
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range]
  have pw : (1 + 1 / (n : ℝ)) ^ a ≤ 1 + 2 * a / n := by
    have h1 : (1 + 1 / (n : ℝ)) ^ a ≤ Real.exp (a / n) := by
      calc _ ≤ Real.exp (1 / n) ^ a := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) a
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (a : ℝ) / n ≤ 1 := (div_le_one n0).2 (by exact_mod_cast (by omega : a ≤ n))
    have h3 := Real.abs_exp_sub_one_le (x := (a : ℝ) / n) (by rw [abs_of_nonneg (by positivity)]; exact h2)
    rw [abs_of_nonneg (a := (a : ℝ) / n) (by positivity)] at h3
    have := (abs_le.1 h3).2
    calc _ ≤ _ := h1
      _ ≤ 1 + 2 * (a / n) := by linarith
      _ = _ := by ring
  have key : (rr n a : ℝ) * A = pp n * (Om T).card * B := by rw [mul_comm, ← e2, ← e3, ← e1]; ring
  have p0 : 0 ≤ pp n * (Om T).card := by unfold pp; positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ A0
    rw [key]; exact mul_le_mul_of_nonneg_left AB p0
  · refine le_of_mul_le_mul_right ?_ A0
    rw [key]
    calc _ ≤ pp n * (Om T).card * ((1 + 2 * a / n) * A) :=
          mul_le_mul_of_nonneg_left (BA.trans (mul_le_mul_of_nonneg_right pw A0.le)) p0
      _ = _ := by ring

/-- Prescribed edges can be added until all vertices are used. -/
lemma exists_valid : ∀ a ≤ n, ∃ T : Finset (Fin (2 * n) × Fin (2 * n)), Valid T ∧ T.card = a := by
  intro a
  induction a with
  | zero => intro _; exact ⟨∅, valid_empty, rfl⟩
  | succ a ih =>
    intro h
    obtain ⟨T, hT, hc⟩ := ih (by omega)
    have : 1 < (univ \ vt T).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_vt hT]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 this
    have hx := (mem_sdiff.1 hx).2
    exact ⟨insert (x, y) T, valid_insert hT hx (mem_sdiff.1 hy).2 hxy, by rw [card_insert_new hx, hc]⟩

/-- There are at most `(2n-1)!!` perfect matchings. -/
lemma card_Om_empty_le : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card ≤ ∏ i ∈ range n, (2 * n - 2 * i - 1) := by
  obtain ⟨T, hT, hc⟩ := exists_valid n le_rfl
  rw [← card_Om n T hT hc]
  have full : vt T = univ := eq_univ_of_card _ (by rw [card_vt hT, hc, Fintype.card_fin])
  have : (Om T).card ≤ 1 := card_le_one.2 fun σ hσ τ hτ => by
    obtain ⟨s1, s2⟩ := mem_Om.1 hσ
    obtain ⟨t1, t2⟩ := mem_Om.1 hτ
    ext1 v
    obtain ⟨e, he, q | q⟩ := mem_vt.1 (full ▸ mem_univ v : v ∈ vt T)
    · rw [← q, s2 e he, t2 e he]
    · have h1 := congrArg σ (s2 e he)
      have h2 := congrArg τ (t2 e he)
      rw [s1.2] at h1; rw [t1.2] at h2
      rw [← q, ← h1, ← h2]
  calc _ ≤ 1 * ∏ i ∈ range n, (2 * n - 2 * i - 1) := Nat.mul_le_mul_right _ this
    _ = _ := one_mul _

lemma wallis : ∀ n, 1 ≤ n → (∏ i ∈ range n, (2 * n - 2 * i - 1)) ^ 2 ≤ rr n 0 ^ 2 * (2 * n - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [rr]
  | succ n hn ih =>
    have e1 : ∏ i ∈ range (n + 1), (2 * (n + 1) - 2 * i - 1) = (2 * n + 1) * ∏ i ∈ range n, (2 * n - 2 * i - 1) := by
      rw [prod_range_succ', mul_comm]
      congr 1
      exact prod_congr rfl fun i _ => by omega
    have e2 : rr (n + 1) 0 = 2 * n * rr n 0 := by
      unfold rr
      obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      rw [pow_succ, Nat.factorial_succ]; ring
    rw [e1, e2, mul_pow]
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    have h2 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
    have h3 : 2 * (b + 1 + 1) - 1 = 2 * b + 3 := by omega
    rw [h2] at ih
    rw [h3]
    calc _ ≤ (2 * (b + 1) + 1) ^ 2 * (rr (b + 1) 0 ^ 2 * (2 * b + 1)) := Nat.mul_le_mul_left _ ih
      _ = rr (b + 1) 0 ^ 2 * ((2 * b + 3) * ((2 * b + 3) * (2 * b + 1))) := by ring
      _ ≤ rr (b + 1) 0 ^ 2 * ((2 * b + 3) * (2 * (b + 1)) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
      _ = _ := by ring

/-- `pp n ≥ 1 / √(2n)`. -/
theorem pp_lower (hn : 1 ≤ n) (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) : 1 ≤ pp n ^ 2 * (2 * n) := by
  have O0 : (0 : ℝ) < (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card := by exact_mod_cast card_pos.2 h0
  have h1 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card ^ 2 ≤ rr n 0 ^ 2 * (2 * n) :=
    (Nat.pow_le_pow_left card_Om_empty_le 2).trans ((wallis n hn).trans (Nat.mul_le_mul_left _ (by omega)))
  have h2 : ((Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card : ℝ) ^ 2 ≤ (rr n 0 : ℝ) ^ 2 * (2 * n) := by exact_mod_cast h1
  unfold pp
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact h2

lemma pp_pos (h0 : (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).Nonempty) : 0 < pp n := by
  have O0 : (0 : ℝ) < (Om (∅ : Finset (Fin (2 * n) × Fin (2 * n)))).card := by exact_mod_cast card_pos.2 h0
  have : (0 : ℝ) < rr n 0 := by unfold rr; positivity
  exact div_pos this O0

end
end CircularSchedules.Kernel
