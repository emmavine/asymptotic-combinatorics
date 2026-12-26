module

public import Spectre.Steps

/-!
# Exponential moments from the spread property

For `W ≥ 0` supported on at most `n / 2` columns in each row,
`E exp (∑_{(r,c,s) ∈ L} W r c s) ≤ exp ((4 / n) ∑_{r,c,s} (exp (W r c s) - 1))`.
-/

@[expose] public section


namespace Spectre.Heavy

open Finset Equiv Intercalates Discrepancy
open scoped Classical

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {d : ℕ}

/-- One matching: a product over columns, one column at a time. -/
theorem sum_prod_le (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) {g : Fin n → Fin n → ℝ} (g0 : ∀ c s, 0 ≤ g c s)
    (Y : Finset (Fin n)) : ∀ A B : Finset (Fin n), A.card = B.card → n + 2 * Y.card ≤ 2 * A.card → Y ⊆ A →
      ∑ σ ∈ pms G A B, ∏ c ∈ Y, (1 + g c (σ c)) ≤ (∏ c ∈ Y, (1 + 4 / n * ∑ s, g c s)) * (pms G A B).card := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  induction Y using Finset.induction_on with
  | empty => intro A B _ _ _; simp
  | insert a Y ha ih =>
    intro A B card size sub
    rw [card_insert_of_notMem ha] at size
    have aA : a ∈ A := sub (mem_insert_self _ _)
    set Q : ℝ := ∏ c ∈ Y, (1 + 4 / n * ∑ s, g c s) with hQ
    have Q0 : 0 ≤ Q := prod_nonneg fun c _ => by
      have := sum_nonneg fun s (_ : s ∈ (univ : Finset (Fin n))) => g0 c s
      positivity
    have fibre : ∀ b ∈ B.filter (G a), ∑ σ ∈ fib G A B a b, ∏ c ∈ insert a Y, (1 + g c (σ c)) ≤
        (1 + g a b) * (Q * (fib G A B a b).card) := by
      intro b hb
      obtain ⟨bB, gab⟩ := mem_filter.1 hb
      have e : ∑ σ ∈ fib G A B a b, ∏ c ∈ insert a Y, (1 + g c (σ c)) =
          (1 + g a b) * ∑ σ ∈ fib G A B a b, ∏ c ∈ Y, (1 + g c (σ c)) := by
        rw [mul_sum]
        refine sum_congr rfl fun σ hσ => ?_
        rw [prod_insert ha, (mem_filter.1 hσ).2]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [g0 a b])
      have sub' : Y ⊆ A.erase a := fun c hc =>
        mem_erase.2 ⟨fun e => ha (e ▸ hc), sub (mem_insert_of_mem hc)⟩
      have pos := card_pos.2 ⟨a, aA⟩
      have IH := ih (A.erase a) (B.erase b) (by rw [card_erase_of_mem aA, card_erase_of_mem bB, card])
        (by rw [card_erase_of_mem aA]; omega) sub'
      have F0 := factor_pos (B := B) (b := b) bB
      rw [sum_erase aA bB card gab (fun σ => ∏ c ∈ Y, (1 + g c (σ c)))
        (fun σ τ h => prod_congr rfl fun c hc => by rw [h c (sub' hc)]), card_erase_pms aA bB card gab,
        mul_left_comm] at IH
      exact le_of_mul_le_mul_left IH F0
    have total : ((pms G A B).card : ℝ) = ∑ b ∈ B.filter (G a), ((fib G A B a b).card : ℝ) := by
      have := sum_col (G := G) (B := B) aA (fun _ => 1)
      simpa using this
    have edge : ∀ b ∈ B.filter (G a), g a b * (fib G A B a b).card ≤ g a b * (4 / n * (pms G A B).card) := by
      intro b hb
      obtain ⟨bB, gab⟩ := mem_filter.1 hb
      exact mul_le_mul_of_nonneg_left (card_fib_le D aA bB gab (by omega) hd (by omega)) (g0 a b)
    have P0 : (0 : ℝ) ≤ (pms G A B).card := Nat.cast_nonneg _
    rw [sum_col aA, prod_insert ha, ← hQ]
    refine (sum_le_sum fibre).trans ?_
    have e : ∑ b ∈ B.filter (G a), (1 + g a b) * (Q * (fib G A B a b).card) =
        Q * ((pms G A B).card + ∑ b ∈ B.filter (G a), g a b * (fib G A B a b).card) := by
      rw [total, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [e, mul_comm (1 + 4 / (n : ℝ) * ∑ s, g a s) Q, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Q0
    have s1 := sum_le_sum edge
    rw [← sum_mul] at s1
    have s2 : ∑ b ∈ B.filter (G a), g a b ≤ ∑ s, g a s :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => g0 a s
    have s3 := mul_le_mul_of_nonneg_right s2 (show 0 ≤ 4 / (n : ℝ) * (pms G A B).card by positivity)
    have e2 : (1 + 4 / (n : ℝ) * ∑ s, g a s) * (pms G A B).card =
        (pms G A B).card + (∑ s, g a s) * (4 / n * (pms G A B).card) := by ring
    rw [e2]
    linarith

/-- One row. -/
theorem ex_exp_le {t : ℕ} (host : IsHost G n t) (hn : 1000 ≤ n) (ht : 1000 * t ≤ n) {W : Fin n → Fin n → ℝ}
    (W0 : ∀ c s, 0 ≤ W c s) {Y : Finset (Fin n)} (hY : 2 * Y.card ≤ n) (supp : ∀ c ∉ Y, ∀ s, W c s = 0) :
    ex G (fun σ => Real.exp (along W σ)) ≤ Real.exp (4 / n * ∑ c, ∑ s, (Real.exp (W c s) - 1)) := by
  have D : Deg G t := ⟨fun c => le_of_eq (host.col c), fun s => le_of_eq (host.sym s)⟩
  have g0 : ∀ c s, 0 ≤ Real.exp (W c s) - 1 := fun c s => by linarith [Real.add_one_le_exp (W c s), W0 c s]
  have h := sum_prod_le D hn ht g0 Y univ univ rfl (by rw [card_univ, Fintype.card_fin]; omega) (subset_univ _)
  have p : pms G univ univ = matchings G := by
    ext σ
    simp [mem_pms, matchings]
  have e : ∀ σ : Perm (Fin n), ∏ c ∈ Y, (1 + (Real.exp (W c (σ c)) - 1)) = Real.exp (along W σ) := by
    intro σ
    unfold along
    rw [Real.exp_sum]
    refine (prod_congr rfl fun c _ => by ring).trans (prod_subset (subset_univ Y) fun c _ hc => ?_)
    rw [supp c hc, Real.exp_zero]
  simp only [e] at h
  rw [p] at h
  have q : ∏ c ∈ Y, (1 + 4 / (n : ℝ) * ∑ s, (Real.exp (W c s) - 1)) ≤
      Real.exp (4 / n * ∑ c, ∑ s, (Real.exp (W c s) - 1)) := by
    rw [mul_sum, Real.exp_sum]
    calc _ ≤ ∏ c ∈ Y, Real.exp (4 / n * ∑ s, (Real.exp (W c s) - 1)) := by
          refine prod_le_prod₀ (fun c _ => ?_) fun c _ => ?_
          · have := sum_nonneg fun s (_ : s ∈ (univ : Finset (Fin n))) => g0 c s
            positivity
          · rw [add_comm]; exact Real.add_one_le_exp _
      _ = _ := prod_subset (subset_univ Y) fun c _ hc => by simp [supp c hc]
  unfold Intercalates.ex
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (h.trans ?_)
  exact mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)

/-- All rows. -/
theorem moment (hn : 1000 ≤ n) {W : ℕ → Fin n → Fin n → ℝ} (W0 : ∀ r c s, 0 ≤ W r c s) {Y : Finset (Fin n)}
    (hY : 2 * Y.card ≤ n) (supp : ∀ r, ∀ c ∉ Y, ∀ s, W r c s = 0) : ∀ k, 1000 * k ≤ n →
      (qKern n).E k (fun h => Real.exp (∑ r ∈ range k, along (W r) (row h r))) [] ≤
        Real.exp (4 / n * ∑ r ∈ range k, ∑ c, ∑ s, (Real.exp (W r c s) - 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Schedules.Kern.E_zero]
    simp
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    set q : ℝ := Real.exp (4 / n * ∑ c, ∑ s, (Real.exp (W k c s) - 1)) with hq
    have q0 : 0 ≤ q := (Real.exp_pos _).le
    have step : (qKern n).E (k + 1) (fun h => Real.exp (∑ r ∈ range (k + 1), along (W r) (row h r))) [] ≤
        (qKern n).E k (fun h => q * Real.exp (∑ r ∈ range k, along (W r) (row h r))) [] := by
      rw [Schedules.Kern.E_succ']
      refine E_mono_rect (T := k) (by omega) fun h len rect => ?_
      have host := isHost_of_rect rect
      rw [len] at host
      have ne : (nextSet h).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
      have m : ∑ a, (qKern n).p h a • Real.exp (∑ r ∈ range (k + 1), along (W r) (row (h ++ [a]) r)) =
          (qKern n).mean (fun a => Real.exp (∑ r ∈ range (k + 1), along (W r) (row (h ++ [a]) r))) h := rfl
      rw [m, mean_ex ne]
      have e : (fun a => Real.exp (∑ r ∈ range (k + 1), along (W r) (row (h ++ [a]) r))) =
          fun a => Real.exp (∑ r ∈ range k, along (W r) (row h r)) * Real.exp (along (W k) a) := by
        funext a
        have old : ∑ r ∈ range k, along (W r) (row (h ++ [a]) r) = ∑ r ∈ range k, along (W r) (row h r) :=
          sum_congr rfl fun r hr => by rw [row_append [a] (len.symm ▸ mem_range.1 hr)]
        have new : row (h ++ [a]) k = a := by
          unfold row
          rw [List.getD_eq_getElem _ _ (by simp [len]), List.getElem_append_right (by omega)]
          simp [len]
        rw [sum_range_succ, old, new, ← Real.exp_add]
      rw [e, ex_const_mul, mul_comm q]
      exact mul_le_mul_of_nonneg_left (ex_exp_le host hn (by omega) (W0 k) hY (supp k)) (Real.exp_pos _).le
    refine step.trans ?_
    rw [Schedules.Kern.E_mul]
    refine (mul_le_mul_of_nonneg_left IH q0).trans (le_of_eq ?_)
    rw [hq, ← Real.exp_add, sum_range_succ]
    congr 1; ring

end Spectre.Heavy
