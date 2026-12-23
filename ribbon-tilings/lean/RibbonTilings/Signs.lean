module

public import Mathlib

/-!
# The signs of the colours

Colour `c` is active at the times `≡ c (mod n)` and changes its sign each time.
-/

@[expose] public section

open Finset

namespace RibbonTilings

/-- The sign of colour `c` before step `j` (`true` is the sign `+` of the article). -/
def sgn (n j c : ℕ) : Bool := decide (c % 2 = 0) != decide (((j + (n - 1 - c)) / n) % 2 = 1)

private lemma act_eq {n j c : ℕ} (hn : 0 < n) (hc : c < n) :
    (j + (n - 1 - c)) / n = j / n + if c < j % n then 1 else 0 := by
  have h1 := Nat.mod_add_div j n
  have h2 := Nat.mod_lt j hn
  have e : j + (n - 1 - c) = (j % n + (n - 1 - c)) + n * (j / n) := by omega
  rw [e, Nat.add_mul_div_left _ _ hn, Nat.add_comm]
  congr 1
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le] <;> omega
  · exact Nat.div_eq_of_lt (by omega)

/-- The active colour changes its sign, the others keep theirs. -/
lemma sgn_succ {n j c : ℕ} (hn : 0 < n) (hc : c < n) :
    sgn n (j + 1) c = if c = j % n then !sgn n j c else sgn n j c := by
  have key : (j + 1 + (n - 1 - c)) / n = (j + (n - 1 - c)) / n + if c = j % n then 1 else 0 := by
    have e : j + 1 + (n - 1 - c) = j + (n - 1 - c) + 1 := by omega
    rw [e, Nat.succ_div]
    congr 1
    refine if_congr ?_ rfl rfl
    have h1 := Nat.mod_add_div j n
    have h2 := Nat.mod_lt j hn
    have e' : j + (n - 1 - c) + 1 = (j % n + (n - c)) + n * (j / n) := by omega
    rw [e', Nat.dvd_add_left (dvd_mul_right _ _)]
    constructor
    · rintro ⟨d, hd⟩
      have : d = 1 := by
        have h3 : 0 < n * d := by omega
        have h4 : n * d < n * 2 := by omega
        have h5 := Nat.pos_of_mul_pos_left h3
        have h6 := Nat.lt_of_mul_lt_mul_left h4
        omega
      subst this; omega
    · intro h
      exact ⟨1, by omega⟩
  unfold sgn
  rw [key]
  split_ifs with h
  · have : ∀ m : ℕ, decide ((m + 1) % 2 = 1) = !decide (m % 2 = 1) := by
      intro m
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
        simp [Nat.add_mod, h]
    rw [this]
    cases decide (c % 2 = 0) <;> cases decide ((j + (n - 1 - c)) / n % 2 = 1) <;> rfl
  · rw [add_zero]

lemma sgn_period {n j c : ℕ} (hn : 0 < n) : sgn n (j + 2 * n) c = sgn n j c := by
  unfold sgn
  have e : j + 2 * n + (n - 1 - c) = j + (n - 1 - c) + n * 2 := by omega
  rw [e, Nat.add_mul_div_left _ _ hn]
  simp [Nat.add_mod]

/-- Among the colours which are not active, the signs alternate. -/
lemma sgn_succAbove {p j : ℕ} (i : Fin p) (a : Fin (p + 1)) (ha : a.val = j % (p + 1)) :
    sgn (p + 1) j (a.succAbove i).val
      = (decide (i.val % 2 = 1) != decide ((j / (p + 1)) % 2 = 1)) := by
  unfold sgn
  rw [act_eq (Nat.succ_pos p) (a.succAbove i).isLt, ← ha]
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  all_goals simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢
  all_goals
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one (j / (p + 1)) with hq | hq <;>
    first
      | (exfalso; omega)
      | simp [Nat.add_mod, hi, hq]

/-- The active colour has each sign for half of a cycle of `2 n` steps. -/
lemma sum_cycle {n : ℕ} (hn : 0 < n) (f : Bool → ℝ) :
    ∑ j ∈ range (2 * n), f (sgn n j (j % n)) = n * (f true + f false) := by
  rw [two_mul, sum_range_add, ← sum_add_distrib]
  have h : ∀ i ∈ range n, f (sgn n i (i % n)) + f (sgn n (n + i) ((n + i) % n))
      = f true + f false := by
    intro i hi
    have hi' := mem_range.1 hi
    have e1 : sgn n i (i % n) = decide (i % 2 = 0) := by
      unfold sgn
      rw [Nat.mod_eq_of_lt hi']
      have : i + (n - 1 - i) = n - 1 := by omega
      rw [this, Nat.div_eq_of_lt (by omega)]
      simp
    have e2 : sgn n (n + i) ((n + i) % n) = !decide (i % 2 = 0) := by
      unfold sgn
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi']
      have : n + i + (n - 1 - i) = (n - 1) + n := by omega
      rw [this, Nat.add_div_right _ hn, Nat.div_eq_of_lt (by omega)]
      cases decide (i % 2 = 0) <;> rfl
    rw [e1, e2]
    cases decide (i % 2 = 0) <;> simp [add_comm]
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]

end RibbonTilings
