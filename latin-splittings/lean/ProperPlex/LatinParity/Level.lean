module

public import ProperPlex.LatinParity.Statement
import Mathlib.Tactic.Ring

/-! # A large atom forces a common annihilator for almost-periods -/

@[expose] public section

namespace ProperPlex.LatinParity

open Finset

/-- A growing sequence of nonempty sets cannot gain a point at every step
when the last set has cardinality at most the number of steps. -/
theorem plateau {α : Type} (S : ℕ → Finset α) {m : ℕ}
    (h₀ : (S 0).Nonempty) (hmono : ∀ s, S s ⊆ S (s + 1))
    (hsize : (S m).card ≤ m) : ∃ s < m, S s = S (s + 1) := by
  by_contra! h
  have grow (s : ℕ) (hs : s ≤ m) : s < (S s).card := by
    induction s with
    | zero => exact card_pos.mpr h₀
    | succ s ih =>
      have he := h s hs
      have := ih (by omega)
      have ht : (S s).card < (S (s + 1)).card :=
        lt_of_not_ge (fun hc => he (eq_of_subset_of_card_le (hmono s) hc))
      omega
  exact (not_lt.mpr hsize) (grow m le_rfl)

variable {n : ℕ} [NeZero n]

/-- Summing a set stable under translation shows the cardinality kills
the translation vector. Taking the gcd with the modulus preserves this. -/
theorem kill_translation (S : Finset (ZMod n)) (a : ZMod n)
    (ht : ∀ t ∈ S, t + a ∈ S) : (Nat.gcd S.card n : ZMod n) * a = 0 := by
  have hi : Function.Injective (fun t : ZMod n => t + a) :=
    fun _ _ h => add_right_cancel h
  have he : S.image (fun t => t + a) = S := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective S hi).ge
    intro u hu
    obtain ⟨t, h, rfl⟩ := mem_image.mp hu
    exact ht t h
  have hsum : (∑ t ∈ S, t) + S.card • a = ∑ t ∈ S, t := by
    calc
      _ = ∑ t ∈ S, (t + a) := by rw [sum_add_distrib, sum_const]
      _ = ∑ u ∈ S.image (fun t => t + a), u := by rw [sum_image hi.injOn]
      _ = _ := by rw [he]
  have hk : S.card • a = 0 := add_left_cancel (hsum.trans (add_zero _).symm)
  rw [← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  apply Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hk)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- A single high level supplies a small odd multiplier for all shifts
under which the mass function drops by at most twice the tolerance. -/
theorem stable_level (μ : ZMod n → ℕ) (hμ : (∑ t, μ t) ≤ n) {L : ℕ}
    (hn : (2 * L) ^ 3 < n) (ho : Odd n) (x : ZMod n) (hx : n < L * μ x) :
    ∃ N : ℕ, Odd N ∧ N ≤ 2 * L ∧ ∀ a : ZMod n,
      (∀ t, μ t ≤ μ (t + a) + 2 * L) → (N : ZMod n) * a = 0 := by
  let S (s : ℕ) : Finset (ZMod n) := {t | μ x ≤ μ t + 2 * L * s}
  have mem (s : ℕ) (t : ZMod n) : t ∈ S s ↔ μ x ≤ μ t + 2 * L * s := by simp [S]
  have hne (s : ℕ) : (S s).Nonempty := ⟨x, (mem s x).mpr (Nat.le_add_right _ _)⟩
  have hmono (s : ℕ) : S s ⊆ S (s + 1) := by
    intro t ht
    rw [mem] at ht ⊢
    rw [Nat.mul_succ]
    omega
  have point (t : ZMod n) (ht : t ∈ S (2 * L)) : n ≤ 2 * L * μ t := by
    have hc := Nat.mul_le_mul_left (2 * L) ((mem _ _).mp ht)
    rw [mul_add, show 2 * L * (2 * L * (2 * L)) = (2 * L) ^ 3 by ring,
      mul_assoc 2 L (μ x)] at hc
    omega
  have size : (S (2 * L)).card ≤ 2 * L := by
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos n)
    calc
      _ = ∑ _t ∈ S (2 * L), n := by simp
      _ ≤ ∑ t ∈ S (2 * L), 2 * L * μ t := sum_le_sum point
      _ ≤ ∑ t, 2 * L * μ t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 * L * n := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hμ
  obtain ⟨s, hs, he⟩ := plateau S (hne 0) hmono size
  have hle : (S s).card ≤ 2 * L := by
    apply le_trans (card_le_card ?_) size
    intro t ht
    rw [mem] at ht ⊢
    exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs.le) _)
  refine ⟨Nat.gcd (S s).card n, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Nat.gcd_dvd_right (S s).card n
    rw [hr] at ho
    exact (Nat.odd_mul.mp ho).1
  · exact (Nat.le_of_dvd (card_pos.mpr (hne s)) (Nat.gcd_dvd_left _ _)).trans hle
  · intro a ha
    apply kill_translation
    intro t ht
    rw [he, mem, Nat.mul_succ]
    have := (mem s t).mp ht
    have := ha t
    omega

end ProperPlex.LatinParity
