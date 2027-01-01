module

public import Splitting.Crossing.Charged
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Few cells have a small jump and cross charged cuts -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity

variable {n : ℕ} [NeZero n]

theorem cr_abs (u : ZMod n) (j : ℤ) (s : ZMod n) : (n : ℤ) * |cr u j s| ≤ |j| + n := by
  have h := cr_mul u j s
  have h₁ : ((u - s).val : ℤ) < n := by exact_mod_cast ZMod.val_lt (u - s)
  have h₂ : ((u - (j : ZMod n) - s).val : ℤ) < n := by
    exact_mod_cast ZMod.val_lt (u - (j : ZMod n) - s)
  have h₃ : (0 : ℤ) ≤ ((u - s).val : ℤ) := Int.natCast_nonneg _
  have h₄ : (0 : ℤ) ≤ ((u - (j : ZMod n) - s).val : ℤ) := Int.natCast_nonneg _
  have h₅ : (n : ℤ) * |cr u j s| = |(n : ℤ) * cr u j s| := by
    rw [abs_mul, abs_of_pos (pos (n := n))]
  rw [h₅, h]
  have h₆ := le_abs_self j
  have h₇ := neg_abs_le j
  rw [abs_le]
  constructor <;> linarith

theorem val_sub_nat (u : ZMod n) {a : ℕ} (h : a ≤ u.val) : (u - a).val = u.val - a := by
  have he : u - a = ((u.val - a : ℕ) : ZMod n) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
  rw [he, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]

/-- A crossing by a short jump happens near the label. -/
theorem cr_near {u s : ZMod n} {j : ℤ} {l : ℕ} (hj : |j| < l) (h : cr u j s ≠ 0) :
    ∃ k : ℤ, |k| ≤ l ∧ u = s + k := by
  have hm := cr_mul u j s
  rcases lt_trichotomy j 0 with hj' | rfl | hj'
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    have hja : j = -(a : ℤ) := by omega
    subst hja
    set v := u - ((-(a : ℤ) : ℤ) : ZMod n) - s with hv
    by_cases hc : a ≤ v.val
    · exfalso
      have h₁ := val_sub_nat v hc
      have h₂ : u - s = v - a := by rw [hv]; push_cast; ring
      rw [h₂, h₁] at hm
      have h₃ : (n : ℤ) * cr u (-(a : ℤ)) s = 0 := by
        rw [hm]
        omega
      exact h ((mul_eq_zero.mp h₃).resolve_left (pos (n := n)).ne')
    · refine ⟨v.val - a, ?_, ?_⟩
      · rw [abs_neg, Nat.abs_cast] at hj
        rw [abs_le]
        omega
      · push_cast
        rw [ZMod.natCast_zmod_val, hv]
        push_cast
        ring
  · simp at h
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj'.le
    by_cases hc : a ≤ (u - s).val
    · exfalso
      have h₁ := val_sub_nat (u - s) hc
      have h₂ : u - (((a : ℤ)) : ZMod n) - s = (u - s) - a := by push_cast; ring
      rw [h₂, h₁] at hm
      have h₃ : (n : ℤ) * cr u a s = 0 := by
        rw [hm]
        omega
      exact h ((mul_eq_zero.mp h₃).resolve_left (pos (n := n)).ne')
    · refine ⟨(u - s).val, ?_, ?_⟩
      · rw [Nat.abs_cast] at hj ⊢
        omega
      · push_cast
        rw [ZMod.natCast_zmod_val]
        ring

namespace Labels

variable {E : Type} [Fintype E] (d : Labels E n) {a b c : Fin 3} {R K : ℕ}

/-- Labels within distance l of a charged cut. -/
def nearCuts (R l : ℕ) (a : Fin 3) : Finset (ZMod n) :=
  (d.charged R a ×ˢ Icc (-(l : ℤ)) l).image fun z => z.1 + (z.2 : ZMod n)

/-- Letters with such a label. -/
def nearLetters (R l : ℕ) (a : Fin 3) : Finset (Fin n) :=
  univ.filter fun v => d.ψ a v ∈ d.nearCuts R l a

theorem nearLetters_card {μ : ℕ} (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (R l : ℕ) (a : Fin 3)
    (hμ : ∀ t, (univ.filter fun x => d.ψ a x = t).card ≤ μ) :
    (d.nearLetters R l a).card ≤ R * K * (2 * l + 1) * μ := by
  have h₁ : (d.nearCuts R l a).card ≤ R * K * (2 * l + 1) := by
    refine card_image_le.trans ?_
    rw [card_product, Int.card_Icc]
    exact Nat.mul_le_mul (d.charged_card hK R a) (by omega)
  have h₂ : d.nearLetters R l a ⊆
      (d.nearCuts R l a).biUnion fun t => univ.filter fun x => d.ψ a x = t := by
    intro v hv
    exact mem_biUnion.mpr ⟨_, (mem_filter.mp hv).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card h₂).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun t _ => hμ t).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ h₁

theorem part_near {l : ℕ} {e : E} (hl : |d.j e| < l) (h : d.part R a e ≠ 0) :
    d.p a e ∈ d.nearLetters R l a := by
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k, hk, he⟩ := cr_near hl hne
  obtain ⟨h₁, h₂⟩ := abs_le.mp hk
  exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(s, k),
    mem_product.mpr ⟨hs, mem_Icc.mpr ⟨h₁, h₂⟩⟩, he.symm⟩⟩

/-- Cells with both letters in prescribed sets. -/
theorem cells_card (h : a ≠ b) (U W : Finset (Fin n)) (F : Finset E)
    (hF : ∀ e ∈ F, d.p a e ∈ U ∧ d.p b e ∈ W) : F.card ≤ U.card * W.card := by
  rw [← card_product]
  exact card_le_card_of_injOn (fun e => (d.p a e, d.p b e))
    (fun e he => mem_product.mpr (hF e he)) (d.hp a b h).1.injOn

/-- The part is at most the number of charged cuts, up to full turns. -/
theorem part_turns (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (R : ℕ) (a : Fin 3) (e : E) :
    (n : ℤ) * |d.part R a e| ≤ (R * K : ℕ) * (|d.j e| + n) := by
  have hc : ((d.charged R a).card : ℤ) ≤ (R * K : ℕ) := by
    exact_mod_cast d.charged_card hK R a
  calc
    _ ≤ (n : ℤ) * ∑ s ∈ d.charged R a, |d.at_ a e s| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pos (n := n)).le
    _ = ∑ s ∈ d.charged R a, (n : ℤ) * |d.at_ a e s| := mul_sum _ _ _
    _ ≤ ∑ _s ∈ d.charged R a, (|d.j e| + n) := sum_le_sum fun s _ => cr_abs _ _ s
    _ = (d.charged R a).card * (|d.j e| + n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-- Sum of the parts over a set with few cells of short jump. -/
theorem sum_part (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (R : ℕ) {l m : ℕ} (hl : 0 < l)
    (a : Fin 3) (F : Finset E) (hF : (F.filter fun e => |d.j e| < l).card ≤ m) :
    (l : ℤ) * ∑ e ∈ F, |d.part R a e| ≤
      (R * K : ℕ) * (l * K + n * K) + l * (l * m) := by
  rw [← sum_filter_add_sum_filter_not F (fun e => |d.j e| < l), mul_add, add_comm]
  apply add_le_add
  · let B := F.filter fun e => ¬ |d.j e| < l
    have hB : (l : ℤ) * B.card ≤ n * K := by
      calc
        _ = ∑ _e ∈ B, (l : ℤ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ B, |d.j e| := sum_le_sum fun e he => not_lt.mp (mem_filter.mp he).2
        _ ≤ ∑ e, |d.j e| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
        _ ≤ _ := by exact_mod_cast hK
    have hj : ∑ e ∈ B, |d.j e| ≤ n * K := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans ?_
      exact_mod_cast hK
    have h₁ : (n : ℤ) * ∑ e ∈ B, |d.part R a e| ≤ (R * K : ℕ) * (n * K + n * B.card) := by
      rw [mul_sum]
      refine (sum_le_sum fun e _ => d.part_turns hK R a e).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    apply le_of_mul_le_mul_left _ (pos (n := n))
    calc
      _ = (l : ℤ) * ((n : ℤ) * ∑ e ∈ B, |d.part R a e|) := by ring
      _ ≤ l * ((R * K : ℕ) * (n * K + n * B.card)) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = n * ((R * K : ℕ) * (l * K + l * B.card)) := by ring
      _ ≤ _ := by gcongr
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ ≤ ∑ _e ∈ F with |d.j _e| < l, (l : ℤ) :=
        sum_le_sum fun e he => (d.part_abs e).trans (mem_filter.mp he).2.le
      _ = l * (F.filter fun e => |d.j e| < l).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr

end Labels

end Splitting.Crossing
