module

public import Splitting.Relations

@[expose] public section

/-! # Relations that are additive up to few cells -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {X : Finset V} {G : Finset E}

/-- The value of a potential on a cell in terms of its star sums. -/
theorem potential_cell (hg : Geometry A n ρ q w) (β : V → ℝ) (f : E) :
    (q : ℝ) * cellSum A β f =
      (∑ v ∈ A f, starSum A (cellSum A β) v) - w * ∑ v, β v := by
  have h := hg.law.psi_letters β f
  rw [psi_expansion] at h
  simp only [cellSum] at h ⊢
  linarith

theorem potential_total (hg : Geometry A n ρ q w) (β : V → ℝ) :
    ∑ e, cellSum A β e = (ρ : ℝ) * ∑ v, β v := by
  simp only [cellSum, mul_sum]
  rw [← swap_stars A (fun _ v => β v)]
  exact sum_congr rfl fun v _ => by rw [sum_const, hg.reg v, nsmul_eq_mul]

theorem reserved_few (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G) :
    (univ \ active A X).card ≤ r ^ 48 := by
  calc
    _ ≤ X.card * X.card := reserved_card hg.three hg.linear X
    _ ≤ r ^ 24 * r ^ 24 := Nat.mul_le_mul hc.letters hc.letters
    _ = _ := by ring

/-- If j is the sum of a potential, zero outside the reserved letters, except on few
cells, the one-sided inequality holds. -/
theorem near_additive (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hG : G ⊆ active A X) {j : E → ℤ} {J : ℤ} {β₀ : V → ℝ} (h₀ : ∀ v ∉ X, β₀ v = 0)
    (hsum : (w : ℝ) * ∑ v, β₀ v = 3 * J) (Ξ : Finset E)
    (hΞ : ∀ e ∈ active A X, e ∉ G → e ∉ Ξ → (j e : ℝ) = cellSum A β₀ e)
    (hcard : Ξ.card * r ^ 8 ≤ n) : Absorbs A r ρ w X G j J := by
  intro b
  set D := active A X
  let β := β₀ - b
  let bad := Ξ ∪ (univ \ D)
  have hr : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have hr0 : (0 : ℝ) < r := by linarith
  have hρ : 0 < ρ := hg.degree_pos hs.n_pos
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hw : (0 : ℝ) < w := by exact_mod_cast hg.weight_pos
  have hw3 : (w : ℝ) ≤ 3 := by exact_mod_cast hg.weight_hi
  -- size of the exceptional set
  have hbad : 48 * bad.card * r ^ 3 ≤ q := by
    have h1 : bad.card ≤ Ξ.card + r ^ 48 :=
      (card_union_le _ _).trans (Nat.add_le_add_left (reserved_few hs hg hc) _)
    have h2 : bad.card * r ^ 8 ≤ 2 * n := by
      calc
        _ ≤ (Ξ.card + r ^ 48) * r ^ 8 := Nat.mul_le_mul_right _ h1
        _ = Ξ.card * r ^ 8 + r ^ 56 := by ring
        _ ≤ n + n := Nat.add_le_add hcard (hs.pow_le (by decide))
        _ = _ := by ring
    have h3 : 1000 ^ 5 ≤ r ^ 5 := Nat.pow_le_pow_left hs.large 5
    have h4 : bad.card * r ^ 3 * 1000 ^ 5 ≤ 2 * n := by
      calc
        _ ≤ bad.card * r ^ 3 * r ^ 5 := Nat.mul_le_mul_left _ h3
        _ = bad.card * r ^ 8 := by ring
        _ ≤ _ := h2
    have h5 := hg.degree_lo
    have h6 := hg.q_lo
    have h7 : 1000 ≤ n := hs.large.trans hs.r_le
    have h8 : 48 * bad.card * r ^ 3 = 48 * (bad.card * r ^ 3) := by ring
    omega
  let Y := room A X G j b
  have hY : 0 ≤ Y := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun _ _ => le_max_right _ _)
  have left : (3 * ρ / w : ℝ) * J - ρ * ∑ v, b v = ρ * ∑ v, β v := by
    simp only [β, Pi.sub_apply, sum_sub_distrib]
    have : (J : ℝ) = w * (∑ v, β₀ v) / 3 := by linarith
    rw [this]
    field_simp
  rw [left]
  have split (e : E) : cellSum A β e = cellSum A β₀ e - cellSum A b e := by
    simp [β, cellSum, sum_sub_distrib]
  have onG {e : E} (he : e ∈ G) : cellSum A β e = -cellSum A b e := by
    rw [split, show cellSum A β₀ e = 0 from sum_eq_zero fun v hv =>
      h₀ v (disjoint_left.mp (hc.avoid e he) hv), zero_sub]
  have neg : -Y ≤ ∑ e ∈ G, -cellSum A b e := by
    rw [sum_neg_distrib, neg_le_neg_iff]
    exact (sum_le_sum fun e _ => le_abs_self _).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _))
  have pos₂ : 0 ≤ ∑ e ∈ D \ G, max ((j e : ℝ) - cellSum A b e) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  have margin : 0 ≤ 1 / (2 * (r : ℝ) ^ 3) * Y := by positivity
  change _ ≤ _ + _ + 1 / (2 * (r : ℝ) ^ 3) * Y
  by_cases hS : ρ * ∑ v, β v ≤ -Y
  · linarith
  push Not at hS
  -- largest value of the potential on a cell
  have hE : (univ : Finset E).Nonempty := by
    rw [← card_pos, card_univ]
    have := hg.size_lo
    have := Nat.pow_pos (n := 2) hs.n_pos
    omega
  obtain ⟨f, _, hf⟩ := exists_max_image univ (cellSum A β) hE
  let B := max (cellSum A β f) 0
  have hB : 0 ≤ B := le_max_right _ _
  let g (e : E) : ℝ := (if e ∈ G then |cellSum A b e| else 0) +
    (if e ∈ D \ G then max ((j e : ℝ) - cellSum A b e) 0 else 0) + if e ∈ bad then B else 0
  have g0 (e : E) : 0 ≤ g e := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity
  have outside {e : E} (h₁ : e ∉ G) (h₂ : e ∉ bad) :
      e ∈ D \ G ∧ cellSum A β e = (j e : ℝ) - cellSum A b e := by
    simp only [bad, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at h₂
    exact ⟨mem_sdiff.mpr ⟨h₂.2, h₁⟩, by rw [split, hΞ e h₂.2 h₁ h₂.1]⟩
  have hgle (e : E) : cellSum A β e ≤ g e := by
    by_cases h₁ : e ∈ G
    · have hz : 0 ≤ (if e ∈ bad then B else 0) := by split_ifs <;> positivity
      simp only [g, h₁, if_true, mem_sdiff, not_true_eq_false, and_false, if_false, add_zero]
      rw [onG h₁]
      linarith [neg_le_abs (cellSum A b e)]
    · by_cases h₂ : e ∈ bad
      · have hz : 0 ≤ (if e ∈ D \ G then max ((j e : ℝ) - cellSum A b e) 0 else 0) := by
          split_ifs <;> positivity
        simp only [g, h₁, h₂, if_true, if_false, zero_add]
        linarith [hf e (mem_univ e), le_max_left (cellSum A β f) 0]
      · obtain ⟨h₃, h₄⟩ := outside h₁ h₂
        simp only [g, h₁, h₂, h₃, if_true, if_false, zero_add, add_zero]
        rw [h₄]
        exact le_max_left _ _
  have gtotal : ∑ e, g e = Y + bad.card * B := by
    simp only [g, sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset (subset_univ _),
      sum_const, nsmul_eq_mul]
    rfl
  have stars (v : V) : starSum A (cellSum A β) v ≤ Y + bad.card * B := by
    rw [← gtotal]
    exact (sum_le_sum fun e _ => hgle e).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => g0 e)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hc' : 48 * (bad.card : ℝ) * (r : ℝ) ^ 3 ≤ q := by exact_mod_cast hbad
  have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hc0 : (0 : ℝ) ≤ bad.card := Nat.cast_nonneg _
  have hqB : (q : ℝ) * B ≤ 12 * Y := by
    rcases le_total (cellSum A β f) 0 with h | h
    · rw [show B = 0 from max_eq_right h, mul_zero]
      positivity
    have hBf : B = cellSum A β f := max_eq_left h
    have h₁ := potential_cell hg β f
    have h₂ : (∑ v ∈ A f, starSum A (cellSum A β) v) ≤ 3 * (Y + bad.card * B) := by
      refine (sum_le_sum fun v _ => stars v).trans_eq ?_
      rw [sum_const, hg.three f, nsmul_eq_mul]
      norm_num
    have h₃ : -(w * ∑ v, β v) ≤ 3 * Y := by
      have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
      have h₄ : -Y ≤ ∑ v, β v := by
        by_contra! hlt
        nlinarith
      nlinarith
    rw [← hBf] at h₁
    have h₅ : 6 * (bad.card : ℝ) ≤ q := by nlinarith
    have h₆ := mul_le_mul_of_nonneg_right h₅ hB
    linarith
  have final : (bad.card : ℝ) * B ≤ 1 / (2 * (r : ℝ) ^ 3) * Y := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right hc' hB
    nlinarith
  rw [← potential_total hg β]
  have cells (e : E) : cellSum A β e ≤ (if e ∈ G then -cellSum A b e else 0) +
      (if e ∈ D \ G then max ((j e : ℝ) - cellSum A b e) 0 else 0) +
      if e ∈ bad then B else 0 := by
    by_cases h₁ : e ∈ G
    · have hz : 0 ≤ (if e ∈ bad then B else 0) := by split_ifs <;> positivity
      simp only [h₁, if_true, mem_sdiff, not_true_eq_false, and_false, if_false, add_zero]
      rw [onG h₁]
      linarith
    · simpa only [g, h₁, if_false] using hgle e
  refine (sum_le_sum fun e _ => cells e).trans ?_
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset (subset_univ _),
    sum_const, nsmul_eq_mul]
  linarith

end Splitting

end
