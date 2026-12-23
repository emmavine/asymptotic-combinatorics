module

public import RuskeySavage.Tools.Relay

@[expose] public section

/-!
# Two lower bounds for the spectral gap

The spectral gap appears only through `HasGap Y c`, an inequality between finite sums: no eigenvalue is
used. Passing from an inequality for the unweighted mean to `HasGap` costs the maximal degree
(`hasGap_of_poincare`).

* `gap_region`: the lemma on spectral gaps (i), `λ(Y') ≥ n^{-B} / (151 max r')`;
* `gap_relay`: the lemma on spectral gaps (ii), `λ(Y) ≥ n^{-C'} / max r`, `C' = 2C + ρ₀ + 5`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- From an unweighted Poincaré inequality on a set `S` of vertices to the spectral gap. `K` bounds the
degrees, which vanish outside `S`. -/
theorem hasGap_of_poincare {R : Finset (Sym2 α)} {Y : Sym2 α → ℝ} (hY : IsWeight R Y) {S : Finset α}
    (hS : ∀ v ∉ S, wdeg Y v = 0) {K c : ℝ} (hK : ∀ v, wdeg Y v ≤ K) (hc : 0 ≤ c)
    (hP : ∀ g : α → ℝ, ∃ a : ℝ, c * ∑ v ∈ S, (g v - a) ^ 2 ≤ energy Y g) : HasGap Y (c / K) := by
  intro g
  obtain ⟨a, ha⟩ := hP g
  have hE : 0 ≤ energy Y g := sum_nonneg fun e _ => mul_nonneg (hY.nonneg e) (sqDiff_nonneg g e)
  refine ⟨a, ?_⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨v₀⟩⟩
  · simpa using hE
  have hK0 : 0 ≤ K := (hY.wdeg_nonneg v₀).trans (hK v₀)
  rcases hK0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, zero_mul]; exact hE
  · have h1 : ∑ v, wdeg Y v * (g v - a) ^ 2 ≤ K * ∑ v ∈ S, (g v - a) ^ 2 := by
      rw [← sum_subset (subset_univ S) fun v _ hv => by rw [hS v hv, zero_mul], mul_sum]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hK v) (sq_nonneg _)
    calc c / K * ∑ v, wdeg Y v * (g v - a) ^ 2 ≤ c / K * (K * ∑ v ∈ S, (g v - a) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c * ∑ v ∈ S, (g v - a) ^ 2 := by field_simp
      _ ≤ _ := ha

lemma isWeight_restrictTo {R : Finset (Sym2 α)} {Y : Sym2 α → ℝ} (hY : IsWeight R Y)
    (S : Finset α) : IsWeight R (restrictTo Y S) := by
  classical
  constructor
  · intro e; unfold restrictTo; split_ifs <;> [exact hY.nonneg e; exact le_rfl]
  · intro e he; unfold restrictTo; split_ifs <;> [exact hY.off e he; rfl]

lemma wdeg_restrictTo_of_notMem (Y : Sym2 α → ℝ) {S : Finset α} {v : α} (hv : v ∉ S) :
    wdeg (restrictTo Y S) v = 0 := by
  unfold wdeg
  exact sum_eq_zero fun u _ => by rw [restrictTo_mk, if_neg fun h => hv h.1]

/-- **The lemma on spectral gaps (i)** (from the Poincaré inequality in a region). `Y` is a weight on the free edges,
at least `n^{-B}` on the free edges
of the region; `K` is any upper bound for the degrees of its restriction to the region. -/
theorem gap_region (hn : 1 ≤ n) {M : Finset (Sym2 (V n))} (hM : ∀ v, deg M v ≤ 1)
    {o : Option (Fin n)} (hc : InCase M o) (j : Bool) {Y : Sym2 (V n) → ℝ}
    (hY : IsWeight (freeE M) Y) {B : ℝ}
    (hlow : ∀ e ∈ freeHor M o, (∀ v ∈ e, v ∈ region o j) → (n : ℝ) ^ (-B) ≤ Y e) {K : ℝ}
    (hK : ∀ v, wdeg (restrictTo Y (region o j)) v ≤ K) :
    HasGap (restrictTo Y (region o j)) ((n : ℝ) ^ (-B) / (151 * K)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < (n : ℝ) ^ (-B) := Real.rpow_pos_of_pos hn0 _
  rw [show (n : ℝ) ^ (-B) / (151 * K) = (n : ℝ) ^ (-B) / 151 / K by rw [div_div]]
  refine hasGap_of_poincare (isWeight_restrictTo hY _)
    (fun v hv => wdeg_restrictTo_of_notMem Y hv) hK (by positivity) fun g => ⟨regMean o j g, ?_⟩
  have h1 := region_poincare hM hc j g
  have h2 : (n : ℝ) ^ (-B) * energy (restrictTo (indic (freeHor M o)) (region o j)) g ≤
      energy (restrictTo Y (region o j)) g := by
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sqDiff_nonneg g e)
    unfold restrictTo indic
    split_ifs with h3 h4
    · rw [mul_one]; exact hlow e h4 h3
    · rw [mul_zero]; exact hY.nonneg e
    · rw [mul_zero]
  calc (n : ℝ) ^ (-B) / 151 * ∑ v ∈ region o j, (g v - regMean o j g) ^ 2
      ≤ (n : ℝ) ^ (-B) / 151 *
        (151 * energy (restrictTo (indic (freeHor M o)) (region o j)) g) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (n : ℝ) ^ (-B) * energy (restrictTo (indic (freeHor M o)) (region o j)) g := by ring
    _ ≤ _ := h2

/-- **The lemma on spectral gaps (ii)** (from the relay lemma). `Y` is a weight on a graph `R` containing `H`, with
the same places,
and `Y ≥ Ω ≥ n^{-C}` on `H`; `K` is any upper bound for the degrees of `Y`. -/
theorem gap_relay {C : ℝ} {l₀ ρ₀ : ℕ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {j : Bool}
    {pos : α → V n} {H : Finset (Sym2 α)} {A : V n → Finset α}
    (h : RelayHyp C l₀ ρ₀ M o j pos H A) (hM : ∀ v, deg M v ≤ 1) (hC : 0 ≤ C) (hρ : 1 ≤ ρ₀)
    (hn7 : 7 ≤ n) (hn : (2 * l₀ + 1) * (2 * n) * (n + 1) ^ ρ₀ ≤ n ^ (ρ₀ + 2))
    {R : Finset (Sym2 α)} {Ω Y : Sym2 α → ℝ} (hY : IsWeight R Y)
    (hlow : ∀ e ∈ H, (n : ℝ) ^ (-C) ≤ Ω e) (hΩY : ∀ e ∈ H, Ω e ≤ Y e) {K : ℝ}
    (hK : ∀ v, wdeg Y v ≤ K) : HasGap Y ((n : ℝ) ^ (-(2 * C + ρ₀ + 5)) / K) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine hasGap_of_poincare (S := univ) hY (fun v hv => absurd (mem_univ v) hv) hK
    (Real.rpow_nonneg hn0.le _) fun g => ⟨(∑ q, g q) / Fintype.card α, ?_⟩
  have h1 := relay h hM hC hρ hn7 hn hY.nonneg (fun e he => (hlow e he).trans (hΩY e he)) g
  calc (n : ℝ) ^ (-(2 * C + ρ₀ + 5)) * ∑ p, (g p - (∑ q, g q) / Fintype.card α) ^ 2
      ≤ (n : ℝ) ^ (-(2 * C + ρ₀ + 5)) * ((n : ℝ) ^ (2 * C + ρ₀ + 5) * energy Y g) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn0.le _)
    _ = energy Y g := by
        rw [← mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, one_mul]

/-- **The relay lemma**, threshold for `l₀ = 4`, `ρ₀ = 2`: `n ≥ 20` suffices. -/
lemma relay_threshold_four_two (hn : 20 ≤ n) :
    (2 * 4 + 1) * (2 * n) * (n + 1) ^ 2 ≤ n ^ (2 + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  ring_nf
  nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le m]

end Combined.Proofs
