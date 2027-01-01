module

/- Adapted from ProperPlex/Colors/Cost.lean of the library ProperPlex. -/

public import Splitting.Port.Colors.Budget

/-! # A pointwise exponential majorant with small total cost -/

@[expose] public section

noncomputable section

namespace ProperPlex.Colors

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}
    {A : E → Finset V} {n r ρ q w : ℕ} {α η : ℝ} {k : Fin m → ℕ} {b : Fin m}
    {D G : Finset E} {X : Finset V} {p : E → Fin m → ℝ} {ok : ℕ → Prop}

/-- Only exceptional cells pay the additional constant. -/
def price (α η : ℝ) (G : Finset E) (e : E) : ℝ :=
  η / 2 + if e ∈ univ \ G then 1 / α else 0

theorem pointwise (ha : 0 < α) (hη : 0 < η) (hk : Splitting.Sizes α ρ ok k) (hρ : 0 < ρ)
    (hu : Budget α m r η) (hp : Law A n r ρ α k b D G p) (e : E) (i : Fin m) :
    p e i ≤ ((k i : ℝ) / ρ) * Real.exp (price α η G e) := by
  have hi := share_ge hk hρ i
  have hpos := ha.trans_le hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hpos.le)
  by_cases he : e ∈ G
  · simp only [price, mem_sdiff, he, not_true_eq_false, and_false, if_false, add_zero]
    have h := (abs_le.mp (hp.typical e he i)).2
    linarith only [h, hu.typical, mul_le_mul_of_nonneg_right hi hη.le]
  · simp only [price, mem_sdiff, mem_univ, he, not_false_eq_true, and_self, if_true]
    refine (hp.le_one e i).trans ?_
    have h : (1 : ℝ) ≤ ((k i : ℝ) / ρ) * (1 / α) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ ha).mpr (by simpa using hi)
    linarith only [h, hpos, mul_pos hpos hη]

theorem few_exceptions (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) : (univ \ G).card * r ≤ 9 * Fintype.card E := by
  calc
    _ ≤ n * r ^ 25 * r := Nat.mul_le_mul_right _ hc.loss
    _ = n * r ^ 26 := by ring
    _ ≤ n * n := Nat.mul_le_mul_left n (hs.pow_le (by decide))
    _ ≤ _ := by simpa [sq] using hg.size_lo

theorem total_price (ha : 0 < α) (hs : Scale n r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hu : Budget α m r η) :
    (∑ e, price α η G e) ≤ η * Fintype.card E := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hs.r_pos
  have hbad : ((univ \ G).card : ℝ) * r ≤ 9 * Fintype.card E := by
    exact_mod_cast few_exceptions hs hg hc
  have hsum : ((univ \ G).card : ℝ) * (1 / α) ≤ η * Fintype.card E / 2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ ha]
    apply le_of_mul_le_mul_right _ hr
    have hu' := mul_le_mul_of_nonneg_right hu.cost (Nat.cast_nonneg (α := ℝ) (Fintype.card E))
    linarith only [hbad, hu']
  unfold price
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset (subset_univ _),
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  linarith only [hsum]

end ProperPlex.Colors

end
