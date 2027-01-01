module

public import Splitting.Spread

@[expose] public section

/-! # Potentials that agree with a remainder off few cells -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {X : Finset V} {G : Finset E}

/-- The total of the potential is determined by one retained cell with exact stars. -/
theorem total_of_exact (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    {j : E → ℤ} {J : ℤ} (hstar : ∀ v, starSum A j v = J) (hj : ∀ e ∈ G, j e = 0)
    {β₀ : V → ℝ} (h₀ : ∀ v ∉ X, β₀ v = 0) (Ξ : Finset E)
    (hΞ : ∀ e ∈ active A X, e ∉ G → e ∉ Ξ → (j e : ℝ) = cellSum A β₀ e)
    (hcard : Ξ.card * r ^ 8 ≤ n) : (w : ℝ) * ∑ v, β₀ v = 3 * J := by
  let Y := Ξ.biUnion A
  have hY : Y.card ≤ 3 * Ξ.card := by
    refine card_biUnion_le.trans ?_
    rw [sum_const_nat fun e _ => hg.three e, mul_comm]
  have hex : ∃ f ∈ G, Disjoint (A f) Y := by
    by_contra! hbad
    have hsub : G ⊆ Y.biUnion (star A) := by
      intro f hf
      obtain ⟨v, hv, hy⟩ := not_disjoint_iff.mp (hbad f hf)
      exact mem_biUnion.mpr ⟨v, hy, mem_star.mpr hv⟩
    have h₁ : G.card ≤ 3 * Ξ.card * n := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      rw [sum_const_nat fun v _ => hg.reg v]
      exact Nat.mul_le_mul hY hg.degree_hi
    have h₂ := hg.many_retained hs hc.loss
    have h₃ : Ξ.card ≤ n := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs.r_pos)).trans hcard
    have h₄ : n ^ 2 ≤ 9 * Fintype.card E := hg.size_lo
    have h₅ := card_sdiff_add_card_eq_card (subset_univ G)
    rw [card_univ] at h₅
    have h₆ : 1000 ≤ r ^ 8 := hs.large.trans (Nat.le_self_pow (by decide) r)
    have h₇ : 1000 * (Ξ.card * n) ≤ n ^ 2 := by
      calc
        _ = Ξ.card * 1000 * n := by ring
        _ ≤ Ξ.card * r ^ 8 * n := by gcongr
        _ ≤ n * n := Nat.mul_le_mul_right _ hcard
        _ = _ := by ring
    have h₈ : 1000 * (n * r ^ 25) ≤ n ^ 2 := by
      calc
        _ = n * (1000 * r ^ 25) := by ring
        _ ≤ n * n := Nat.mul_le_mul_left _ (hs.pow_budget hs.large (by decide))
        _ = _ := by ring
    have h₉ := hc.loss
    have h₁₀ : 3 * Ξ.card * n = 3 * (Ξ.card * n) := by ring
    have h₁₁ : 0 < n ^ 2 := Nat.pow_pos hs.n_pos
    omega
  obtain ⟨f, hf, hdis⟩ := hex
  have hfX := hc.avoid f hf
  have exact_star (v : V) (hv : v ∈ A f) : starSum A (cellSum A β₀) v = J := by
    rw [← hstar v, starSum, starSum, Int.cast_sum]
    refine sum_congr rfl fun e he => ?_
    have hvX : v ∉ X := disjoint_left.mp hfX hv
    by_cases heG : e ∈ G
    · rw [hj e heG, Int.cast_zero]
      exact sum_eq_zero fun u hu => h₀ u (disjoint_left.mp (hc.avoid e heG) hu)
    · refine (hΞ e (mem_active.mpr fun h => hvX (h (mem_star.mp he))) heG fun h => ?_).symm
      exact disjoint_left.mp hdis hv (mem_biUnion.mpr ⟨e, h, mem_star.mp he⟩)
  have h := potential_cell hg β₀ f
  rw [show cellSum A β₀ f = 0 from sum_eq_zero fun u hu => h₀ u (disjoint_left.mp hfX hu),
    sum_congr rfl exact_star, sum_const, hg.three f, nsmul_eq_mul, mul_zero, Nat.cast_ofNat] at h
  linarith

theorem absorbs_of_exact (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hG : G ⊆ active A X) {j : E → ℤ} {J : ℤ} (hstar : ∀ v, starSum A j v = J)
    (hj : ∀ e ∈ G, j e = 0) {β₀ : V → ℝ} (h₀ : ∀ v ∉ X, β₀ v = 0) (Ξ : Finset E)
    (hΞ : ∀ e ∈ active A X, e ∉ G → e ∉ Ξ → (j e : ℝ) = cellSum A β₀ e)
    (hcard : Ξ.card * r ^ 8 ≤ n) : Absorbs A r ρ w X G j J :=
  near_additive hs hg hc hG h₀ (total_of_exact hs hg hc hstar hj h₀ Ξ hΞ hcard) Ξ hΞ hcard

/-- Normalization of a potential on the reserved letters, with the correction. -/
theorem normalize (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (b : V → ℝ) : ∃ β : V → ℝ, (∀ v ∉ X, β v = b v) ∧
      (∑ e, |cellSum A β e|) ≤ 2 * ∑ e ∈ G, |cellSum A b e| := by
  have clear_pos (x : V) : (clear A X x).Nonempty := by
    rw [← card_pos]
    have h₁ := crossed_card hg X x
    have h₂ := card_sdiff_add_card_eq_card (show clear A X x ⊆ star A x from filter_subset _ _)
    rw [hg.reg x] at h₂
    have h₃ : X.card * 1000 ≤ n := by
      calc
        _ ≤ r ^ 24 * r := Nat.mul_le_mul hc.letters hs.large
        _ = r ^ 25 := by ring
        _ ≤ _ := hs.pow_le (by decide)
    have h₄ := hg.degree_lo
    have h₅ : 1000 ≤ n := hs.large.trans hs.r_le
    omega
  let others (x : V) (e : E) : ℝ := ∑ v ∈ (A e).erase x, b v
  let β (v : V) : ℝ := if v ∈ X then
    -(∑ e ∈ clear A X v, others v e) / (clear A X v).card else b v
  have off (v : V) (hv : v ∉ X) : β v = b v := if_neg hv
  refine ⟨β, off, ?_⟩
  have cell (x : V) (hx : x ∈ X) (e : E) (he : e ∈ clear A X x) :
      cellSum A β e = β x + others x e := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp he
    rw [cellSum, ← add_sum_erase _ _ (mem_star.mp h₁)]
    congr 1
    refine sum_congr rfl fun v hv => off v fun hvX => ?_
    exact (mem_erase.mp hv).1 (h₂ v (mem_erase.mp hv).2 hvX)
  have zero (x : V) (hx : x ∈ X) : ∑ e ∈ clear A X x, cellSum A β e = 0 := by
    rw [sum_congr rfl (cell x hx), sum_add_distrib, sum_const, nsmul_eq_mul]
    have hn : ((clear A X x).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (clear_pos x)).ne'
    simp only [β, hx, if_true]
    field_simp
    ring
  refine (spread hs hg hc β zero).trans_eq ?_
  congr 1
  refine sum_congr rfl fun e he => ?_
  congr 1
  exact sum_congr rfl fun v hv => off v (disjoint_left.mp (hc.avoid e he) hv)

/-- A potential and its normalization differ by the letters of X only. -/
theorem normalize_cell {b β : V → ℝ} (h : ∀ v ∉ X, β v = b v) (e : E) :
    cellSum A b e = cellSum A β e + ∑ x ∈ A e, if x ∈ X then b x - β x else 0 := by
  rw [cellSum, cellSum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · ring
  · rw [h v hv, add_zero]

end Splitting

end
