module

public import Splitting.Near

@[expose] public section

/-! # A potential is controlled by its values on retained cells

The potential is free on the reserved letters. They are normalized so that the cells
with a single reserved letter cancel. -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {n r ρ q w : ℕ} {X : Finset V} {G : Finset E}

/-- Cells through x whose other two letters are not reserved. -/
def clear (A : E → Finset V) (X : Finset V) (x : V) : Finset E :=
  (star A x).filter fun e => ∀ v ∈ A e, v ∈ X → v = x

/-- Sum of absolute values through a letter. -/
def absStar (A : E → Finset V) (β : V → ℝ) (v : V) : ℝ :=
  starSum A (fun e => |cellSum A β e|) v

/-- Value on a cell, bounded by star sums. -/
theorem potential_bound (hg : Geometry A n ρ q w) (hρ : 0 < ρ) (β : V → ℝ) (f : E) :
    (q : ℝ) * |cellSum A β f| ≤ (∑ v ∈ A f, |starSum A (cellSum A β) v|) +
      w / ρ * ∑ e, |cellSum A β e| := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have h := potential_cell hg β f
  have ht : (w : ℝ) * ∑ v, β v = w / ρ * ∑ e, cellSum A β e := by
    rw [potential_total hg β]
    field_simp
  rw [show (q : ℝ) * |cellSum A β f| = |(q : ℝ) * cellSum A β f| by
    rw [abs_mul, Nat.abs_cast], h, ht]
  refine (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ w / ρ)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem absStar_nonneg (β : V → ℝ) (v : V) : 0 ≤ absStar A β v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem star_le_absStar (β : V → ℝ) (v : V) :
    |starSum A (cellSum A β) v| ≤ absStar A β v := abs_sum_le_sum_abs _ _

theorem absStar_le (β : V → ℝ) (v : V) : absStar A β v ≤ ∑ e, |cellSum A β e| :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

theorem absStar_sum (hg : Geometry A n ρ q w) (β : V → ℝ) :
    ∑ v, absStar A β v = 3 * ∑ e, |cellSum A β e| := by
  unfold absStar
  rw [hg.three.sum_stars, nsmul_eq_mul, Nat.cast_ofNat]

/-- Any single cell. -/
theorem cell_le (hg : Geometry A n ρ q w) (hρ : 0 < ρ) (β : V → ℝ) (f : E) :
    (q : ℝ) * |cellSum A β f| ≤ (∑ v ∈ A f, absStar A β v) +
      w / ρ * ∑ e, |cellSum A β e| :=
  (potential_bound hg hρ β f).trans
    (add_le_add_left (sum_le_sum fun v _ => star_le_absStar β v) _)

/-- Other letters of the cells through x, each met at most once. -/
theorem others_le (hg : Geometry A n ρ q w) (x : V) (P : V → ℝ) (hP : ∀ v, 0 ≤ P v) :
    ∑ e ∈ star A x, ∑ v ∈ (A e).erase x, P v ≤ ∑ v, P v := by
  calc
    _ = ∑ e ∈ star A x, ∑ v ∈ A e, if v = x then 0 else P v := by
      refine sum_congr rfl fun e he => ?_
      rw [← add_sum_erase _ _ (mem_star.mp he), if_pos rfl, zero_add]
      exact sum_congr rfl fun v hv => (if_neg (mem_erase.mp hv).1).symm
    _ = ∑ v, ∑ e ∈ star A x with v ∈ A e, if v = x then 0 else P v :=
      swap_incidence A (star A x) _
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_const, nsmul_eq_mul]
      split_ifs with h
      · simpa using hP v
      · have hl : (((star A x).filter fun e => v ∈ A e).card : ℝ) ≤ 1 := by
          exact_mod_cast hg.linear x v (Ne.symm h)
        exact (mul_le_mul_of_nonneg_right hl (hP v)).trans_eq (one_mul _)

/-- Cells through a letter that meet another reserved letter. -/
theorem crossed_card (hg : Geometry A n ρ q w) (X : Finset V) (x : V) :
    (star A x \ clear A X x).card ≤ X.card := by
  have h := others_le hg x (fun v => if v ∈ X then (1 : ℝ) else 0)
    (fun v => by split_ifs <;> norm_num)
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ _), sum_const, nsmul_eq_mul,
    mul_one] at h
  have h' : ((star A x \ clear A X x).card : ℝ) ≤
      ∑ e ∈ star A x, ∑ v ∈ (A e).erase x, if v ∈ X then (1 : ℝ) else 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun e _ _ => sum_nonneg fun v _ => by split_ifs <;> norm_num)
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp he
    have : ∃ v ∈ A e, v ∈ X ∧ v ≠ x := by
      by_contra! hc
      exact h₂ (mem_filter.mpr ⟨h₁, hc⟩)
    obtain ⟨v, hv, hvx, hne⟩ := this
    refine le_trans ?_ (single_le_sum (f := fun v => if v ∈ X then (1 : ℝ) else 0)
      (fun v _ => by split_ifs <;> norm_num) (mem_erase.mpr ⟨hne, hv⟩))
    simp [hvx]
  exact_mod_cast h'.trans h

theorem ratio_bounds (hs : Scale n r) (hg : Geometry A n ρ q w) :
    (1 : ℝ) ≤ ρ ∧ (ρ : ℝ) ≤ 2 * q ∧ (n : ℝ) ≤ 4 * q ∧ (w : ℝ) ≤ 3 := by
  have h₁ := hg.degree_lo
  have h₂ := hg.q_lo
  have h₃ : 1000 ≤ n := hs.large.trans hs.r_le
  exact ⟨by exact_mod_cast (show 1 ≤ ρ by omega), by exact_mod_cast (show ρ ≤ 2 * q by omega),
    by exact_mod_cast (show n ≤ 4 * q by omega), by exact_mod_cast hg.weight_hi⟩

/-- A reserved letter whose clear cells cancel has a small star. -/
theorem reserved_star (hs : Scale n r) (hg : Geometry A n ρ q w) (β : V → ℝ) {x : V}
    (hx : x ∈ X) (hz : ∑ e ∈ clear A X x, cellSum A β e = 0) :
    (q : ℝ) * absStar A β x ≤ 30 * X.card * ∑ e, |cellSum A β e| := by
  obtain ⟨hρ, hρq, _, hw⟩ := ratio_bounds hs hg
  have hρ0 : 0 < ρ := by exact_mod_cast (show (0 : ℝ) < ρ by linarith)
  set S := ∑ e, |cellSum A β e| with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hq : (0 : ℝ) < q := by linarith
  have hX : (1 : ℝ) ≤ X.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have hQ : (w : ℝ) / ρ * S ≤ 3 * S := by
    refine mul_le_mul_of_nonneg_right ?_ S0
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hQ' : (ρ : ℝ) * (w / ρ * S) ≤ 3 * S := by
    rw [← mul_assoc, mul_div_cancel₀ _ (by linarith : (ρ : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right hw S0
  let rest := star A x \ clear A X x
  have hsub : clear A X x ⊆ star A x := filter_subset _ _
  have each (e : E) : (q : ℝ) * |cellSum A β e| ≤ 6 * S := by
    refine (cell_le hg hρ0 β e).trans ?_
    have : (∑ v ∈ A e, absStar A β v) ≤ 3 * S := by
      refine (sum_le_sum fun v _ => absStar_le β v).trans_eq ?_
      rw [sum_const, hg.three e, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have restsum : (q : ℝ) * ∑ e ∈ rest, |cellSum A β e| ≤ 6 * X.card * S := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => each e).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (rest.card : ℝ) ≤ X.card := by exact_mod_cast crossed_card hg X x
    nlinarith
  have starx : |starSum A (cellSum A β) x| ≤ ∑ e ∈ rest, |cellSum A β e| := by
    unfold starSum
    rw [← sum_sdiff hsub, hz, add_zero]
    exact abs_sum_le_sum_abs _ _
  have clearsum : (q : ℝ) * ∑ e ∈ clear A X x, |cellSum A β e| ≤
      ρ * (∑ e ∈ rest, |cellSum A β e|) + 6 * S := by
    rw [mul_sum]
    have step (e : E) (he : e ∈ clear A X x) : (q : ℝ) * |cellSum A β e| ≤
        (∑ e ∈ rest, |cellSum A β e|) + (∑ v ∈ (A e).erase x, absStar A β v) + w / ρ * S := by
      refine (potential_bound hg hρ0 β e).trans ?_
      rw [← add_sum_erase _ _ (mem_star.mp (hsub he))]
      have := sum_le_sum fun v (_ : v ∈ (A e).erase x) => star_le_absStar (A := A) β v
      linarith
    refine (sum_le_sum step).trans ?_
    have hcard : ((clear A X x).card : ℝ) ≤ ρ := by
      exact_mod_cast (card_le_card hsub).trans_eq (hg.reg x)
    have h₁ : ∑ e ∈ clear A X x, ∑ v ∈ (A e).erase x, absStar A β v ≤ 3 * S := by
      rw [hS, ← absStar_sum hg β]
      exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
        sum_nonneg fun v _ => absStar_nonneg β v).trans
        (others_le hg x _ (absStar_nonneg β))
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have r0 : 0 ≤ ∑ e ∈ rest, |cellSum A β e| := sum_nonneg fun _ _ => abs_nonneg _
    have h₂ := mul_le_mul_of_nonneg_right hcard r0
    have h₃ := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (w : ℝ) / ρ * S by positivity)
    linarith
  have hsplit : absStar A β x =
      (∑ e ∈ rest, |cellSum A β e|) + ∑ e ∈ clear A X x, |cellSum A β e| :=
    (sum_sdiff hsub).symm
  have r0 : 0 ≤ ∑ e ∈ rest, |cellSum A β e| := sum_nonneg fun _ _ => abs_nonneg _
  have h₄ := mul_le_mul_of_nonneg_right hρq r0
  rw [hsplit, mul_add]
  nlinarith

/-- Cells touching a set of letters, counted with their letters. -/
theorem sum_cover (X : Finset V) (g : E → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ e ∈ X.biUnion (star A), g e ≤ ∑ x ∈ X, ∑ e ∈ star A x, g e := by
  simp only [ProperPlex.star, sum_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun e he => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
      sum_nonneg fun x _ => by split_ifs <;> simp [hg])
  obtain ⟨x, hx, h⟩ := mem_biUnion.mp he
  refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ A e then g e else 0)
    (fun x _ => by split_ifs <;> simp [hg]) hx)
  simp [show x ∈ A e by simpa using h]

/-- The values on retained cells control the whole potential. -/
theorem spread (hs : Scale n r) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (β : V → ℝ) (hz : ∀ x ∈ X, ∑ e ∈ clear A X x, cellSum A β e = 0) :
    ∑ e, |cellSum A β e| ≤ 2 * ∑ e ∈ G, |cellSum A β e| := by
  obtain ⟨hρ, hρq, hnq, hw⟩ := ratio_bounds hs hg
  have hρ0 : 0 < ρ := by exact_mod_cast (show (0 : ℝ) < ρ by linarith)
  set S := ∑ e, |cellSum A β e| with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hr : (1000 : ℝ) ≤ r := by exact_mod_cast hs.large
  have hr3 : (1000 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
  have hq : (0 : ℝ) < q := by linarith
  -- powers of r are small against q
  have hpow (d : ℕ) (hd : d + 1 ≤ 1000) : 250 * (r : ℝ) ^ d ≤ q := by
    have h₁ : (r : ℝ) ^ (d + 1) ≤ n := by exact_mod_cast hs.pow_le hd
    have h₂ : 1000 * (r : ℝ) ^ d ≤ (r : ℝ) ^ (d + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    linarith
  have hQ : (w : ℝ) / ρ * S ≤ 3 * S / ρ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw S0) (by linarith)
  let bad := univ.filter fun e => e ∉ G ∧ Disjoint (A e) X
  have badcard : (bad.card : ℝ) ≤ n * (r : ℝ) ^ 25 := by
    have : bad.card ≤ n * r ^ 25 :=
      (card_le_card fun e he => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩).trans hc.loss
    exact_mod_cast this
  have degree_bad (v : V) : (((bad.filter fun e => v ∈ A e).card : ℕ) : ℝ) * (r : ℝ) ^ 3 ≤
      2 * n := by
    by_cases hv : v ∈ X
    · have : bad.filter (fun e => v ∈ A e) = ∅ := by
        refine filter_eq_empty_iff.mpr fun e he hve => ?_
        exact disjoint_left.mp (mem_filter.mp he).2.2 hve hv
      rw [this]
      simp
    · have h₁ : (bad.filter fun e => v ∈ A e).card ≤ (star A v \ G).card :=
        card_le_card fun e he => by
          obtain ⟨h₂, h₃⟩ := mem_filter.mp he
          exact mem_sdiff.mpr ⟨mem_star.mpr h₃, (mem_filter.mp h₂).2.1⟩
      exact_mod_cast (Nat.mul_le_mul_right _ h₁).trans (hc.outside v hv)
  have badsum : (q : ℝ) * ∑ e ∈ bad, |cellSum A β e| ≤ q / 8 * S := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => cell_le hg hρ0 β e).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, swap_incidence A bad (fun _ v => absStar A β v)]
    have h₁ : (r : ℝ) ^ 3 * ∑ v, ∑ e ∈ bad with v ∈ A e, absStar A β v ≤ 2 * n * (3 * S) := by
      rw [hS, ← absStar_sum hg β, mul_sum, mul_sum]
      refine sum_le_sum fun v _ => ?_
      rw [sum_const, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right (degree_bad v) (absStar_nonneg (A := A) β v)
      linarith
    have h₂ : ∑ v, ∑ e ∈ bad with v ∈ A e, absStar A β v ≤ q / 16 * S := by
      have h0 : 0 ≤ ∑ v, ∑ e ∈ bad with v ∈ A e, absStar A β v :=
        sum_nonneg fun v _ => sum_nonneg fun _ _ => absStar_nonneg β v
      have h₃ := mul_le_mul_of_nonneg_right hr3 h0
      have h₄ := mul_le_mul_of_nonneg_right hnq S0
      nlinarith
    have h₅ : (bad.card : ℝ) * (w / ρ * S) ≤ q / 16 * S := by
      have h₆ : (n : ℝ) ≤ 3 * ρ := by exact_mod_cast hg.degree_lo
      calc
        _ ≤ (n * (r : ℝ) ^ 25) * (3 * S / ρ) := mul_le_mul badcard hQ (by positivity)
          (by positivity)
        _ = (n / ρ) * (3 * (r : ℝ) ^ 25 * S) := by ring
        _ ≤ 3 * (3 * (r : ℝ) ^ 25 * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by linarith)]
          exact h₆
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (hpow 25 (by norm_num)) S0
          nlinarith
    linarith
  have touchsum : (q : ℝ) * ∑ x ∈ X, absStar A β x ≤ q / 8 * S := by
    rw [mul_sum]
    refine (sum_le_sum fun x hx => reserved_star hs hg β hx (hz x hx)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hX : (X.card : ℝ) ≤ (r : ℝ) ^ 24 := by exact_mod_cast hc.letters
    have hX2 : (X.card : ℝ) * X.card ≤ (r : ℝ) ^ 48 := by
      calc
        _ ≤ (r : ℝ) ^ 24 * (r : ℝ) ^ 24 := mul_le_mul hX hX (by positivity) (by positivity)
        _ = _ := by ring
    have h₁ := mul_le_mul_of_nonneg_right hX2 S0
    have h₂ := mul_le_mul_of_nonneg_right (hpow 48 (by norm_num)) S0
    nlinarith
  have cover : S ≤ (∑ e ∈ G, |cellSum A β e|) + (∑ e ∈ bad, |cellSum A β e|) +
      ∑ x ∈ X, absStar A β x := by
    have hsub : (univ : Finset E) ⊆ (G ∪ bad) ∪ X.biUnion (star A) := by
      intro e _
      by_cases h₁ : e ∈ G
      · exact mem_union_left _ (mem_union_left _ h₁)
      by_cases h₂ : Disjoint (A e) X
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h₁, h₂⟩))
      obtain ⟨v, hv, hx⟩ := not_disjoint_iff.mp h₂
      exact mem_union_right _ (mem_biUnion.mpr ⟨v, hx, mem_star.mpr hv⟩)
    have nn : ∀ e, 0 ≤ |cellSum A β e| := fun _ => abs_nonneg _
    have union (P Q : Finset E) : ∑ e ∈ P ∪ Q, |cellSum A β e| ≤
        (∑ e ∈ P, |cellSum A β e|) + ∑ e ∈ Q, |cellSum A β e| := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun e _ => nn e)
    have bi : ∑ e ∈ X.biUnion (star A), |cellSum A β e| ≤ ∑ x ∈ X, absStar A β x := by
      exact sum_cover X _ nn
    exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => nn e).trans
      ((union _ _).trans (add_le_add (union _ _) bi))
  have h₁ : ∑ e ∈ bad, |cellSum A β e| ≤ S / 8 := by
    have := badsum
    nlinarith
  have h₂ : ∑ x ∈ X, absStar A β x ≤ S / 8 := by
    nlinarith
  linarith

end Splitting

end
