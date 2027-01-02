module

public import Duplex.Gains.Sector

@[expose] public section

/-!
# The terms of a sector

`term μ u lam K (j, h)` is the part of the sector with `j` triples and `h` pairs. A sector is the sum of its terms, and the terms are
dominated by a summable family which does not depend on the order.
-/

namespace Duplex.Compare
open Finset NearTransversals Duplex.Words Duplex.Scales Duplex.Pairs Duplex.Gains
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ}

/-- The sum over the words of `j` triples, with `h` pairs. -/
def wordSum (μ : Triple m → ℝ) (u : Point m) (lam : ℝ) (K j h : ℕ) : ℂ :=
  ∑ f : Fin j → Box m, (∏ t, (probability (table μ) (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))) * rows (table μ) (scaled u) lam K h f

/-- The part of the sector with `z.1` triples and `z.2` pairs. -/
def term (μ : Triple m → ℝ) (u : Point m) (lam : ℝ) (K : ℕ) (z : ℕ × ℕ) : ℂ :=
  if 3 * z.1 + 2 * z.2 ≤ K then
    allPhases (scaled u) * ((m.choose (z.1 + z.2) * (z.1 + z.2).choose z.1 * z.2.factorial : ℂ) * (lam : ℂ) ^ (m - (z.1 + z.2)) *
      (-1) ^ z.1 / m ^ z.2 * wordSum μ u lam K z.1 z.2) else 0

theorem term_sum {μ : Triple m → ℝ} {u : Point m} {lam : ℝ} {K : ℕ} (hf : NearTransversals.Stationary (table μ) u lam) (hm : 0 < m)
    (hK : K ≤ m) : pairing (partialForm (table μ) m) (sectorTotal K u) = ∑ z ∈ range (m + 1) ×ˢ range (m + 1), term μ u lam K z := by
  have h1 := sum_range_diag_flip (m + 1) fun j h => term μ u lam K (j, h)
  rw [sector_expansion hf hm hK, mul_sum, sum_product]
  have h2 : ∀ j ∈ range (m + 1), ∑ h ∈ range (m + 1 - j), term μ u lam K (j, h) = ∑ h ∈ range (m + 1), term μ u lam K (j, h) := by
    intro j _
    refine sum_subset (range_subset_range.2 (by omega)) fun h _ hh => ?_
    rw [mem_range] at hh
    exact if_neg (by dsimp only; omega)
  rw [← sum_congr rfl h2, ← h1]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ q by have := mem_range.1 hj; omega)
  simp only [Nat.add_sub_cancel_left, term]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem term_tsum {μ : Triple m → ℝ} {u : Point m} {lam : ℝ} {K : ℕ} (hf : NearTransversals.Stationary (table μ) u lam) (hm : 0 < m)
    (hK : K ≤ m) : HasSum (term μ u lam K) (pairing (partialForm (table μ) m) (sectorTotal K u)) := by
  rw [term_sum hf hm hK]
  refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
  refine if_neg fun hc => hz ?_
  rw [mem_product, mem_range, mem_range]
  omega

/-- The dominating series in the number of triples. -/
def series (A : ℝ) (j : ℕ) : ℝ := A ^ j * ∑ l ∈ range (j / 2 + 1), 1 ^ l / l.factorial * (1 / (2 * A)) ^ (j - 2 * l)

lemma series_nonneg {A : ℝ} (hA : 0 ≤ A) (j : ℕ) : 0 ≤ series A j := by unfold series; positivity

lemma series_summable {A : ℝ} (hA : 0 < A) : Summable (series A) :=
  summable_of_sum_range_le (c := Real.exp (A ^ 2 * 1) * 2) (series_nonneg hA.le) fun n => by
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ n)) fun j _ _ => series_nonneg hA.le j).trans ?_
    exact triple_series hA.le (by positivity) zero_le_one (by field_simp; norm_num) n

lemma exp_two_le : Real.exp 2 ≤ 9 := by
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]; nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

/-- **The domination.** The computation is the one of `Gains.sector_bound`, kept term by term. -/
theorem term_bound {θ E C₁ κ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hC : 0 ≤ C₁) (hη : 0 < η) (hκ : 600 * η ≤ κ)
    (hκ1 : κ ≤ 1) : ∃ A y : ℝ, 2 ≤ A ∧ 0 ≤ y ∧ y < 1 ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (g d : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ),
      1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ → NearTransversals.Stationary (table μ) u lam → 1 - lam ≤ m ^ᵣ (-(1 / 2)) →
      Axis Prod.fst (amps (scaled u)) (pairMatrix (table μ) (scaled u) lam) θ E (C₁ * m ^ᵣ (2 * η - 1)) →
      m ^ᵣ (-κ / 8) * ∑ v, drop (amps (scaled u)) v ≤ 1 →
        ∀ z, ‖term μ u lam (cutoff κ m) z‖ ≤ lam ^ m * (9 * A * (y ^ z.2 * series A z.1)) := by
  obtain ⟨r, Cw, r1, Cw0, m₁, hw⟩ := word_bound_scaled (E := E) h0 h1 hC hη (by linarith) hκ1
  obtain ⟨m₂, ht⟩ := triples_regular hη hκ hκ1
  obtain ⟨m₃, hs⟩ := sizes h0 h1 hC hη (by linarith) hκ1
  set C' := Cw + (2 + Real.log (2 ^ 20)) with hC'
  have C'0 : 0 ≤ C' := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 ^ 20 by norm_num); linarith
  set A := 2 * Real.exp C' with hA
  have A2 : 2 ≤ A := by have := Real.one_le_exp C'0; linarith
  have r0 : 0 < r := by linarith
  have ri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ r1
  set y := 2 / (r + 1) with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have rz : 0 < (1 - r⁻¹) / 2 := by linarith
  obtain ⟨m₄, hl⟩ := exists_large (η := κ / 200) (by linarith) (max (2 * A) ((1 - r⁻¹) / 2)⁻¹)
  refine ⟨A, y, A2, y0, y1, max (max m₁ m₂) (max m₃ m₄), ?_⟩
  intro m hm g d μ u lam hd hdm hr hst hlam' hx hX1 z
  have h1m := hw m (le_trans (le_max_left _ _) (le_of_max_le_left hm))
  have h2m := ht m (le_trans (le_max_right _ _) (le_of_max_le_left hm))
  obtain ⟨m0, c1, cm, -⟩ := hs m (le_trans (le_max_left _ _) (le_of_max_le_right hm))
  have hL := hl m (le_trans (le_max_right _ _) (le_of_max_le_right hm))
  have mpos : 0 < m := m0
  set K := cutoff κ m
  set a := amps (scaled u)
  set X := m ^ᵣ (-κ / 8) * ∑ v, drop a v with hX
  set ε := m ^ᵣ (-κ / 100) with hε
  have ε0 : 0 ≤ ε := (hL.pos _).le
  have hlam : 1 - (1 - r⁻¹) / 2 ≤ lam := by
    have := hL.le_inv_const (a := -(1 / 2)) (le_max_right (2 * A) ((1 - r⁻¹) / 2)⁻¹) (inv_pos.mpr rz) (by linarith)
    rw [inv_inv] at this; linarith
  have εA : ε ≤ 1 / (2 * A) := by
    have := hL.le_inv_const (a := -κ / 100) (le_max_left (2 * A) ((1 - r⁻¹) / 2)⁻¹) (by linarith) (by linarith)
    rwa [one_div]
  have lam1 : lam ≤ 1 := hst.2.2.1
  have lamh : 1 / 2 ≤ lam := by have := inv_pos.mpr r0; linarith
  have lam0 : 0 < lam := by linarith
  have lamr : (lam * r)⁻¹ ≤ y := by
    have h3 : (1 + r⁻¹) / 2 * r = (r + 1) / 2 := by field_simp
    have h4 : (r + 1) / 2 ≤ lam * r := by rw [← h3]; exact mul_le_mul_of_nonneg_right (by linarith) r0.le
    rw [hy, ← inv_div]
    exact inv_anti₀ (by positivity) h4
  have s0 : 0 ≤ Duplex.energy μ / 2 := by unfold Duplex.energy; positivity
  have s1 : Duplex.energy μ / 2 ≤ 1 := by
    have := Signs.energy_regular mpos hr
    norm_num at this ⊢; linarith
  have p0 : ∀ v, 0 ≤ probability (table μ) v := fun v => by rw [probability_table mpos]; exact hr.nonneg v
  have cardσ : Fintype.card (Coord m) = 3 * m := by simp [Fintype.card_prod]
  obtain ⟨j, h⟩ := z
  have S0 : 0 ≤ series A j := series_nonneg (by linarith) j
  rw [term]
  dsimp only
  split_ifs with hjh
  swap
  · rw [norm_zero]; positivity
  have hq : j + h ≤ m := by omega
  have hJ : 1 + j ≤ K ∨ j = 0 ∧ h = 0 := by omega
  have hJ : 1 + j ≤ K := by rcases hJ with h | ⟨rfl, -⟩ <;> omega
  have hco := coefficient_le (n := m) (Nat.le_add_right j h) mpos
  rw [Nat.add_sub_cancel_left] at hco
  have n1 : ‖((m.choose (j + h) * (j + h).choose j * h.factorial : ℂ) * (lam : ℂ) ^ (m - (j + h)) * (-1) ^ j / m ^ h)‖ ≤
      (m : ℝ) ^ j / j.factorial * lam ^ (m - (j + h)) := by
    have e : ‖((m.choose (j + h) * (j + h).choose j * h.factorial : ℂ) * (lam : ℂ) ^ (m - (j + h)) * (-1) ^ j / m ^ h)‖ =
        (m.choose (j + h) * (j + h).choose j * h.factorial : ℝ) / (m : ℝ) ^ h * lam ^ (m - (j + h)) := by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos lam0]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hco (by positivity)
  have n2 : ‖wordSum μ u lam K j h‖ ≤ (r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) *
      ∑ f : Fin j → Box m, (∏ t, probability (table μ) (f t)) * ∏ v ∈ ones (tally f), (drop a v + m ^ᵣ η * √((1 + j : ℕ) / m)) := by
    rw [wordSum, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    have n3 : ‖∏ t, (probability (table μ) (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))‖ = ∏ t, probability (table μ) (f t) := by
      rw [norm_prod]
      refine prod_congr rfl fun t _ => ?_
      rw [norm_mul, norm_prod, prod_eq_one fun i _ => norm_phase _, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p0 _)]
    have n4 := h1m (Coord m) Prod.fst a _ cardσ hx (1 + j) h (tally f) (by omega) hJ (by omega) (fun i => by rw [tally_block]; omega)
    rw [norm_mul, n3]
    refine (mul_le_mul_of_nonneg_left n4 (prod_nonneg fun _ _ => p0 _)).trans_eq ?_
    ring
  have n5 := h2m g d μ a hd hdm hr hx.nonneg hx.le (1 + j) j (by omega) hJ (by omega)
  set S := ∑ f : Fin j → Box m, (∏ t, probability (table μ) (f t)) * ∏ v ∈ ones (tally f), (drop a v + m ^ᵣ η * √((1 + j : ℕ) / m))
  set L := ∑ l ∈ range (j / 2 + 1), 1 ^ l / (l.factorial : ℝ) * (1 / (2 * A)) ^ (j - 2 * l)
  have L0 : 0 ≤ L := sum_nonneg fun _ _ => by positivity
  have n6 : (m : ℝ) ^ j / j.factorial * S ≤ Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + X) * L := by
    refine n5.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (Real.exp_pos _).le)
    gcongr
  have n7 : lam ^ (m - (j + h)) ≤ lam ^ m * (2 ^ j * (lam⁻¹) ^ h) := by
    have e : lam ^ m = lam ^ (m - (j + h)) * (lam ^ j * lam ^ h) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h3 : 1 ≤ lam ^ j * 2 ^ j := by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    have h4 : lam ^ h * (lam⁻¹) ^ h = 1 := by rw [← mul_pow, mul_inv_cancel₀ lam0.ne', one_pow]
    calc _ ≤ lam ^ (m - (j + h)) * ((lam ^ j * 2 ^ j) * (lam ^ h * (lam⁻¹) ^ h)) := by
          rw [h4, mul_one]; exact le_mul_of_one_le_right (by positivity) h3
      _ = _ := by rw [e]; ring
  have n8 : (lam⁻¹) ^ h * (r ^ h)⁻¹ ≤ y ^ h := by
    rw [← inv_pow, ← mul_pow, ← mul_inv]
    exact pow_le_pow_left₀ (by positivity) lamr h
  have n9 : Real.exp (Cw * (1 + j : ℕ) + X) * Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + X) =
      Real.exp (2 * X) * (Real.exp C' * Real.exp C' ^ j) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [hC']; push_cast; ring
  have S0' : 0 ≤ S := sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun _ _ => p0 _)
    (prod_nonneg fun v _ => add_nonneg (abs_nonneg _) (by have := hL.pos η; positivity))
  have n10 : Real.exp (2 * X) ≤ 9 := (Real.exp_le_exp.mpr (by linarith)).trans exp_two_le
  rw [norm_mul, allPhases, norm_prod, prod_eq_one fun v _ => by rw [RCLike.norm_conj, norm_phase], one_mul, norm_mul]
  calc _ ≤ (m : ℝ) ^ j / j.factorial * lam ^ (m - (j + h)) * ((r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) * S) :=
        mul_le_mul n1 n2 (norm_nonneg _) (by positivity)
    _ = lam ^ (m - (j + h)) * (r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) * ((m : ℝ) ^ j / j.factorial * S) := by ring
    _ ≤ lam ^ m * (2 ^ j * (lam⁻¹) ^ h) * (r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) *
        (Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + X) * L) := by gcongr
    _ = lam ^ m * ((lam⁻¹) ^ h * (r ^ h)⁻¹) * 2 ^ j * (Real.exp (Cw * (1 + j : ℕ) + X) *
        Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + X)) * L := by ring
    _ ≤ lam ^ m * y ^ h * 2 ^ j * (9 * (Real.exp C' * Real.exp C' ^ j)) * L := by rw [n9]; gcongr
    _ = lam ^ m * (9 * Real.exp C' * (y ^ h * ((2 ^ j * Real.exp C' ^ j) * L))) := by ring
    _ ≤ lam ^ m * (9 * A * (y ^ h * (A ^ j * L))) := by
        rw [← mul_pow, ← hA]
        have := Real.exp_pos C'
        have : Real.exp C' ≤ A := by linarith
        gcongr
    _ = _ := rfl

end

end Duplex.Compare
