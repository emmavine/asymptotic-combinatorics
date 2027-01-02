module

public import Duplex.Gains.Bridge

@[expose] public section

/-!
# The bound of a whole sector

The bound of one word and the gain of the triples are put in the expansion of a sector. The sector of value `lam` is at most
`C lam ^ m exp (2 m ^ (-κ / 8) ∑ |a² - 1|)`.
-/

namespace Duplex.Gains
open Finset NearTransversals Duplex.Words Duplex.Scales Duplex.Pairs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- A sum over an injective image is at most the whole sum. -/
lemma sum_le_image {ι κ : Type*} {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {g : κ → ℝ} (e : ι → κ)
    (he : ∀ x ∈ s, e x ∈ t) (hi : Set.InjOn e s) (hf : ∀ x ∈ s, f x ≤ g (e x)) (hg : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  refine (sum_le_sum hf).trans ?_
  rw [← sum_image (g := e) (f := g) hi]
  exact sum_le_sum_of_subset_of_nonneg (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact he x hx) fun y hy _ => hg y hy

lemma coefficient_le {n q j : ℕ} (hj : j ≤ q) (hn : 0 < n) :
    (n.choose q * q.choose j * (q - j).factorial : ℝ) / (n : ℝ) ^ (q - j) ≤ (n : ℝ) ^ j / j.factorial := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, Nat.add_sub_cancel' hj]
  have h1 : n.choose q * q.choose j * (q - j).factorial * j.factorial ≤ n ^ q := by
    calc _ = q.factorial * n.choose q := by rw [← Nat.choose_mul_factorial_mul_factorial hj]; ring
      _ = n.descFactorial q := (Nat.descFactorial_eq_factorial_mul_choose n q).symm
      _ ≤ _ := Nat.descFactorial_le_pow n q
  exact_mod_cast h1

/-- The sum over the number of triples, with `A` per row and the gain `ε` per row outside the pairs. -/
lemma triple_series {A ε s : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hs : 0 ≤ s) (hAε : A * ε ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ range (n + 1), A ^ j * ∑ l ∈ range (j / 2 + 1), s ^ l / l.factorial * ε ^ (j - 2 * l) ≤
      Real.exp (A ^ 2 * s) * 2 := by
  have h1 : ∑ y ∈ range (n + 1) ×ˢ range (n + 1), (A ^ 2 * s) ^ y.1 / y.1.factorial * (A * ε) ^ y.2 ≤
      Real.exp (A ^ 2 * s) * 2 := by
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul]
    have h2 : ∑ i ∈ range (n + 1), (A * ε) ^ i ≤ 2 :=
      (Pairs.geometric_le (by positivity) (by linarith) _).trans (by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith)
    exact mul_le_mul (Real.sum_le_exp_of_nonneg (by positivity) _) h2 (sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
  refine le_trans ?_ h1
  simp only [mul_sum]
  rw [sum_sigma']
  refine sum_le_image (fun x => (x.2, x.1 - 2 * x.2)) ?_ ?_ ?_ (fun y _ => by positivity)
  · rintro ⟨j, l⟩ h
    simp only [mem_sigma, mem_range, mem_product] at h ⊢; omega
  · rintro ⟨j, l⟩ h ⟨j', l'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, Prod.mk.injEq] at h h' e
    obtain ⟨e1, e2⟩ := e
    subst e1
    have : j = j' := by omega
    subst this; rfl
  · rintro ⟨j, l⟩ h
    simp only [mem_sigma, mem_range] at h
    have e : A ^ j = A ^ (2 * l) * A ^ (j - 2 * l) := by rw [← pow_add]; congr 1; omega
    refine le_of_eq ?_
    simp only
    rw [e, mul_pow, mul_pow, ← pow_mul]; ring

/-- **The bound of a sector.** -/
theorem sector_bound {θ E C₁ κ η : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hC : 0 ≤ C₁) (hη : 0 < η) (hκ : 600 * η ≤ κ)
    (hκ1 : κ ≤ 1) : ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (g d : ℝ) (μ : Triple m → ℝ) (u : Point m) (lam : ℝ),
      1 ≤ d → d ≤ m ^ᵣ η → Regular g d μ → NearTransversals.Stationary (table μ) u lam → 1 - ζ ≤ lam →
      Axis Prod.fst (amps (scaled u)) (pairMatrix (table μ) (scaled u) lam) θ E (C₁ * m ^ᵣ (2 * η - 1)) →
        ‖pairing (partialForm (table μ) m) (sectorTotal (cutoff κ m) u)‖ ≤
          C * lam ^ m * Real.exp (2 * (m ^ᵣ (-κ / 8) * ∑ v, drop (amps (scaled u)) v)) := by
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
  have yi : 0 < (1 - y)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨m₄, hl⟩ := exists_large (η := κ / 200) (by linarith) (2 * A)
  refine ⟨(1 - r⁻¹) / 2, A * (1 - y)⁻¹ * (Real.exp (A ^ 2) * 2), by linarith, by positivity,
    max (max m₁ m₂) (max m₃ m₄), ?_⟩
  intro m hm g d μ u lam hd hdm hr hst hlam hx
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
  have Aε : A * ε ≤ 1 / 2 := by
    have : 2 * A * ε ≤ m ^ᵣ 0 := hL.absorb le_rfl (by linarith)
    rw [Real.rpow_zero] at this; linarith
  have lam1 : lam ≤ 1 := hst.2.2.1
  have lamh : 1 / 2 ≤ lam := by have := inv_pos.mpr r0; linarith
  have lam0 : 0 < lam := by linarith
  have lamr : (lam * r)⁻¹ ≤ y := by
    have h3 : (1 + r⁻¹) / 2 * r = (r + 1) / 2 := by field_simp
    have h4 : (r + 1) / 2 ≤ lam * r := by rw [← h3]; exact mul_le_mul_of_nonneg_right (by linarith) r0.le
    rw [hy, ← inv_div]
    exact inv_anti₀ (by positivity) h4
  have s0 : 0 ≤ energy μ / 2 := by unfold energy; positivity
  have s1 : energy μ / 2 ≤ 1 := by
    have := Signs.energy_regular mpos hr
    norm_num at this ⊢; linarith
  have p0 : ∀ v, 0 ≤ probability (table μ) v := fun v => by rw [probability_table mpos]; exact hr.nonneg v
  have cardσ : Fintype.card (Coord m) = 3 * m := by simp [Fintype.card_prod]
  -- one term
  have term : ∀ j h : ℕ, 3 * j + 2 * h ≤ K → j + h ≤ m →
      ‖((m.choose (j + h) * (j + h).choose j * h.factorial : ℂ) * (lam : ℂ) ^ (m - (j + h)) * (-1) ^ j / m ^ h *
        ∑ f : Fin j → Box m, (∏ t, (probability (table μ) (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))) *
          rows (table μ) (scaled u) lam K h f)‖ ≤
      lam ^ m * Real.exp (2 * X) * A * (y ^ h * (A ^ j * ∑ l ∈ range (j / 2 + 1), 1 ^ l / l.factorial * ε ^ (j - 2 * l))) := by
    intro j h hjh hq
    have hJ : 1 + j ≤ K := by omega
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
    have n2 : ‖∑ f : Fin j → Box m, (∏ t, (probability (table μ) (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))) *
          rows (table μ) (scaled u) lam K h f‖ ≤
        (r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) * ∑ f : Fin j → Box m, (∏ t, probability (table μ) (f t)) *
          ∏ v ∈ ones (tally f), (drop a v + m ^ᵣ η * √((1 + j : ℕ) / m)) := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
      have n3 : ‖∏ t, (probability (table μ) (f t) : ℂ) * ∏ i, phase (scaled u (i, f t i))‖ =
          ∏ t, probability (table μ) (f t) := by
        rw [norm_prod]
        refine prod_congr rfl fun t _ => ?_
        rw [norm_mul, norm_prod, prod_eq_one fun i _ => norm_phase _, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (p0 _)]
      have n4 := h1m (Coord m) Prod.fst a _ cardσ hx (1 + j) h (tally f) (by omega) hJ (by omega)
        (fun i => by rw [tally_block]; omega)
      rw [norm_mul, n3]
      refine (mul_le_mul_of_nonneg_left n4 (prod_nonneg fun _ _ => p0 _)).trans_eq ?_
      ring
    have n5 := h2m g d μ a hd hdm hr hx.nonneg hx.le (1 + j) j (by omega) hJ (by omega)
    set S := ∑ f : Fin j → Box m, (∏ t, probability (table μ) (f t)) *
          ∏ v ∈ ones (tally f), (drop a v + m ^ᵣ η * √((1 + j : ℕ) / m))
    set L := ∑ l ∈ range (j / 2 + 1), 1 ^ l / (l.factorial : ℝ) * ε ^ (j - 2 * l)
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
    have S0 : 0 ≤ S := sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun _ _ => p0 _)
      (prod_nonneg fun v _ => add_nonneg (abs_nonneg _) (by have := hL.pos η; positivity))
    rw [norm_mul]
    calc _ ≤ (m : ℝ) ^ j / j.factorial * lam ^ (m - (j + h)) * ((r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) * S) :=
          mul_le_mul n1 n2 (norm_nonneg _) (by positivity)
      _ = lam ^ (m - (j + h)) * (r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) * ((m : ℝ) ^ j / j.factorial * S) := by ring
      _ ≤ lam ^ m * (2 ^ j * (lam⁻¹) ^ h) * (r ^ h)⁻¹ * Real.exp (Cw * (1 + j : ℕ) + X) *
          (Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + X) * L) := by gcongr
      _ = lam ^ m * ((lam⁻¹) ^ h * (r ^ h)⁻¹) * 2 ^ j * (Real.exp (Cw * (1 + j : ℕ) + X) *
          Real.exp ((2 + Real.log (2 ^ 20)) * (1 + j : ℕ) + X)) * L := by ring
      _ ≤ lam ^ m * y ^ h * 2 ^ j * (Real.exp (2 * X) * (Real.exp C' * Real.exp C' ^ j)) * L := by rw [n9]; gcongr
      _ = lam ^ m * Real.exp (2 * X) * Real.exp C' * (y ^ h * ((2 ^ j * Real.exp C' ^ j) * L)) := by ring
      _ ≤ lam ^ m * Real.exp (2 * X) * A * (y ^ h * (A ^ j * L)) := by
          rw [← mul_pow, ← hA]
          have := Real.exp_pos C'
          have : Real.exp C' ≤ A := by linarith
          gcongr
  -- the sum
  rw [sector_expansion hst mpos cm, norm_mul, allPhases, norm_prod, prod_eq_one fun v _ => by
    rw [RCLike.norm_conj, norm_phase], one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q _ => norm_sum_le _ _).trans ?_)
  rw [sum_sigma']
  set G : ℕ × ℕ → ℝ := fun z => lam ^ m * Real.exp (2 * X) * A *
    (y ^ z.2 * (A ^ z.1 * ∑ l ∈ range (z.1 / 2 + 1), 1 ^ l / l.factorial * ε ^ (z.1 - 2 * l))) with hG
  have G0 : ∀ z, 0 ≤ G z := fun z => by
    have : 0 ≤ ∑ l ∈ range (z.1 / 2 + 1), 1 ^ l / (l.factorial : ℝ) * ε ^ (z.1 - 2 * l) := sum_nonneg fun _ _ => by positivity
    positivity
  refine (sum_le_image (t := range (m + 1) ×ˢ range (m + 1)) (g := G) (fun x => (x.2, x.1 - x.2)) ?_ ?_ ?_ fun z _ => G0 z).trans ?_
  · rintro ⟨q, j⟩ h
    simp only [mem_sigma, mem_range, mem_product] at h ⊢; omega
  · rintro ⟨q, j⟩ h ⟨q', j'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, Prod.mk.injEq] at h h' e
    obtain ⟨e1, e2⟩ := e
    subst e1
    have : q = q' := by omega
    subst this; rfl
  · rintro ⟨q, j⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only
    split_ifs with hK
    · obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ q by omega)
      rw [Nat.add_sub_cancel_left] at hK ⊢
      exact term j h' hK (by omega)
    · rw [norm_zero]; exact G0 _
  · have t1 := triple_series (A := A) (ε := ε) (s := 1) (by positivity) ε0 zero_le_one Aε m
    have t2 := Pairs.geometric_le y0 y1 (m + 1)
    rw [mul_one] at t1
    have t0 : 0 ≤ ∑ j ∈ range (m + 1), A ^ j * ∑ l ∈ range (j / 2 + 1), 1 ^ l / (l.factorial : ℝ) * ε ^ (j - 2 * l) :=
      sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    have t3 : ∑ z ∈ range (m + 1) ×ˢ range (m + 1), G z = lam ^ m * Real.exp (2 * X) * A *
        ((∑ h ∈ range (m + 1), y ^ h) *
          ∑ j ∈ range (m + 1), A ^ j * ∑ l ∈ range (j / 2 + 1), 1 ^ l / (l.factorial : ℝ) * ε ^ (j - 2 * l)) := by
      rw [sum_product_right, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun h _ => by rw [mul_sum]
    have c0 : 0 ≤ lam ^ m * Real.exp (2 * X) * A := by positivity
    rw [t3]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul t2 t1 t0 yi.le) c0).trans_eq ?_
    generalize Real.exp (A ^ 2) = e1
    generalize Real.exp (2 * X) = e2
    generalize (1 - y)⁻¹ = e3
    generalize lam ^ m = e4
    generalize A = e5
    ring

end

end Duplex.Gains
