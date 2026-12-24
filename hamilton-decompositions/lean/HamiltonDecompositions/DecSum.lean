module

public import HamiltonDecompositions.DecStep

/-!
# The cells are shared one by one
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff Om mem_Om card_mOn)
open TwoFactorizations (profiles cellM)
open TwoFactorizations.Cell (cellsH Fl mem_Fl Fl_eq Fl_Fl halfs mem_halfs card_cellsH)
open HamiltonDecompositions.LH
open scoped Classical

noncomputable section

variable {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {U : Finset (Ce k)} {τ τ' : Ce k → Perm (Fin N × Fin 2)} {b : Ce k}

/-! ## Sums over the fibres -/

theorem sum_upd (b : Ce k) (F : (Ce k → Perm (Fin N × Fin 2)) → ℝ) :
    ∑ τ ∈ Om (cellsH A), ∑ σ ∈ mOn (cellsH A b), F (Function.update τ b σ) =
      (mOn (cellsH A b)).card * ∑ τ ∈ Om (cellsH A), F τ := by
  have h1 : ((mOn (cellsH A b)).card : ℝ) * ∑ τ ∈ Om (cellsH A), F τ =
      ∑ τ ∈ Om (cellsH A), ∑ _σ ∈ mOn (cellsH A b), F τ := by
    rw [mul_sum]; exact sum_congr rfl fun τ _ => by rw [sum_const, nsmul_eq_mul]
  rw [h1, ← sum_product', ← sum_product']
  refine sum_bij' (fun x _ => (Function.update x.1 b x.2, x.1 b)) (fun x _ => (Function.update x.1 b x.2, x.1 b))
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_) (fun x _ => ?_) fun x _ => rfl
  · obtain ⟨h2, h3⟩ := mem_product.1 hx
    exact mem_product.2 ⟨update_mem_Om h2 h3, mem_Om.1 h2 b⟩
  · obtain ⟨h2, h3⟩ := mem_product.1 hx
    exact mem_product.2 ⟨update_mem_Om h2 h3, mem_Om.1 h2 b⟩
  · simp
  · simp

theorem sum_upd2 (b : Ce k) (F : (Ce k → Perm (Fin N × Fin 2)) → (Ce k → Perm (Fin N × Fin 2)) → ℝ) :
    ∑ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        F (Function.update τ' b σ') (Function.update τ b σ) =
      ((mOn (cellsH A b)).card : ℝ) ^ 2 * ∑ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), F τ' τ := by
  have h1 : ∀ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
      F (Function.update τ' b σ') (Function.update τ b σ) =
      ∑ σ' ∈ mOn (cellsH A b), (mOn (cellsH A b)).card * ∑ τ ∈ Om (cellsH A), F (Function.update τ' b σ') τ := by
    intro τ' _
    have h2 : ∀ τ ∈ Om (cellsH A), ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        F (Function.update τ' b σ') (Function.update τ b σ) = ∑ σ' ∈ mOn (cellsH A b), ∑ σ ∈ mOn (cellsH A b),
          F (Function.update τ' b σ') (Function.update τ b σ) := fun τ _ => sum_comm
    rw [sum_congr rfl h2, sum_comm]
    exact sum_congr rfl fun σ' _ => sum_upd b _
  rw [sum_congr rfl h1, sum_upd b fun τ' => ((mOn (cellsH A b)).card : ℝ) * ∑ τ ∈ Om (cellsH A), F τ' τ, ← mul_sum]
  ring

/-- The number of the pairs whose rows and mixed columns are Hamilton cycles. -/
def nU (A : Fin N → Fin k → Fin k → Fin 3) (U : Finset (Ce k)) : ℝ :=
  ∑ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), ch (ZU U τ' τ)

theorem nU_nonneg : 0 ≤ nU A U := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ch_nonneg _

theorem card_HL {L : Finset (Ce k)} (hL : IsLine A L) : (HL A L).card = 2 * N := by
  rw [card_eq_sum_card_fiberwise (f := fun p : HE N k => p.2.1) (t := univ) fun _ _ => mem_univ _,
    sum_congr rfl fun v _ => hL v, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- The accidental common points, for tuples whose lines are Hamilton cycles. -/
theorem Xc_le (hN : 3 ≤ N) (hA : A ∈ profiles N k) (hτ : τ ∈ Om (cellsH A)) (hne : (cellsH A b).Nonempty)
    (hz : ZU U τ' τ) (ℓ : ℕ) :
    ∃ x : ℕ, x * ℓ ≤ 2 * N ∧ Xc hA U b τ' τ ≤ x + ((Bc A b).filter fun p => VL (isLine_row hA (ofLex b).1) p ∉ Bc A b ∧
      hitP (VL (isLine_row hA (ofLex b).1)) (TL ((rL b).erase b) τ) (Bc A b)
        (VL (isLine_row hA (ofLex b).1) (Mr A (cL b) b (mix U τ τ') p)) ℓ (VL (isLine_row hA (ofLex b).1) p)).card := by
  have hbL : b ∈ rL b := mem_rL.2 rfl
  have hPM : PM (VL (isLine_row hA (ofLex b).1)) (TL ((rL b).erase b) τ) (Bc A b) (Mr A (rL b) b τ) := by
    rcases rest_line hN (isLine_row hA (ofLex b).1) hbL hne hτ with h | ⟨_, _, h⟩
    · exact absurd (by rw [Function.update_eq_self]; exact hz.1 _) (h (τ b) (mem_Om.1 hτ b))
    · exact h
  have hV := VL_mem (isLine_row hA (ofLex b).1)
  have hG : TL ((rL b).erase b) τ ∈ mOn (HL A (rL b) \ Bc A b) := by rw [HL_erase hbL]; exact TL_mem hτ
  refine ⟨_, ?_, common_le hV hPM _ ℓ⟩
  have := long_count hV hG Bc_sub_row ℓ
  rwa [card_HL (isLine_row hA (ofLex b).1)] at this

/-- **One more shared cell.** -/
theorem dec_step : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {N k : ℕ} {A : Fin N → Fin k → Fin k → Fin 3} {U : Finset (Ce k)}
    {b : Ce k} {h ℓ : ℕ} {Km lam : ℝ}, A ∈ profiles N k → 3 ≤ N → (Om (cellsH A)).Nonempty → b ∉ U → 1 ≤ h →
      (cellsH A b).card = 2 * (h + n2 A b) → 0 < Km → (∀ c, Km ≤ (cellsH A c).card) →
      (∀ c, 4 * ℓ + 8 ≤ (cellsH A c).card) → 0 < ℓ → 2 * (N : ℝ) / ℓ ≤ lam → 2 * lam ≤ h →
      |pH (h + n2 A b) / pH h * nU A (insert b U) - nU A U| ≤
        (C₁ * (1 + lam) / h + C₁ * (1 / h + 2 * √h / h) * ((cellsH A b).card * (ℓ * (C₂ / Km)))) * nU A U := by
  obtain ⟨C₁, hC₁, hfib⟩ := fibre_close
  obtain ⟨C₂, hC₂, hEP⟩ := edge_prob
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro N k A U b h ℓ Km lam hA hN hΩ hb hh hK hKm hKmc hℓc hℓ hlam hlamh
  have hne : (cellsH A b).Nonempty := card_pos.1 (by omega)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set m : ℝ := ((mOn (cellsH A b)).card : ℝ) with hm
  have hm0 : 0 < m := by
    obtain ⟨τ, hτ⟩ := hΩ
    rw [hm]; exact_mod_cast card_pos.2 ⟨_, mem_Om.1 hτ b⟩
  set r := pH (h + n2 A b) / pH h with hr
  set δ := C₂ / Km with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set θ : ℝ := C₁ * (1 + lam) / h + C₁ * (1 / h + 2 * √h / h) * ((cellsH A b).card * (ℓ * δ)) with hθ
  -- the weights
  have hw : ∀ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), wt C₁ h (Xc hA U b τ' τ) * ch (ZU U τ' τ) ≤
      θ * ∑ τ ∈ Om (cellsH A), ch (ZU U τ' τ) := by
    intro τ' hτ'
    have e1 : ∑ τ ∈ Om (cellsH A), wt C₁ h (Xc hA U b τ' τ) * ch (ZU U τ' τ) =
        ∑ τ ∈ Fl (Om (cellsH A)) (ZU U τ'), wt C₁ h (Xc hA U b τ' τ) := by
      unfold TwoFactorizations.Cell.Fl ch
      rw [sum_filter]
      exact sum_congr rfl fun τ _ => by split_ifs <;> simp
    rw [e1, sum_ch]
    have h1 := hits (τ' := τ') (δ := δ) (ℓ := ℓ) hδ0 hA b U fun M' => hEP U M' hN hA hτ' hKm hKmc hℓc
    set Xh : (Ce k → Perm (Fin N × Fin 2)) → ℕ := fun τ => ((Bc A b).filter fun p =>
      VL (isLine_row hA (ofLex b).1) p ∉ Bc A b ∧ hitP (VL (isLine_row hA (ofLex b).1)) (TL ((rL b).erase b) τ) (Bc A b)
        (VL (isLine_row hA (ofLex b).1) (Mr A (cL b) b (mix U τ τ') p)) ℓ (VL (isLine_row hA (ofLex b).1) p)).card with hXh
    have h2 : ∀ τ ∈ Fl (Om (cellsH A)) (ZU U τ'), wt C₁ h (Xc hA U b τ' τ) ≤
        C₁ * (1 + lam) / h + C₁ * (1 / h + 2 * √h / h) * Xh τ := by
      intro τ hτ
      obtain ⟨hτ, hz⟩ := mem_Fl.1 hτ
      obtain ⟨x, hx1, hx2⟩ := Xc_le hN hA hτ hne hz ℓ
      have hx : (x : ℝ) ≤ lam := by
        refine le_trans ?_ hlam
        rw [le_div_iff₀ hℓR]; exact_mod_cast hx1
      have hX : (Xc hA U b τ' τ : ℝ) ≤ lam + Xh τ := by
        have : (Xc hA U b τ' τ : ℝ) ≤ x + Xh τ := by exact_mod_cast hx2
        linarith
      have hXh0 : (0 : ℝ) ≤ Xh τ := Nat.cast_nonneg _
      have hs : 0 ≤ √(h : ℝ) := Real.sqrt_nonneg _
      unfold wt
      have a1 : C₁ * (1 + (Xc hA U b τ' τ : ℝ)) / h ≤ C₁ * (1 + lam) / h + C₁ * (1 / h) * Xh τ := by
        have : C₁ * (1 + lam) / h + C₁ * (1 / h) * Xh τ = C₁ * (1 + (lam + Xh τ)) / h := by field_simp; ring
        rw [this]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC₁) hhR.le
      have a2 : (if h < Xc hA U b τ' τ then C₁ * √(h : ℝ) else 0) ≤ C₁ * (2 * √h / h) * Xh τ := by
        split_ifs with h3
        · have h4 : (h : ℝ) < Xc hA U b τ' τ := by exact_mod_cast h3
          have h5 : (h : ℝ) ≤ 2 * Xh τ := by linarith
          have h6 : C₁ * (2 * √(h : ℝ) / h) * Xh τ = C₁ * √h * (2 * Xh τ / h) := by ring
          rw [h6]
          exact le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ hhR]; linarith)
        · positivity
      have e : C₁ * (1 + lam) / h + C₁ * (1 / h + 2 * √h / h) * (Xh τ : ℝ) =
          (C₁ * (1 + lam) / h + C₁ * (1 / h) * Xh τ) + C₁ * (2 * √h / h) * Xh τ := by ring
      rw [e]
      exact add_le_add a1 a2
    refine (sum_le_sum h2).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have h3 : 0 ≤ C₁ * (1 / h + 2 * √(h : ℝ) / h) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    rw [card_Bc] at h4
    refine (add_le_add_right h4 _).trans (le_of_eq ?_)
    rw [hθ]; ring
  -- the sum over the fibres
  have hmain : |∑ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), (r * ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        ch (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) -
          ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b), ch (ZU U (Function.update τ' b σ') (Function.update τ b σ)))| ≤
      ∑ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        (fun τ' τ => wt C₁ h (Xc hA U b τ' τ) * ch (ZU U τ' τ)) (Function.update τ' b σ') (Function.update τ b σ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ' hτ' => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ hτ => ?_))
    refine (hfib hA hN hτ hτ' hb hh hK).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ' _ => ?_
    dsimp only
    rw [Xc_upd hA hb]
  rw [sum_upd2 b fun τ' τ => wt C₁ h (Xc hA U b τ' τ) * ch (ZU U τ' τ)] at hmain
  have e2 : ∑ τ' ∈ Om (cellsH A), ∑ τ ∈ Om (cellsH A), (r * ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b),
        ch (ZU (insert b U) (Function.update τ' b σ') (Function.update τ b σ)) -
          ∑ σ ∈ mOn (cellsH A b), ∑ σ' ∈ mOn (cellsH A b), ch (ZU U (Function.update τ' b σ') (Function.update τ b σ))) =
      m ^ 2 * (r * nU A (insert b U) - nU A U) := by
    have g1 := sum_upd2 (A := A) b fun τ' τ => ch (ZU (insert b U) τ' τ)
    have g2 := sum_upd2 (A := A) b fun τ' τ => ch (ZU U τ' τ)
    simp only [sum_sub_distrib, ← mul_sum]
    rw [g1, g2]
    unfold nU
    ring
  rw [e2, abs_mul, abs_of_pos (pow_pos hm0 2)] at hmain
  have h5 := le_of_mul_le_mul_left hmain (pow_pos hm0 2)
  refine h5.trans ?_
  unfold nU
  rw [mul_sum]
  exact sum_le_sum hw

/-! ## All the cells -/

theorem dec_chain {p : Ce k → ℝ} {θ : ℝ} (hp0 : ∀ b, 0 ≤ p b) (hθ : 0 ≤ θ)
    (hstep : ∀ (U : Finset (Ce k)) (b : Ce k), b ∉ U → |p b * nU A (insert b U) - nU A U| ≤ θ * nU A U)
    (hx : 2 * (k : ℝ) ^ 2 * θ ≤ 1) :
    |nU A univ * ∏ b, p b - nU A ∅| ≤ 2 * (k : ℝ) ^ 2 * θ * nU A ∅ := by
  have h0 : 0 ≤ nU A ∅ := nU_nonneg
  have main : ∀ U : Finset (Ce k), |nU A U * ∏ b ∈ U, p b - nU A ∅| ≤ 2 * U.card * θ * nU A ∅ := by
    intro U
    induction U using Finset.induction with
    | empty => simp
    | insert b U hb ih =>
      have hU : (U.card : ℝ) ≤ (k : ℝ) ^ 2 := by
        have := card_le_univ U
        rw [card_Ce] at this; exact_mod_cast this
      set R := nU A U * ∏ b ∈ U, p b with hR
      have hP0 : 0 ≤ ∏ b ∈ U, p b := prod_nonneg fun b _ => hp0 b
      have h1 : R ≤ 2 * nU A ∅ := by
        have h2 := (abs_le.1 ih).2
        have h3 : 2 * (U.card : ℝ) * θ ≤ 1 := le_trans (by nlinarith) hx
        nlinarith
      have h4 : |nU A (insert b U) * ∏ b ∈ insert b U, p b - R| ≤ θ * R := by
        rw [prod_insert hb]
        have e : nU A (insert b U) * (p b * ∏ b ∈ U, p b) - R = (p b * nU A (insert b U) - nU A U) * ∏ b ∈ U, p b := by
          rw [hR]; ring
        rw [e, abs_mul, abs_of_nonneg hP0]
        refine (mul_le_mul_of_nonneg_right (hstep U b hb) hP0).trans (le_of_eq (by rw [hR]; ring))
      have h5 : θ * R ≤ θ * (2 * nU A ∅) := mul_le_mul_of_nonneg_left h1 hθ
      rw [card_insert_of_notMem hb]
      refine (abs_sub_le _ R _).trans ((add_le_add (h4.trans h5) ih).trans (le_of_eq ?_))
      push_cast; ring
  have h := main univ
  rw [card_univ, card_Ce] at h
  push_cast at h
  exact h

theorem nU_empty : nU A ∅ = (Fl (Om (cellsH A)) ERow).card * (Fl (Om (cellsH A)) ECol).card := by
  have hmix : ∀ τ τ' : Ce k → Perm (Fin N × Fin 2), mix ∅ τ τ' = τ' := fun τ τ' => by funext c; unfold mix; simp
  unfold nU ZU
  simp only [hmix]
  rw [← sum_ch, ← sum_ch, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun τ' _ => ?_
  unfold ch
  by_cases a : ERow τ <;> by_cases b : ECol τ' <;> simp [a, b]

theorem nU_univ : nU A univ = (Om (cellsH A)).card * (Fl (Om (cellsH A)) fun τ => ERow τ ∧ ECol τ).card := by
  have hmix : ∀ τ τ' : Ce k → Perm (Fin N × Fin 2), mix univ τ τ' = τ := fun τ τ' => by funext c; unfold mix; simp
  unfold nU ZU
  simp only [hmix]
  rw [sum_const, nsmul_eq_mul, sum_ch]

/-- The probability that a cell has no cycle. -/
theorem prod_pH {h : ℕ} (hh : 1 ≤ h) : ∀ m : ℕ, ∏ t ∈ range m, ((2 * h + 2 * t : ℝ) / (2 * h + 2 * t + 1)) = pH (h + m) / pH h := by
  intro m
  have hp := (pH_pos h).ne'
  induction m with
  | zero => rw [range_zero, prod_empty, Nat.add_zero, div_self hp]
  | succ m ih =>
    rw [prod_range_succ, ih, ← Nat.add_assoc, pH_succ (by omega)]
    push_cast
    field_simp

theorem acyc_eq (h : Ce k → ℕ) (hh : ∀ b, 1 ≤ h b) (hK : ∀ b, (cellsH A b).card = 2 * (h b + n2 A b)) :
    cellPr A (Acyc A) = ∏ b, pH (h b + n2 A b) / pH (h b) := by
  have hprod : cellPr A (Acyc A) = ∏ c, (((mOn (cellsH A c)).filter (CellAcyc (cellsH A c))).card : ℝ) /
      (mOn (cellsH A c)).card := by
    have e : Fl (Om (cellsH A)) (Acyc A) = Fintype.piFinset fun c => (mOn (cellsH A c)).filter (CellAcyc (cellsH A c)) := by
      ext τ
      rw [mem_Fl, mem_Om, Fintype.mem_piFinset]
      simp only [mem_filter]
      exact ⟨fun h c => ⟨h.1 c, h.2 c⟩, fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩⟩
    unfold cellPr
    rw [e]
    unfold Om
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  rw [hprod]
  refine prod_congr rfl fun c _ => ?_
  set a : Fin N → ℕ := fun v => (A v (ofLex c).1 (ofLex c).2).val with ha
  have ha2 : ∀ v, a v ≤ 2 := fun v => by have := (A v (ofLex c).1 (ofLex c).2).isLt; simp only [ha]; omega
  have hS : cellsH A c = halfs a := rfl
  have e2 : n2 A c = (univ.filter fun v => a v = 2).card := by
    unfold n2
    refine congrArg card (ext fun v => ?_)
    simp only [mem_filter, mem_univ, true_and, ha]
    exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩
  have hsum : (cellsH A c).card = (univ.filter fun v => a v = 1).card + 2 * (univ.filter fun v => a v = 2).card := by
    rw [hS, TwoFactorizations.Cell.card_halfs ha2, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := ha2 v
    interval_cases a v <;> simp
  have hKc := hK c
  have key := acyclicCells N (h c) (n2 A c) a ha2 (by rw [← e2] at hsum; omega) e2.symm
  have hm : ((mOn (cellsH A c)).card : ℝ) ≠ 0 := by
    rw [card_mOn, hKc, if_pos (even_two_mul _)]
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  rw [div_eq_iff hm, ← prod_pH (hh c)]
  exact key

end

end HamiltonDecompositions.Crs
