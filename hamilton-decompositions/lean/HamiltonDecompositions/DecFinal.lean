module

public import HamiltonDecompositions.DecSum

/-!
# `stepDecoupling : StepDecoupling`

The scale is `a = N^(1/200)`: the cells have at least `a^199/2` half-edges, `h ≥ a^199/4`, the paths are followed for
`ℓ = ⌈a^20⌉` steps. The relative error of a cell is `O(a^(-19))`, for `k² ≤ 4a²` cells.
-/

@[expose] public section

namespace HamiltonDecompositions.Crs

open Finset Filter Equiv
open OneFactorizations.Common (mOn mem_mOn Om mem_Om)
open TwoFactorizations (bsize profiles Atypical cellM)
open TwoFactorizations.Cell (cellsH Fl mem_Fl card_cellsH)
open TwoFactorizations.SmallBlk (As As_nonneg As_pow tendsto_As bsize_le_As)
open HamiltonDecompositions.LH
open scoped Classical Topology

noncomputable section

/-- The error of a cell in the scale `a`. -/
theorem theta_le {C₁ C₂ a h K lam ℓ Km : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (ha : 4 ≤ a) (hh : a ^ 199 / 4 ≤ h) (hK0 : 0 ≤ K)
    (hK : K ≤ a ^ 200) (hlam : lam = 2 * a ^ 180) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * a ^ 20) (hKm : Km = a ^ 199 / 2) :
    C₁ * (1 + lam) / h + C₁ * (1 / h + 2 * √h / h) * (K * (ℓ * (C₂ / Km))) ≤ (12 * C₁ + 48 * (C₁ * C₂)) / a ^ 3 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  rw [add_div]
  refine add_le_add ?_ ?_
  · rw [div_le_div_iff₀ hh0 (by positivity), hlam]
    have h1 : 1 ≤ a ^ 180 := one_le_pow₀ ha1
    have h2 : a ^ 180 * a ^ 3 ≤ a ^ 199 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
    calc C₁ * (1 + 2 * a ^ 180) * a ^ 3 ≤ C₁ * (3 * a ^ 180) * a ^ 3 := by gcongr; linarith
      _ = 3 * C₁ * (a ^ 180 * a ^ 3) := by ring
      _ ≤ 3 * C₁ * (4 * h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12 * C₁ * h := by ring
  · -- `√h ≥ a^99 / 2`
    have hs0 : 0 < √h := Real.sqrt_pos.2 hh0
    have hss : √h * √h = h := Real.mul_self_sqrt hh0.le
    have hs : a ^ 99 / 2 ≤ √h := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : a ^ 198 ≤ a ^ 199 := pow_le_pow_right₀ ha1 (by norm_num)
      calc (a ^ 99 / 2) ^ 2 = a ^ 198 / 4 := by ring
        _ ≤ h := by linarith
    have hs1 : 1 ≤ √h := by
      have h1 := pow_le_pow_left₀ (by norm_num) ha 99
      have h2 : (4 : ℝ) ≤ 4 ^ 99 := le_self_pow₀ (by norm_num) (by norm_num)
      linarith
    have b1 : 1 / h + 2 * √h / h ≤ 6 / a ^ 99 := by
      have h1 : 1 / h + 2 * √h / h ≤ 3 / √h := by
        rw [← add_div, div_le_div_iff₀ hh0 hs0]
        nlinarith
      refine h1.trans ?_
      rw [div_le_div_iff₀ hs0 (by positivity)]
      linarith
    have b2 : K * (ℓ * (C₂ / Km)) ≤ 4 * C₂ * a ^ 21 := by
      rw [hKm]
      calc K * (ℓ * (C₂ / (a ^ 199 / 2))) ≤ a ^ 200 * (2 * a ^ 20 * (C₂ / (a ^ 199 / 2))) := by gcongr
        _ = 4 * C₂ * a ^ 21 := by field_simp; ring
    calc C₁ * (1 / h + 2 * √h / h) * (K * (ℓ * (C₂ / Km))) ≤ C₁ * (6 / a ^ 99) * (4 * C₂ * a ^ 21) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left b1 hC₁) b2 ?_ (by positivity)
          rw [hKm]; positivity
      _ = 24 * (C₁ * C₂) * (a ^ 21 / a ^ 99) := by ring
      _ ≤ 24 * (C₁ * C₂) * (1 / a ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ ha1 (by norm_num)
      _ ≤ 48 * (C₁ * C₂) / a ^ 3 := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hC₁ hC₂]) (by positivity)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **(5.4)**: the rows and the columns are asymptotically independent when no cell has a cycle. -/
theorem stepDecoupling : StepDecoupling := by
  intro _ _ _ C ε hε
  obtain ⟨C₁, C₂, hC₁, hC₂, hstep⟩ := dec_step
  set C0 := max C 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  set cc : ℝ := 12 * C₁ + 48 * (C₁ * C₂) with hcc
  have hcc0 : 0 ≤ cc := by positivity
  have hdiv : ∀ (c : ℝ) {σ : ℝ}, 0 < σ → ∀ᶠ n in atTop, c / As n ≤ σ := fun c σ hσ =>
    TwoFactorizations.SmallBlk.ev_const_div c hσ
  filter_upwards [tendsto_As.eventually_ge_atTop 4, hdiv C0 (show (0 : ℝ) < 1 / 10 by norm_num),
    hdiv (8 * cc) (show (0 : ℝ) < min ε 1 by positivity)] with n ha4 e1 e2 k hk3 hkb
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < k := by linarith
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
  have hka : (k : ℝ) ≤ 2 * As n := by
    have h : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
    linarith [bsize_le_As n]
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hN]
  intro A hA htA
  have hNa : (N : ℝ) = As n ^ 200 := by rw [hN]; exact (As_pow n).symm
  obtain ⟨a, haeq⟩ : ∃ a, a = As n := ⟨_, rfl⟩
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hneg : ((N : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) = (As n ^ 20)⁻¹ := by
    have h20 : As n ^ 20 = ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
      unfold TwoFactorizations.SmallBlk.As
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [Real.rpow_neg (Nat.cast_nonneg _), hN, ← h20]
  rw [← haeq] at ha4 e1 e2 ha1 ha0 hka hNa hneg
  have hN0 : (0 : ℝ) < N := by rw [hNa]; positivity
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ N := by rw [hNa]; exact le_trans (by linarith) (le_self_pow₀ ha1 (by norm_num))
    exact_mod_cast this
  -- no matching at all
  rcases (Om (cellsH A)).eq_empty_or_nonempty with h0 | hne
  · have : ∀ P, cellPr A P = 0 := by intro P; unfold cellPr; rw [h0]; simp
    rw [this, this, this]; simp
  -- the typical profile
  set δ := C0 / a ^ 20 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hinv : (a ^ 20)⁻¹ ≤ a⁻¹ := inv_anti₀ ha0 (le_self_pow₀ ha1 (by norm_num))
  have hδ1 : δ ≤ 1 / 10 := by
    refine le_trans ?_ e1
    rw [hδ, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hC00
  have hCd : C * ((N : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 10 := by
    refine le_trans ?_ hδ1
    rw [hneg, hδ, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have htA' := htA
  unfold TwoFactorizations.Atypical at htA'
  simp only [not_or] at htA'
  obtain ⟨t1, t2, _, _⟩ := htA'
  set w : ℝ := (N : ℝ) / k with hw
  have hw0 : 0 < w := by positivity
  have hKb : ∀ c : Ce k, |((cellsH A c).card : ℝ) - 2 * w| ≤ 1 / 5 * w := by
    intro c
    rw [card_cellsH]
    have h1 := le_of_not_gt fun h => t1 ⟨(ofLex c).1, (ofLex c).2, h⟩
    have h2 : 2 * (N : ℝ) / k = 2 * w := by rw [hw]; ring
    rw [h2] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hCd (by positivity)).trans (le_of_eq (by ring)))
  have hn2 : ∀ c : Ce k, (n2 A c : ℝ) ≤ 11 / 50 * w := by
    intro c
    have h1 := (abs_le.1 (le_of_not_gt fun h => t2 ⟨(ofLex c).1, (ofLex c).2, h⟩)).2
    have h2 : (N : ℝ) / (k * (2 * k - 1)) ≤ w / 5 := by
      rw [hw, div_div]
      exact div_le_div_of_nonneg_left hN0.le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hkpos.le)
    have h3 : 0 ≤ (N : ℝ) / (k * (2 * k - 1)) := by positivity
    have h4 := mul_le_mul_of_nonneg_right hCd h3
    unfold n2
    linarith
  have hwa : a ^ 199 / 2 ≤ w := by
    rw [hw, div_le_div_iff₀ two_pos hkpos, hNa]
    calc a ^ 199 * k ≤ a ^ 199 * (2 * a) := mul_le_mul_of_nonneg_left hka (by positivity)
      _ = a ^ 200 * 2 := by ring
  -- half the number of the vertices of degree one
  have hex : ∀ c : Ce k, ∃ h : ℕ, (cellsH A c).card = 2 * (h + n2 A c) ∧ a ^ 199 / 4 ≤ (h : ℝ) := by
    intro c
    obtain ⟨τ, hτ⟩ := hne
    obtain ⟨r, hr⟩ := card_even (mem_Om.1 hτ c)
    have h1 := (abs_le.1 (hKb c)).1
    have h2 := hn2 c
    have h3 : ((cellsH A c).card : ℝ) = 2 * r := by exact_mod_cast (by omega : (cellsH A c).card = 2 * r)
    have h4 : n2 A c ≤ r := by
      have : (n2 A c : ℝ) ≤ r := by linarith
      exact_mod_cast this
    refine ⟨r - n2 A c, by omega, ?_⟩
    rw [Nat.cast_sub h4]
    linarith
  choose h hh1 hh2 using hex
  -- the parameters
  set ℓ := ⌈a ^ 20⌉₊ with hℓ
  have hℓ1 : a ^ 20 ≤ ℓ := Nat.le_ceil _
  have h20 : 1 ≤ a ^ 20 := one_le_pow₀ ha1
  have hℓ2 : (ℓ : ℝ) ≤ 2 * a ^ 20 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a ^ 20)).le
    linarith
  have hℓ0 : 0 < ℓ := by
    have : (0 : ℝ) < ℓ := by linarith
    exact_mod_cast this
  have hbig : 64 * a ^ 180 ≤ a ^ 199 := by
    have h1 : a ^ 180 * a ^ 3 ≤ a ^ 199 := by rw [← pow_add]; exact pow_le_pow_right₀ ha1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha4 3) (by positivity : 0 ≤ a ^ 180)
    norm_num at h2
    linarith
  have h180 : a ^ 20 ≤ a ^ 180 := pow_le_pow_right₀ ha1 (by norm_num)
  have hKlow : ∀ c : Ce k, a ^ 199 / 2 ≤ ((cellsH A c).card : ℝ) := by
    intro c; have := (abs_le.1 (hKb c)).1; linarith
  have hKup : ∀ c : Ce k, ((cellsH A c).card : ℝ) ≤ a ^ 200 := by
    intro c
    have h1 := (abs_le.1 (hKb c)).2
    have h2 : w ≤ N / 3 := div_le_div_of_nonneg_left hN0.le (by norm_num) hk'
    rw [← hNa]; linarith
  have hℓK : ∀ c : Ce k, 4 * ℓ + 8 ≤ (cellsH A c).card := by
    intro c
    have h1 := hKlow c
    have : (4 * ℓ + 8 : ℝ) ≤ (cellsH A c).card := by linarith
    exact_mod_cast this
  have hh0 : ∀ c, 1 ≤ h c := by
    intro c
    have : (0 : ℝ) < h c := lt_of_lt_of_le (by positivity) (hh2 c)
    exact_mod_cast this
  set θ : ℝ := cc / a ^ 3 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hone : ∀ (U : Finset (Ce k)) (b : Ce k), b ∉ U →
      |pH (h b + n2 A b) / pH (h b) * nU A (insert b U) - nU A U| ≤ θ * nU A U := by
    intro U b hb
    have h1 := hstep (ℓ := ℓ) (Km := a ^ 199 / 2) (lam := 2 * a ^ 180) hA hN3 hne hb (hh0 b) (hh1 b) (by positivity) hKlow hℓK hℓ0
      (by
        rw [div_le_iff₀ (by exact_mod_cast hℓ0), hNa]
        have h2 : a ^ 200 = a ^ 180 * a ^ 20 := by ring
        rw [h2]
        have := mul_le_mul_of_nonneg_left hℓ1 (by positivity : 0 ≤ a ^ 180)
        linarith) (by have := hh2 b; linarith)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ nU_nonneg)
    exact theta_le hC₁ hC₂ ha4 (hh2 b) (Nat.cast_nonneg _) (hKup b) rfl (Nat.cast_nonneg _) hℓ2 rfl
  have hκ : 2 * (k : ℝ) ^ 2 * θ ≤ min ε 1 := by
    refine le_trans ?_ e2
    have h1 : (k : ℝ) ^ 2 ≤ 4 * a ^ 2 := by
      have := pow_le_pow_left₀ hkpos.le hka 2
      linarith [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
    calc 2 * (k : ℝ) ^ 2 * θ ≤ 2 * (4 * a ^ 2) * θ := by gcongr
      _ = 8 * cc / a := by rw [hθ]; field_simp; ring
  have hch := dec_chain (A := A) (fun b => div_nonneg (pH_pos (h b + n2 A b)).le (pH_pos (h b)).le) hθ0 hone
    (hκ.trans (min_le_right _ _))
  rw [← acyc_eq h hh0 hh1, nU_univ, nU_empty] at hch
  -- back to the probabilities
  set Ω : ℝ := ((Om (cellsH A)).card : ℝ) with hΩ
  have hΩ0 : 0 < Ω := by rw [hΩ]; exact_mod_cast card_pos.2 hne
  have q : ∀ P, ((Fl (Om (cellsH A)) P).card : ℝ) = cellPr A P * Ω := by
    intro P; unfold cellPr; rw [hΩ]; field_simp
  rw [q, q, q] at hch
  have hR := cellPr_nonneg A ERow
  have hCo := cellPr_nonneg A ECol
  have e : Ω * (cellPr A (fun τ => ERow τ ∧ ECol τ) * Ω) * cellPr A (Acyc A) - cellPr A ERow * Ω * (cellPr A ECol * Ω) =
      Ω ^ 2 * (cellPr A (fun τ => ERow τ ∧ ECol τ) * cellPr A (Acyc A) - cellPr A ERow * cellPr A ECol) := by ring
  rw [e, abs_mul, abs_of_pos (pow_pos hΩ0 2)] at hch
  have h9 : 2 * (k : ℝ) ^ 2 * θ * (cellPr A ERow * Ω * (cellPr A ECol * Ω)) =
      Ω ^ 2 * (2 * (k : ℝ) ^ 2 * θ * (cellPr A ERow * cellPr A ECol)) := by ring
  rw [h9] at hch
  refine (le_of_mul_le_mul_left hch (pow_pos hΩ0 2)).trans ?_
  exact mul_le_mul_of_nonneg_right (hκ.trans (min_le_left _ _)) (mul_nonneg hR hCo)

end

end HamiltonDecompositions.Crs
