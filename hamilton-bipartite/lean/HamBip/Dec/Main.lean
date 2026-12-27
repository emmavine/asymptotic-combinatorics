module

public import HamBip.Dec.Final

/-!
# `stepDecoupling`
-/

@[expose] public section

namespace HamBip.Dec

open Finset Equiv Filter
open LatinSeq (cell Atypical bsize)
open LatinSeq.SmallBlock (cells Tup mem_cells)
open LatinSeq.Counting (As As_nonneg As_pow As_pow_twenty tendsto_As bsize_le_As)
open scoped Classical Topology

noncomputable section

theorem sg_cases {n k : ℕ} (π ψ : Fin n → Perm (Fin k)) : sg π ψ = 1 ∨ sg π ψ = -1 := by
  have e : sg π ψ = (((∏ u, Perm.sign (π u)) * ∏ v, Perm.sign (ψ v) : ℤˣ) : ℤ) := by unfold sg; push_cast; rfl
  rw [e]
  rcases Int.units_eq_one_or ((∏ u, Perm.sign (π u)) * ∏ v, Perm.sign (ψ v)) with h | h <;> rw [h]
  · exact .inl rfl
  · exact .inr rfl

/-- The error term is negligible. -/
theorem small_error {A X ε : ℝ} (hε : 0 < ε) (hA : 2000 ≤ A) (hAε : 1 / ε ≤ A) (h3 : 2000 * A ^ 2 ≤ X) {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ A) :
    48 * M ^ 2 * Real.exp (A ^ 2) * Real.exp (-(X / 4)) ≤ ε * Real.exp (-(404 * A ^ 2)) := by
  have A0 : 0 < A := by linarith
  have h1 : 48 * M ^ 2 ≤ Real.exp (48 * A ^ 2) := by
    have h2 : M ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have := Real.add_one_le_exp (48 * A ^ 2)
    linarith
  have h4 : Real.exp (-A) ≤ ε := by
    have h5 : A ≤ Real.exp A := by have := Real.add_one_le_exp A; linarith
    rw [Real.exp_neg]
    have h6 : (Real.exp A)⁻¹ ≤ A⁻¹ := inv_anti₀ A0 h5
    have h7 : A⁻¹ ≤ ε := by
      rw [inv_le_comm₀ A0 hε, ← one_div]; exact hAε
    exact h6.trans h7
  calc 48 * M ^ 2 * Real.exp (A ^ 2) * Real.exp (-(X / 4)) ≤ Real.exp (48 * A ^ 2) * Real.exp (A ^ 2) * Real.exp (-(X / 4)) := by gcongr
    _ = Real.exp (453 * A ^ 2 - X / 4) * Real.exp (-(404 * A ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-A) * Real.exp (-(404 * A ^ 2)) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-- The powers of the scale: `V = a^19`, `B = a^20`, `X = a^160`, `D = a^180`, `W = a^199`. -/
theorem scale {A n : ℝ} (hA : 2000 ≤ A) (hn : n = A ^ 200) : ∃ V B X D W : ℝ, B = A ^ 20 ∧ 2000 * A ^ 2 ≤ X ∧ n = D * B ∧ n = W * A ∧ W = V * D ∧
    A ≤ V ∧ A ^ 3 ≤ V ∧ A ^ 2 ≤ B ∧ 1 ≤ B ∧ B ≤ D ∧ 16 * B ≤ W ∧ 16 * A ^ 2 ≤ n ∧ D ^ 2 / (4 * n) = X / 4 := by
  have A1 : 1 ≤ A := by linarith
  have A0 : 0 < A := by linarith
  have mono : ∀ p q : ℕ, p ≤ q → A ^ p ≤ A ^ q := fun p q h => pow_le_pow_right₀ A1 h
  have sixteen : ∀ p q : ℕ, p + 1 ≤ q → 16 * A ^ p ≤ A ^ q := fun p q h => by
    calc 16 * A ^ p ≤ A * A ^ p := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = A ^ (p + 1) := (pow_succ' A p).symm
      _ ≤ A ^ q := mono _ _ h
  refine ⟨A ^ 19, A ^ 20, A ^ 160, A ^ 180, A ^ 199, rfl, ?_, ?_, ?_, ?_, ?_, mono _ _ (by norm_num), mono _ _ (by norm_num), one_le_pow₀ A1,
    mono _ _ (by norm_num), sixteen _ _ (by norm_num), ?_, ?_⟩
  · calc 2000 * A ^ 2 ≤ A * A ^ 2 := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = A ^ 3 := by ring
      _ ≤ A ^ 160 := mono _ _ (by norm_num)
  · rw [hn, ← pow_add]
  · rw [hn, ← pow_succ]
  · rw [← pow_add]
  · simpa using mono 1 19 (by norm_num)
  · rw [hn]; exact sixteen _ _ (by norm_num)
  · rw [hn, div_eq_div_iff (by positivity) (by norm_num), ← pow_mul, mul_comm (4 : ℝ), ← mul_assoc, ← pow_add]

set_option maxHeartbeats 800000 in
/-- **Proposition 5.2, upper bound.** -/
theorem stepDecoupling : StepDecoupling := by
  intro hT hE hO C ε hε
  obtain ⟨Cc, Cc0, H⟩ := chain hT hE
  obtain ⟨C', C'0, hO⟩ := hO C
  set c0 : ℝ := |C| with hc0
  have c00 : 0 ≤ c0 := abs_nonneg C
  set c1 : ℝ := 8 * c0 + 9 with hc1
  set c2 : ℝ := 4 * Cc * (c1 + 2) with hc2
  have c20 : 0 ≤ c2 := by positivity
  filter_upwards [hO, eventually_ge_atTop 1, tendsto_As.eventually_ge_atTop 2000, tendsto_As.eventually_ge_atTop (1 / ε),
    tendsto_As.eventually_ge_atTop (32 * c1), tendsto_As.eventually_ge_atTop (16 * c2), tendsto_As.eventually_ge_atTop (16 * c2 * (4 / ε)),
    tendsto_As.eventually_ge_atTop (2 * C'), tendsto_As.eventually_ge_atTop (2 * c0)]
    with n hO hn a1 a2 a3 a4 a5 a6 a7 m hm hmb π ψ hty
  obtain ⟨hcomp, ht1, ht2⟩ := hty
  -- the negative sign
  rcases sg_cases π ψ with hs | hs
  swap
  · have : cellP π ψ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) = 0 := by
      rw [cellP_ind, sum_eq_zero fun g _ => ind_neg fun q => ?_, zero_div]
      have := sign_balance hn g q.1 q.2
      rw [hs] at this; norm_num at this
    rw [this, hs]; norm_num
  -- the scale
  set A : ℝ := As n with hA
  have A0 : 0 < A := by linarith
  have A1 : 1 ≤ A := by linarith
  obtain ⟨V, B, X, D, W, hB, hXA, nDB, nWA, WVD, AV, AV3, AB, B1, BD, BW, An, DX⟩ := scale a1 (As_pow n).symm
  have V0 : 0 < V := by linarith
  have B0 : 0 < B := by linarith
  have D1 : 1 ≤ D := B1.trans BD
  have D0 : 0 < D := by linarith
  have W0 : 0 < W := by rw [WVD]; positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have mA : (m : ℝ) ≤ A := le_trans (by exact_mod_cast hmb) (bsize_le_As n)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  have inv10 : (n : ℝ) ^ (-(1 / 10 : ℝ)) = 1 / B := by rw [Real.rpow_neg (Nat.cast_nonneg _), ← As_pow_twenty, one_div, hB]
  clear hB
  set η : ℝ := c0 / B with hη
  have η0 : 0 ≤ η := by positivity
  have AB1 : A ≤ B := le_trans (by rw [pow_two]; exact le_mul_of_one_le_right A0.le A1) AB
  have ηh : η ≤ 1 / 2 := by
    rw [hη, div_le_iff₀ B0]; linarith
  have eη : |C| * (n : ℝ) ^ (-(1 / 10 : ℝ)) = η := by rw [inv10, hη]; ring
  have s1 : Sz η π := eη ▸ sz_of (by omega) ht1
  have s2 : Sz η ψ := eη ▸ sz_of (by omega) ht2
  have hc : ∀ c, (cells ψ c).card = (cells π c).card := fun c => (hcomp _ _).symm
  -- the sizes of the cells
  set Km : ℝ := n / (4 * m) with hKm
  have Km0 : 0 < Km := by positivity
  have hK : ∀ c, Km ≤ (cells π c).card := by
    intro c
    have h := (abs_le.1 (s1.1 c)).1
    have e : (n : ℝ) / (2 * m : ℕ) = 2 * Km := by rw [hKm]; push_cast; field_simp; norm_num
    rw [e] at h
    have h2 : η * (2 * Km) ≤ 1 / 2 * (2 * Km) := mul_le_mul_of_nonneg_right ηh (by positivity)
    linarith
  have KA : W / 4 ≤ Km := by
    rw [hKm, nWA, div_le_div_iff₀ (by norm_num) (by positivity)]
    have : W * m ≤ W * A := mul_le_mul_of_nonneg_left mA W0.le
    linarith
  -- the length of the paths
  set ℓ : ℕ := ⌊B⌋₊ with hℓ
  have ℓ1 : 1 ≤ ℓ := Nat.floor_pos.2 B1
  have ℓ1' : (1 : ℝ) ≤ ℓ := by exact_mod_cast ℓ1
  have ℓu : (ℓ : ℝ) ≤ B := Nat.floor_le B0.le
  have ℓl : B / 2 ≤ ℓ := by have := Nat.lt_floor_add_one B; rw [← hℓ] at this; linarith
  have hKℓ : ∀ c, 2 * ℓ + 2 ≤ (cells π c).card := by
    intro c
    have h1 : (2 * ℓ + 2 : ℝ) ≤ W / 4 := by linarith
    exact_mod_cast h1.trans (KA.trans (hK c))
  -- the errors
  have ηn : η * n = c0 * D := by rw [hη, nDB]; field_simp
  set Δ : ℝ := 8 * η * n + D with hΔ
  have eΔ : Δ = (8 * c0 + 1) * D := by rw [hΔ, mul_assoc, ηn]; ring
  have Δ0 : 0 < Δ := by rw [eΔ]; positivity
  have long : 4 * (n : ℝ) / ℓ ≤ 8 * D := by
    rw [div_le_iff₀ (by linarith), nDB]
    calc 4 * (D * B) = 8 * D * (B / 2) := by ring
      _ ≤ 8 * D * ℓ := mul_le_mul_of_nonneg_left ℓl (by positivity)
  set E : ℝ := Δ + 4 * n / ℓ with hEd
  have E0 : 0 ≤ E := by positivity
  have hEu : E ≤ c1 * D := by rw [hEd, eΔ, hc1]; linarith
  have hsmall : ∀ c, E ≤ ((cells π c).card : ℝ) / 8 := by
    intro c
    have h1 : c1 * D ≤ W / 32 := by
      have : 32 * c1 * D ≤ V * D := mul_le_mul_of_nonneg_right (a3.trans AV) D0.le
      rw [WVD]; linarith
    linarith [hK c]
  set a : ℝ := Cc * ((ℓ + E + 1) / Km) with ha
  have a0 : 0 ≤ a := by positivity
  have au : a ≤ c2 / V := by
    have h1 : (ℓ : ℝ) + E + 1 ≤ (c1 + 2) * D := by linarith
    have h2 : (ℓ + E + 1) / Km ≤ (c1 + 2) * D / (W / 4) := div_le_div₀ (by positivity) h1 (by positivity) KA
    have h3 : (c1 + 2) * D / (W / 4) = 4 * (c1 + 2) / V := by rw [WVD]; field_simp
    calc a ≤ Cc * (4 * (c1 + 2) / V) := mul_le_mul_of_nonneg_left (h2.trans h3.le) Cc0
      _ = c2 / V := by rw [hc2]; ring
  have a_quarter : a ≤ 1 / 4 := by
    refine au.trans ?_
    rw [div_le_iff₀ V0]; linarith
  -- `θ`
  set k1 : ℝ := ((2 * m : ℕ) : ℝ) - 1 with hk1
  have k13 : 3 ≤ k1 := by
    have : (4 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
    rw [hk1]; linarith
  set θ : ℝ := 1 / k1 ^ 2 with hθ
  have θ0 : 0 ≤ θ := by positivity
  have θ9 : θ ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by
    have := pow_le_pow_left₀ (by norm_num) k13 2
    linarith)
  -- the exceptional events
  set e : ℝ := Real.exp (-(X / 4)) with he
  have ee : Real.exp (-(D ^ 2 / (4 * n))) = e := by rw [he, DX]
  have κn : ∀ c, ((cells π c).card : ℝ) ≤ n := fun c => by
    have := card_le_univ (cells π c); rw [Fintype.card_fin] at this; exact_mod_cast this
  have hX : ∀ β U, ((univ.filter fun τ : Tup (cells π) (cells ψ) => θ * (cells π β).card + Δ ≤ ((Dr β U τ).card : ℝ)).card : ℝ) ≤
      e * Fintype.card (Tup (cells π) (cells ψ)) := by
    intro β U
    have h1 := direct hm hn hc s1 s2 η0 ηh D0 β U (by
      have h2 := hsmall β
      have h3 := κn β
      have h4 : θ * ((cells π β).card : ℝ) ≤ 1 / 9 * (cells π β).card := mul_le_mul_of_nonneg_right θ9 (Nat.cast_nonneg _)
      have h5 : 0 ≤ 4 * (n : ℝ) / ℓ := by positivity
      have h6 : (0 : ℝ) ≤ (cells π β).card := Nat.cast_nonneg _
      change θ * ((cells π β).card : ℝ) + 8 * η * n + D ≤ n
      linarith)
    rw [ee] at h1
    exact h1
  have mA2 : (m : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ m0.le mA 2
  have m16 : 16 * (m : ℝ) ^ 2 ≤ n := by linarith
  have ch := H (π := π) (ψ := ψ) ℓ Km θ Δ e hm ℓ1 Km0 hK hKℓ hc θ0 θ9 Δ0 (Real.exp_pos _).le hsmall hX
    (fun β γ x y => two_common (by omega) s2 ηh m16 β γ x y) a_quarter
  -- the number of the families
  have hN : 0 < Fintype.card (Tup (cells π) (cells ψ)) := by
    have : Nonempty (Tup (cells π) (cells ψ)) := ⟨fun c => Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc c])⟩
    exact Fintype.card_pos
  set N : ℝ := (Fintype.card (Tup (cells π) (cells ψ)) : ℝ) with hNd
  have N0 : 0 < N := by rw [hNd]; exact_mod_cast hN
  set Pi : ℝ := (∏ a, cellP π ψ (RowH a)) * ∏ a, cellP π ψ (ColH a) with hPi
  rw [NN_univ, NN_empty hN, ← hNd, ← hPi] at ch
  set G : ℝ := (1 + 4 * a) ^ (4 * m ^ 2) with hG
  set ρ : ℝ := (1 - θ)⁻¹ with hρ
  have t0 : 0 < 1 - θ := by linarith
  have ρ1 : 1 ≤ ρ := (one_le_inv₀ t0).2 (by linarith)
  -- `G` is close to `1`
  have GE : G ≤ Real.exp (16 * c2 / A) := by
    have h1 : 1 + 4 * a ≤ Real.exp (4 * a) := by have := Real.add_one_le_exp (4 * a); linarith
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    calc 4 * (m : ℝ) ^ 2 * (4 * a) ≤ 4 * A ^ 2 * (4 * (c2 / A ^ 3)) := by
          refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (au.trans (div_le_div_of_nonneg_left c20 (by positivity) AV3)) (by norm_num))
            (by positivity) (by positivity)
      _ = 16 * c2 / A := by field_simp; ring
  have x0 : 0 ≤ 16 * c2 / A := by positivity
  have x1 : 16 * c2 / A ≤ 1 := by rw [div_le_one A0]; exact a4
  have x2 : 16 * c2 / A ≤ ε / 4 := by
    rw [div_le_iff₀ A0]
    have := mul_le_mul_of_nonneg_left a5 (by positivity : 0 ≤ ε / 4)
    calc 16 * c2 = ε / 4 * (16 * c2 * (4 / ε)) := by field_simp
      _ ≤ ε / 4 * A := this
  have ex : Real.exp (16 * c2 / A) ≤ 1 + 2 * (16 * c2 / A) := by
    have := Real.abs_exp_sub_one_le (x := 16 * c2 / A) (by rw [abs_of_nonneg x0]; exact x1)
    rw [abs_of_nonneg x0] at this
    linarith [(abs_le.1 this).2]
  have G1 : G ≤ 1 + ε / 2 := by linarith
  have G3 : G ≤ 3 := by linarith
  have G0 : 0 ≤ G := by positivity
  -- the product is not too small
  have low : ∀ q : ℝ, |q - rowPH n (2 * m)| ≤ C' * m * (n : ℝ) ^ (-(1 / 10 : ℝ)) * rowPH n (2 * m) → 1 / (3 * n : ℝ) ≤ q := by
    intro q hq
    have h1 := rowPH_lower hm hn
    have h2 : C' * m * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 2 := by
      rw [inv10, mul_one_div, div_le_iff₀ (by positivity)]
      have h3 : C' * m ≤ C' * A := mul_le_mul_of_nonneg_left mA C'0
      have h4 : 2 * C' * A ≤ A * A := mul_le_mul_of_nonneg_right a6 A0.le
      linarith [show A * A = A ^ 2 by ring]
    have r0 : 0 ≤ rowPH n (2 * m) := le_trans (by positivity) h1
    have h3 := mul_le_mul_of_nonneg_right h2 r0
    have h4 := (abs_le.1 hq).1
    have h5 : 2 / (3 * n : ℝ) = 2 * (1 / (3 * n)) := by ring
    rw [h5] at h1
    linarith
  have n30 : 0 ≤ 1 / (3 * n : ℝ) := by positivity
  have PiL : Real.exp (-(404 * A ^ 2)) ≤ Pi := by
    have h1 : (1 / (3 * n : ℝ)) ^ m ≤ ∏ a, cellP π ψ (RowH a) := by
      have := Finset.prod_le_prod₀ (s := (univ : Finset (Fin m))) (f := fun _ => 1 / (3 * n : ℝ)) (fun a _ => n30) fun a _ => low _ (hO m hm hmb π ψ ⟨hcomp, ht1, ht2⟩ a).1
      rwa [prod_const, card_univ, Fintype.card_fin] at this
    have h2 : (1 / (3 * n : ℝ)) ^ m ≤ ∏ a, cellP π ψ (ColH a) := by
      have := Finset.prod_le_prod₀ (s := (univ : Finset (Fin m))) (f := fun _ => 1 / (3 * n : ℝ)) (fun a _ => n30) fun a _ => low _ (hO m hm hmb π ψ ⟨hcomp, ht1, ht2⟩ a).2
      rwa [prod_const, card_univ, Fintype.card_fin] at this
    have h3 : (1 / (3 * n : ℝ)) ^ m * (1 / (3 * n : ℝ)) ^ m ≤ Pi := mul_le_mul h1 h2 (by positivity) ((pow_nonneg n30 _).trans h1)
    refine le_trans ?_ h3
    have h4 : 3 * (n : ℝ) ≤ Real.exp (202 * A) := by
      have h5 : A ≤ Real.exp A := by have := Real.add_one_le_exp A; linarith
      have h6 : (3 : ℝ) ≤ Real.exp (2 * A) := by have := Real.add_one_le_exp (2 * A); linarith
      calc 3 * (n : ℝ) ≤ Real.exp (2 * A) * Real.exp A ^ 200 := by
            rw [← As_pow n, ← hA]; exact mul_le_mul h6 (pow_le_pow_left₀ A0.le h5 _) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (202 * A) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have h7 : Real.exp (-(202 * A)) ≤ 1 / (3 * n : ℝ) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h4
    rw [← pow_add]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h7 (m + m))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h8 : (m : ℝ) * A ≤ A * A := mul_le_mul_of_nonneg_right mA A0.le
    calc -(404 * A ^ 2) = -(404 * (A * A)) := by ring
      _ ≤ -(404 * (m * A)) := by linarith
      _ = _ := by ring
  have Pi0 : 0 < Pi := lt_of_lt_of_le (Real.exp_pos _) PiL
  -- the error
  have ρE : ρ ^ (4 * m ^ 2) ≤ Real.exp (A ^ 2) := by
    have h1 : ρ ≤ Real.exp (1 / 8) := by
      have h2 : ρ ≤ 9 / 8 := by
        rw [hρ, inv_le_comm₀ t0 (by norm_num)]; norm_num; linarith
      have := Real.add_one_le_exp (1 / 8 : ℝ)
      linarith
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith [sq_nonneg A]
  have err := small_error hε a1 a2 hXA m0.le mA
  have ρm : 1 ≤ ρ ^ (2 * m ^ 2) := one_le_pow₀ ρ1
  have err' : ((4 * m ^ 2 : ℕ) : ℝ) * (2 * G * ρ ^ (4 * m ^ 2)) * (2 * e) ≤ ε * (Pi * ρ ^ (2 * m ^ 2)) := by
    calc ((4 * m ^ 2 : ℕ) : ℝ) * (2 * G * ρ ^ (4 * m ^ 2)) * (2 * e) ≤ ((4 * m ^ 2 : ℕ) : ℝ) * (2 * 3 * Real.exp (A ^ 2)) * (2 * e) := by gcongr
      _ = 48 * (m : ℝ) ^ 2 * Real.exp (A ^ 2) * e := by push_cast; ring
      _ ≤ ε * Real.exp (-(404 * A ^ 2)) := err
      _ ≤ ε * Pi := mul_le_mul_of_nonneg_left PiL hε.le
      _ ≤ ε * (Pi * ρ ^ (2 * m ^ 2)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right Pi0.le ρm) hε.le
  -- conclusion
  have fin1 : cellP π ψ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) ≤ 2 * G * ρ ^ (2 * m ^ 2) * Pi +
      ((4 * m ^ 2 : ℕ) : ℝ) * (2 * G * ρ ^ (4 * m ^ 2)) * (2 * e) := by
    rw [cellP_ind, ← hNd, div_le_iff₀ N0]
    refine le_of_mul_le_mul_right (ch.trans (le_of_eq ?_)) N0
    ring
  have eθ : ((1 - 1 / ((2 * m : ℝ) - 1) ^ 2) ^ (2 * m ^ 2))⁻¹ = ρ ^ (2 * m ^ 2) := by
    rw [hρ, inv_pow, hθ, hk1]; push_cast; rfl
  rw [eθ, hs, Int.cast_one]
  have fin2 : 2 * G * ρ ^ (2 * m ^ 2) * Pi ≤ 2 * (1 + ε / 2) * ρ ^ (2 * m ^ 2) * Pi := by gcongr
  calc cellP π ψ (fun g => (∀ a, RowH a g) ∧ ∀ a, ColH a g) ≤ 2 * (1 + ε / 2) * ρ ^ (2 * m ^ 2) * Pi + ε * (Pi * ρ ^ (2 * m ^ 2)) := by linarith
    _ = (1 + ε) * (1 + 1) * Pi * ρ ^ (2 * m ^ 2) := by ring

end

end HamBip.Dec
