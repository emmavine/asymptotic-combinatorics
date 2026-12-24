module

public import HamiltonDecompositions.HamRowFourier

/-!
# The asymptotics of the integral

The numbers of vertices of each pair of colours are `m (1 ± δ)`. Central box `[-ρ, ρ]^W`: the integrand is
`det (L/2 + iΔ) ∏ cos`, compared with the profile `L₀ = m (k I - J)`. Outside: the edges to the root give the decay.
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv MeasureTheory Complex
open scoped Classical Real

noncomputable section

/-! ## The Gaussian of the ideal profile -/

section gauss

variable {W : Type*} [Fintype W] [DecidableEq W]

def Q0 (θ : W → ℝ) : ℝ := (Fintype.card W + 1) * ∑ j, θ j ^ 2 - (∑ j, θ j) ^ 2

theorem sq_le_Q0 (θ : W → ℝ) : ∑ j, θ j ^ 2 ≤ Q0 θ := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset W)) (f := θ)
  rw [card_univ] at h
  unfold Q0; linarith

theorem continuous_Q0 : Continuous (Q0 (W := W)) := by unfold Q0; fun_prop

theorem integrable_sq {c : ℝ} (hc : 0 < c) : Integrable fun θ : W → ℝ => Real.exp (-c * ∑ j, θ j ^ 2) := by
  have e : (fun θ : W → ℝ => Real.exp (-c * ∑ j, θ j ^ 2)) = fun θ => ∏ j, Real.exp (-c * θ j ^ 2) := by
    funext θ; rw [mul_sum, Real.exp_sum]
  rw [e]
  exact Integrable.fintype_prod (f := fun (_ : W) (t : ℝ) => Real.exp (-c * t ^ 2))
    fun _ => integrable_exp_neg_mul_sq hc

theorem integral_sq (c : ℝ) : ∫ θ : W → ℝ, Real.exp (-c * ∑ j, θ j ^ 2) = √(π / c) ^ Fintype.card W := by
  have e : (fun θ : W → ℝ => Real.exp (-c * ∑ j, θ j ^ 2)) = fun θ => ∏ j, Real.exp (-c * θ j ^ 2) := by
    funext θ; rw [mul_sum, Real.exp_sum]
  rw [e, integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) fun _ : W => fun t : ℝ => Real.exp (-c * t ^ 2)]
  rw [prod_const, card_univ, integral_gaussian]

theorem integrable_Q0 {c : ℝ} (hc : 0 < c) : Integrable fun θ : W → ℝ => Real.exp (-c * Q0 θ) := by
  refine (integrable_sq (W := W) hc).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_Q0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (sq_le_Q0 θ) hc.le
  linarith

/-- `∫ exp (-c Q0) = k^(-(d-1)/2) (π/c)^(d/2)`. -/
def G0 (d : ℕ) (c : ℝ) : ℝ := √(π / c) ^ d * √(d + 1) / √(d + 1) ^ d

theorem integral_Q0 [Nonempty W] (c : ℝ) : ∫ θ : W → ℝ, Real.exp (-c * Q0 θ) = G0 (Fintype.card W) c := by
  set d := Fintype.card W with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set s := √((d : ℝ) + 1) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  set β : ℝ := (1 - s) / d with hβ
  have hβ' : β * d = 1 - s := by rw [hβ]; field_simp
  set A : Matrix W W ℝ := s • (1 : Matrix W W ℝ) + Matrix.of fun _ _ => β with hA
  have hdet : A.det = s ^ d / s := by
    have e : A = s • ((1 : Matrix W W ℝ) + Matrix.replicateCol Unit (fun _ => β / s) *
        Matrix.replicateRow Unit fun _ => (1 : ℝ)) := by
      ext i j
      simp only [hA, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique, smul_eq_mul]
      field_simp
    rw [e, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, ← hd]
    have : (1 : ℝ) + (fun _ : W => (1 : ℝ)) ⬝ᵥ (fun _ => β / s) = 1 / s := by
      unfold dotProduct
      rw [sum_const, card_univ, ← hd, nsmul_eq_mul, one_mul, ← mul_div_assoc, mul_comm (d : ℝ), hβ']
      field_simp
      ring
    rw [this]; ring
  have hdet0 : 0 < A.det := by rw [hdet]; positivity
  set T : (W → ℝ) →ₗ[ℝ] (W → ℝ) := Matrix.toLin' A with hT
  have hTdet : LinearMap.det T = A.det := LinearMap.det_toLin' A
  have hTa : ∀ θ j, T θ j = s * θ j + β * ∑ i, θ i := by
    intro θ j
    rw [hT, Matrix.toLin'_apply, hA, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, mul_sum]
  have hsq : ∀ θ, ∑ j, T θ j ^ 2 = Q0 θ := by
    intro θ
    set S := ∑ i, θ i with hS
    have : ∀ j, T θ j ^ 2 = s ^ 2 * θ j ^ 2 + (2 * s * β * S) * θ j + (β * S) ^ 2 := by
      intro j; rw [hTa, ← hS]; ring
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← hS, sum_const,
      card_univ, ← hd, nsmul_eq_mul]
    unfold Q0
    rw [← hd, ← hS, hs2]
    have key : 2 * s * β + d * β ^ 2 = -1 := by
      have : (d : ℝ) * β ^ 2 = β * (1 - s) := by rw [← hβ']; ring
      rw [this]
      have h2 : β * (1 + s) = -1 := by
        have h3 : β * (1 + s) * d = (-1) * d := by
          have : β * (1 + s) * d = (β * d) * (1 + s) := by ring
          rw [this, hβ']
          nlinarith
        exact mul_right_cancel₀ hdR.ne' h3
      linear_combination h2
    linear_combination S ^ 2 * key
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := T) (by rw [hTdet]; exact hdet0.ne')
  have m : Measurable T := (LinearMap.continuous_of_finiteDimensional _).measurable
  have c2 : Continuous fun x : W → ℝ => Real.exp (-c * ∑ j, x j ^ 2) := by fun_prop
  have e := integral_map (μ := volume) m.aemeasurable
    (f := fun x : W → ℝ => Real.exp (-c * ∑ j, x j ^ 2)) c2.aestronglyMeasurable
  rw [h, integral_smul_measure, integral_sq, ENNReal.toReal_ofReal (abs_nonneg _), hTdet,
    abs_of_pos (inv_pos.2 hdet0), smul_eq_mul] at e
  simp only [hsq] at e
  rw [← e, hdet, ← hd]
  unfold G0
  rw [← hs, inv_div]
  ring

theorem G0_scale (d : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : G0 d (t * c) = G0 d c * (√t)⁻¹ ^ d := by
  unfold G0
  have : π / (t * c) = π / c * t⁻¹ := by field_simp
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_pow]
  ring

theorem G0_pos (d : ℕ) {c : ℝ} (hc : 0 < c) : 0 < G0 d c := by
  unfold G0
  have h1 : 0 < √(π / c) := Real.sqrt_pos.2 (div_pos Real.pi_pos hc)
  have h2 : 0 < √((d : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  positivity

end gauss

/-! ## Elementary bounds -/

theorem cos_le_gauss {x : ℝ} (hx : |x| ≤ π / 2) : Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  wlog h0 : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rwa [Real.cos_neg, neg_sq] at this
  -- `exp (x²/2) cos x` decreases
  have hx' : x ≤ π / 2 := (le_abs_self x).trans hx
  set f : ℝ → ℝ := fun t => Real.cos t * Real.exp (t ^ 2 / 2) with hf
  have hd : ∀ t, HasDerivAt f (-Real.sin t * Real.exp (t ^ 2 / 2) + Real.cos t * (Real.exp (t ^ 2 / 2) * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      refine this.congr_deriv ?_
      norm_num
    exact (Real.hasDerivAt_cos t).mul h1.exp
  have anti : AntitoneOn f (Set.Ico 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) (by fun_prop)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ico] at ht
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have htan := Real.le_tan ht.1.le ht.2
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
    rw [(hd t).deriv]
    have := mul_le_mul_of_nonneg_right htan (Real.exp_pos (t ^ 2 / 2)).le
    nlinarith
  rcases eq_or_lt_of_le hx' with e | e
  · rw [e, Real.cos_pi_div_two]; positivity
  have := anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0, e⟩ h0
  simp only [hf, Real.cos_zero, one_mul] at this
  norm_num at this
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact this

theorem gauss_le_cos {x : ℝ} (hx : x ^ 2 ≤ 1) : Real.exp (-(x ^ 2 / 2) - x ^ 4) ≤ Real.cos x := by
  refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
  set u := x ^ 2 / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu]; linarith
  have e : -u - x ^ 4 = -(u + 4 * u ^ 2) := by rw [hu]; ring
  rw [e, Real.exp_neg]
  have h1 := Real.add_one_le_exp (u + 4 * u ^ 2)
  rw [inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) hu0, mul_nonneg hu0 (sub_nonneg.2 hu1)]

/-- `det (1 + M) = 1 + tr M + O((d² ε)²)`. -/
theorem det_one_add {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ i j, ‖M i j‖ ≤ ε) (hs : (Fintype.card W : ℝ) ^ 2 * ε ≤ 1) :
    ‖(1 + M).det - 1 - M.trace‖ ≤ ((Fintype.card W : ℝ) ^ 2 * ε) ^ 2 := by
  set d := Fintype.card W with hd
  set P : Finset W → ℂ := fun S => (Matrix.of (S.piecewise (fun i => M i) fun i => (1 : Matrix W W ℂ) i)).det with hP
  have h1 : (1 + M).det = ∑ S : Finset W, P S := by
    rw [add_comm]
    change Matrix.detRowAlternating (M.row + (1 : Matrix W W ℂ).row) = _
    exact MultilinearMap.map_add_univ Matrix.detRowAlternating.toMultilinearMap _ _
  have hbound : ∀ S : Finset W, ‖P S‖ ≤ (d * ε) ^ S.card := by
    intro S
    set N := Matrix.of (S.piecewise (fun i => M i) fun i => (1 : Matrix W W ℂ) i) with hN
    have hrow : ∀ i ∈ S, ∀ j, N i j = M i j := fun i hi j => by
      rw [hN, Matrix.of_apply, piecewise_eq_of_mem _ _ _ hi]
    have hone : ∀ i ∉ S, ∀ j, N i j = (1 : Matrix W W ℂ) i j := fun i hi j => by
      rw [hN, Matrix.of_apply, piecewise_eq_of_notMem _ _ _ hi]
    change ‖N.det‖ ≤ _
    rw [Matrix.det_apply]
    set F := univ.filter fun σ : Perm W => ∀ i ∉ S, σ.symm i = i with hF
    have h2 : ∀ σ : Perm W, ‖Perm.sign σ • ∏ i, N (σ i) i‖ ≤ if σ ∈ F then ε ^ S.card else 0 := by
      intro σ
      have hsm : ‖Perm.sign σ • ∏ i, N (σ i) i‖ = ∏ i, ‖N i (σ.symm i)‖ := by
        have : ‖Perm.sign σ • ∏ i, N (σ i) i‖ = ‖∏ i, N (σ i) i‖ := by
          rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, Units.smul_def]
        rw [this, norm_prod]
        exact Fintype.prod_equiv σ _ _ fun i => by rw [σ.symm_apply_apply]
      rw [hsm]
      split_ifs with hσ
      · have h3 := (mem_filter.1 hσ).2
        rw [← prod_sdiff (subset_univ S)]
        have a : ∏ i ∈ univ \ S, ‖N i (σ.symm i)‖ = 1 := by
          refine prod_eq_one fun i hi => ?_
          have hi' := (mem_sdiff.1 hi).2
          rw [hone i hi', h3 i hi', Matrix.one_apply_eq, norm_one]
        rw [a, one_mul, ← prod_const]
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
        rw [hrow i hi]; exact hM _ _
      · have : ∃ i ∉ S, σ.symm i ≠ i := by
          by_contra hc
          push Not at hc
          exact hσ (mem_filter.2 ⟨mem_univ _, hc⟩)
        obtain ⟨i, hi, hne⟩ := this
        refine le_of_eq (prod_eq_zero (mem_univ i) ?_)
        rw [hone i hi, Matrix.one_apply_ne hne.symm, norm_zero]
    have h4 : F.card ≤ d ^ S.card := by
      have : F.card ≤ (univ : Finset (S → W)).card := by
        refine card_le_card_of_injOn (fun σ i => σ.symm i.1) (fun _ _ => mem_univ _) fun σ hσ τ hτ e => ?_
        have h5 := (mem_filter.1 hσ).2
        have h6 := (mem_filter.1 hτ).2
        refine Equiv.symm_bijective.injective (Equiv.ext fun i => ?_)
        by_cases hi : i ∈ S
        · exact congrFun e ⟨i, hi⟩
        · rw [h5 i hi, h6 i hi]
      rwa [card_univ, Fintype.card_fun, Fintype.card_coe, ← hd] at this
    refine (norm_sum_le _ _).trans ((sum_le_sum fun σ _ => h2 σ).trans ?_)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (pow_nonneg hε _)
  have h0 : P ∅ = 1 := by
    simp only [hP, piecewise_empty]
    exact Matrix.det_one
  have hsing : ∀ i, P {i} = M i i := by
    intro i
    have e : Matrix.of (({i} : Finset W).piecewise (fun i => M i) fun i => (1 : Matrix W W ℂ) i)
        = (1 : Matrix W W ℂ).updateRow i (M i) := by
      rw [piecewise_singleton]; rfl
    rw [hP]
    dsimp only
    rw [e, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  set T := (univ : Finset (Finset W)).filter fun S => 2 ≤ S.card with hT
  have h2 : (1 + M).det - 1 - M.trace = ∑ S ∈ T, P S := by
    have hsplit : (univ : Finset (Finset W)).filter (fun S => ¬2 ≤ S.card)
        = insert ∅ ((univ : Finset W).image fun i => {i}) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
      constructor
      · intro h
        rcases Nat.lt_or_ge S.card 1 with h1 | h1
        · exact Or.inl (card_eq_zero.1 (by omega))
        · obtain ⟨i, hi⟩ := card_eq_one.1 (show S.card = 1 by omega)
          exact Or.inr ⟨i, hi.symm⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    have h3 : ∑ S ∈ (univ : Finset (Finset W)).filter (fun S => ¬2 ≤ S.card), P S = 1 + M.trace := by
      rw [hsplit, sum_insert, h0, sum_image (fun _ _ _ _ e => singleton_injective e)]
      · simp only [hsing]; rfl
      · rw [mem_image]
        rintro ⟨i, _, e⟩
        exact singleton_ne_empty i e
    rw [h1, ← sum_filter_add_sum_filter_not univ (fun S : Finset W => 2 ≤ S.card) P, h3, ← hT]
    ring
  rw [h2]
  -- the sum of the bounds
  set y : ℝ := d * ε with hy
  have hy0 : 0 ≤ y := by positivity
  have hdy : (d : ℝ) * y = (d : ℝ) ^ 2 * ε := by rw [hy]; ring
  have h3 : ∑ S ∈ T, y ^ S.card ≤ (1 + y) ^ d - 1 - d * y := by
    have htot : ∑ S : Finset W, y ^ S.card = (1 + y) ^ d := by
      have := Finset.prod_one_add (s := (univ : Finset W)) (f := fun _ => y)
      rw [prod_const, card_univ, ← hd, powerset_univ] at this
      rw [this]
      exact sum_congr rfl fun S _ => (prod_const y).symm
    have hrest : ∑ S ∈ (univ : Finset (Finset W)).filter (fun S => ¬2 ≤ S.card), y ^ S.card = 1 + d * y := by
      have : (univ : Finset (Finset W)).filter (fun S => ¬2 ≤ S.card)
          = insert ∅ ((univ : Finset W).image fun i => {i}) := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
        constructor
        · intro h
          rcases Nat.lt_or_ge S.card 1 with h1 | h1
          · exact Or.inl (card_eq_zero.1 (by omega))
          · obtain ⟨i, hi⟩ := card_eq_one.1 (show S.card = 1 by omega)
            exact Or.inr ⟨i, hi.symm⟩
        · rintro (rfl | ⟨i, rfl⟩) <;> simp
      rw [this, sum_insert, card_empty, pow_zero, sum_image (fun _ _ _ _ e => singleton_injective e)]
      · simp only [card_singleton, pow_one, sum_const, card_univ, ← hd, nsmul_eq_mul]
      · rw [mem_image]
        rintro ⟨i, _, e⟩
        exact singleton_ne_empty i e
    have := sum_filter_add_sum_filter_not univ (fun S : Finset W => 2 ≤ S.card) (fun S => y ^ S.card)
    rw [htot, hrest, ← hT] at this
    linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum fun S _ => hbound S).trans (h3.trans ?_))
  have h4 : (1 + y) ^ d ≤ Real.exp (d * y) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) _
  have h5 : |(d : ℝ) * y| ≤ 1 := by rw [abs_of_nonneg (by positivity), hdy]; exact hs
  have h6 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h5)).2
  rw [← hdy]
  linarith

/-! ## The counts of the pairs of colours -/

section main

variable {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W] {c : E → Fin 2 → Option W}

/-- The number of vertices of the pair of colours `{a, b}`. -/
def pc (c : E → Fin 2 → Option W) (a b : Option W) : ℕ :=
  (univ.filter fun v => c v 0 = a ∧ c v 1 = b ∨ c v 0 = b ∧ c v 1 = a).card

def Qc (c : E → Fin 2 → Option W) (θ : W → ℝ) : ℝ := ∑ v, (∑ j, qv c v j * θ j) ^ 2

/-- The value of `θ` at a colour, zero at the root. -/
def ext0 (θ : W → ℝ) (a : Option W) : ℝ := a.elim 0 θ

theorem sum_qv (θ : W → ℝ) (v : E) : ∑ j, qv c v j * θ j = ext0 θ (c v 0) - ext0 θ (c v 1) := by
  have h : ∀ a : Option W, ∑ j, ind a j * θ j = ext0 θ a := by
    intro a
    cases a with
    | none => simp [ind, ext0]
    | some x =>
      simp only [ind, Option.some.injEq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      rfl
  unfold qv
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, h]

theorem sum_option_sq (θ : W → ℝ) :
    ∑ a : Option W, ∑ b : Option W, (if a = b then (0 : ℝ) else (ext0 θ a - ext0 θ b) ^ 2) = 2 * Q0 θ := by
  have h : ∀ a b : Option W, (if a = b then (0 : ℝ) else (ext0 θ a - ext0 θ b) ^ 2) = (ext0 θ a - ext0 θ b) ^ 2 := by
    intro a b
    split_ifs with e
    · rw [e]; ring
    · rfl
  simp only [h]
  have e : ∀ a b : Option W, (ext0 θ a - ext0 θ b) ^ 2
      = ext0 θ a ^ 2 + ext0 θ b ^ 2 - 2 * (ext0 θ a * ext0 θ b) := by intro a b; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  have s1 : ∑ a : Option W, ext0 θ a = ∑ j, θ j := by
    rw [Fintype.sum_option]; simp [ext0]
  have s2 : ∑ a : Option W, ext0 θ a ^ 2 = ∑ j, θ j ^ 2 := by
    rw [Fintype.sum_option]; simp [ext0]
  rw [s1, s2, Fintype.card_option]
  unfold Q0; push_cast; ring

theorem two_mul_Qc (hc : ∀ v, c v 0 ≠ c v 1) (θ : W → ℝ) :
    2 * Qc c θ = ∑ a : Option W, ∑ b : Option W,
      (if a = b then (0 : ℝ) else (pc c a b : ℝ) * (ext0 θ a - ext0 θ b) ^ 2) := by
  set f : Option W → Option W → ℝ := fun a b => (ext0 θ a - ext0 θ b) ^ 2 with hf
  have h : ∀ a b, (if a = b then (0 : ℝ) else (pc c a b : ℝ) * f a b)
      = ∑ v, ((if c v 0 = a ∧ c v 1 = b then f a b else 0) + (if c v 0 = b ∧ c v 1 = a then f a b else 0)) := by
    intro a b
    split_ifs with e
    · subst e
      refine (sum_eq_zero fun v _ => ?_).symm
      rw [if_neg (fun h => hc v (h.1.trans h.2.symm)), add_zero]
    unfold pc
    rw [card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : c v 0 = a ∧ c v 1 = b
    · have h2 : ¬(c v 0 = b ∧ c v 1 = a) := fun h2 => e (h1.1.symm.trans h2.1)
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]; simp
    · by_cases h2 : c v 0 = b ∧ c v 1 = a
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; simp
      · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2]; simp
  have key : ∀ v, ∑ a : Option W, ∑ b : Option W,
      ((if c v 0 = a ∧ c v 1 = b then f a b else 0) + (if c v 0 = b ∧ c v 1 = a then f a b else 0))
        = 2 * (∑ j, qv c v j * θ j) ^ 2 := by
    intro v
    simp only [sum_add_distrib, ite_and]
    have e1 : ∑ a : Option W, ∑ b : Option W, (if c v 0 = a then if c v 1 = b then f a b else 0 else 0)
        = f (c v 0) (c v 1) := by
      rw [sum_eq_single (c v 0)]
      · simp
      · intro a _ ha; simp [ha.symm]
      · simp
    have e2 : ∑ a : Option W, ∑ b : Option W, (if c v 0 = b then if c v 1 = a then f a b else 0 else 0)
        = f (c v 1) (c v 0) := by
      rw [sum_comm, sum_eq_single (c v 0)]
      · simp
      · intro a _ ha; simp [ha.symm]
      · simp
    rw [e1, e2, sum_qv]
    simp only [hf]; ring
  change _ = ∑ a : Option W, ∑ b : Option W, (if a = b then (0 : ℝ) else (pc c a b : ℝ) * f a b)
  simp only [h]
  unfold Qc
  rw [mul_sum, sum_congr rfl fun v _ => (key v).symm, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

variable {m δ : ℝ}

theorem Qc_bounds (hc : ∀ v, c v 0 ≠ c v 1) (hpc : ∀ a b, a ≠ b → |(pc c a b : ℝ) - m| ≤ δ * m) (θ : W → ℝ) :
    (1 - δ) * m * Q0 θ ≤ Qc c θ ∧ Qc c θ ≤ (1 + δ) * m * Q0 θ := by
  have h1 := two_mul_Qc hc θ
  have h2 := sum_option_sq θ
  have key : ∀ t : ℝ, t * (2 * Q0 θ)
      = ∑ a : Option W, ∑ b : Option W, (if a = b then (0 : ℝ) else t * (ext0 θ a - ext0 θ b) ^ 2) := by
    intro t
    rw [← h2, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  constructor
  · have : (1 - δ) * m * (2 * Q0 θ) ≤ 2 * Qc c θ := by
      rw [key, h1]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs with e
      · exact le_rfl
      have := (abs_le.1 (hpc a b e)).1
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · have : 2 * Qc c θ ≤ (1 + δ) * m * (2 * Q0 θ) := by
      rw [key, h1]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs with e
      · exact le_rfl
      have := (abs_le.1 (hpc a b e)).2
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith

/-! ## The matrices -/

def Lm (c : E → Fin 2 → Option W) : Matrix W W ℝ := Matrix.of fun j l => ∑ v, qv c v j * qv c v l

def Dm (c : E → Fin 2 → Option W) (θ : W → ℝ) : Matrix W W ℝ :=
  Matrix.of fun j l => ∑ v, Real.tan (phi c v θ) / 2 * tv c v j * qv c v l

def L0 (m : ℝ) : Matrix W W ℝ := Matrix.of fun j l => m * ((if j = l then (Fintype.card W + 1 : ℝ) else 0) - 1)

def Li (m : ℝ) : Matrix W W ℝ :=
  Matrix.of fun j l => (m * (Fintype.card W + 1))⁻¹ * ((if j = l then (1 : ℝ) else 0) + 1)

theorem L0_Li (hm : m ≠ 0) : (L0 m : Matrix W W ℝ) * Li m = 1 := by
  ext j l
  rw [Matrix.mul_apply]
  unfold L0 Li
  simp only [Matrix.of_apply]
  set k : ℝ := Fintype.card W + 1 with hk
  have hk0 : k ≠ 0 := by positivity
  have : ∀ i, m * ((if j = i then k else 0) - 1) * ((m * k)⁻¹ * ((if i = l then (1 : ℝ) else 0) + 1))
      = k⁻¹ * (((if j = i then k else 0) * (if i = l then (1 : ℝ) else 0)) + (if j = i then k else 0)
        - (if i = l then (1 : ℝ) else 0) - 1) := by
    intro i
    rw [mul_inv]
    field_simp
    ring
  rw [sum_congr rfl fun i _ => this i, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib]
  simp only [ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  rw [Matrix.one_apply]
  have : (Fintype.card W : ℝ) = k - 1 := by rw [hk]; ring
  rw [this]
  split_ifs <;> field_simp <;> ring

theorem det_L0 [Nonempty W] (m : ℝ) :
    (L0 m : Matrix W W ℝ).det = m ^ Fintype.card W * (Fintype.card W + 1) ^ Fintype.card W / (Fintype.card W + 1) := by
  set d := Fintype.card W with hd
  set k : ℝ := d + 1 with hk
  have hk0 : k ≠ 0 := by positivity
  have e : (L0 m : Matrix W W ℝ) = (m * k) • ((1 : Matrix W W ℝ) + Matrix.replicateCol Unit (fun _ => -k⁻¹) *
      Matrix.replicateRow Unit fun _ => (1 : ℝ)) := by
    ext i j
    simp only [L0, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique, smul_eq_mul, ← hd, ← hk]
    split_ifs <;> field_simp <;> ring
  rw [e, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, ← hd]
  have : (1 : ℝ) + (fun _ : W => (1 : ℝ)) ⬝ᵥ (fun _ => -k⁻¹) = k⁻¹ := by
    unfold dotProduct
    rw [sum_const, card_univ, ← hd, nsmul_eq_mul, one_mul]
    field_simp
    rw [hk]; ring
  rw [this, mul_pow]
  ring

/-- The row sums of the Laplacian, root excluded. -/
theorem colSum_qv (v : E) (l : W) : (∑ j, qv c v j) * qv c v l = qv c v l * ((∑ j, ind (c v 0) j) - ∑ j, ind (c v 1) j) := by
  unfold qv
  simp only [Pi.sub_apply, sum_sub_distrib]
  ring

theorem sum_ind (a : Option W) : ∑ j, ind a j = if a = none then 0 else 1 := by
  cases a with
  | none => simp [ind]
  | some x => simp [ind]

theorem Lm_diag (hc : ∀ v, c v 0 ≠ c v 1) (j : W) :
    Lm c j j = ∑ b ∈ univ.erase (some j), (pc c (some j) b : ℝ) := by
  unfold Lm pc
  simp only [Matrix.of_apply, card_filter, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have h1 : ∀ b ∈ univ.erase (some j), ((if c v 0 = some j ∧ c v 1 = b ∨ c v 0 = b ∧ c v 1 = some j then 1 else 0 : ℕ) : ℝ)
      = (if c v 1 = b then (if c v 0 = some j then 1 else 0) else 0)
        + (if c v 0 = b then (if c v 1 = some j then 1 else 0) else 0) := by
    intro b hb
    have hb' := (mem_erase.1 hb).1
    by_cases h0 : c v 0 = some j
    · have h2 : c v 0 ≠ b := fun e => hb' (e.symm.trans h0)
      have h3 : c v 1 ≠ some j := fun e => hc v (h0.trans e.symm)
      simp [h0, h2.symm, h3, hb'.symm]
    · by_cases h3 : c v 1 = some j
      · simp [h0, h3, hb'.symm]
      · simp [h0, h3]
  rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  unfold qv ind
  simp only [Pi.sub_apply, mem_erase, mem_univ, and_true]
  by_cases h0 : c v 0 = some j
  · have h3 : c v 1 ≠ some j := fun e => hc v (h0.trans e.symm)
    simp [h0, h3]
  · by_cases h3 : c v 1 = some j
    · simp [h0, h3]
    · simp [h0, h3]

theorem Lm_off (hc : ∀ v, c v 0 ≠ c v 1) {j l : W} (h : j ≠ l) : Lm c j l = -(pc c (some j) (some l) : ℝ) := by
  unfold Lm pc
  simp only [Matrix.of_apply, card_filter, Nat.cast_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold qv ind
  simp only [Pi.sub_apply]
  have h' : (some j : Option W) ≠ some l := fun e => h (Option.some.inj e)
  by_cases a0 : c v 0 = some j
  · by_cases a1 : c v 1 = some l
    · simp [a0, a1, h', h'.symm]
    · have : c v 1 ≠ some j := fun e => hc v (a0.trans e.symm)
      simp [a0, a1, h', this]
  · by_cases a1 : c v 1 = some j
    · have : c v 1 ≠ some l := fun e => h' (a1.symm.trans e)
      by_cases a2 : c v 0 = some l
      · simp [a1, a2, h', h'.symm]
      · simp [a0, a1, a2, this, h']
    · simp [a0, a1]

theorem Lm_colSum (hc : ∀ v, c v 0 ≠ c v 1) (l : W) : ∑ j, Lm c j l = pc c none (some l) := by
  unfold Lm pc
  simp only [Matrix.of_apply, card_filter, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]
  unfold qv
  simp only [Pi.sub_apply, sum_sub_distrib, sum_ind]
  unfold ind
  have h := hc v
  rcases h0 : c v 0 with _ | x <;> rcases h1 : c v 1 with _ | y <;> simp [h0, h1] at h ⊢ <;>
    split_ifs <;> simp

/-! ## The entries of the perturbation -/

def Xm (c : E → Fin 2 → Option W) (m : ℝ) : Matrix W W ℝ := Li m * (Lm c - L0 m)

def Ym (c : E → Fin 2 → Option W) (m : ℝ) (θ : W → ℝ) : Matrix W W ℝ := (2 : ℝ) • (Li m * Dm c θ)

theorem Li_mul (m : ℝ) (A : Matrix W W ℝ) (j l : W) :
    ((Li m : Matrix W W ℝ) * A) j l = (m * (Fintype.card W + 1))⁻¹ * (A j l + ∑ i, A i l) := by
  rw [Matrix.mul_apply]
  unfold Li
  simp only [Matrix.of_apply, mul_assoc, ← mul_sum, add_mul, one_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, if_true]

theorem abs_Xm [Nonempty W] (hc : ∀ v, c v 0 ≠ c v 1) (hm : 0 < m) (hδ : 0 ≤ δ)
    (hpc : ∀ a b, a ≠ b → |(pc c a b : ℝ) - m| ≤ δ * m) (j l : W) : |Xm c m j l| ≤ δ := by
  set d := Fintype.card W with hd
  have hd1 : 1 ≤ d := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  unfold Xm
  rw [Li_mul, ← hd]
  have h1 : |(Lm c - (L0 m : Matrix W W ℝ)) j l| ≤ d * (δ * m) := by
    rw [Matrix.sub_apply]
    unfold L0
    rw [Matrix.of_apply, ← hd]
    by_cases e : j = l
    · subst e
      rw [if_pos rfl, Lm_diag hc]
      have hcard : (univ.erase (some j)).card = d := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, ← hd]; rfl
      have : ∑ b ∈ univ.erase (some j), (pc c (some j) b : ℝ) - m * (d + 1 - 1)
          = ∑ b ∈ univ.erase (some j), ((pc c (some j) b : ℝ) - m) := by
        rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]; ring
      rw [this]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb => hpc _ _ (mem_erase.1 hb).1.symm).trans_eq ?_)
      rw [sum_const, hcard, nsmul_eq_mul]
    · rw [if_neg e, Lm_off hc e]
      have h2 := hpc (some j) (some l) (fun h => e (Option.some.inj h))
      have : -(pc c (some j) (some l) : ℝ) - m * (0 - 1) = -((pc c (some j) (some l) : ℝ) - m) := by ring
      rw [this, abs_neg]
      exact h2.trans (le_mul_of_one_le_left (by positivity) hdR)
  have h2 : |∑ i, (Lm c - (L0 m : Matrix W W ℝ)) i l| ≤ δ * m := by
    have e : ∑ i, (Lm c - (L0 m : Matrix W W ℝ)) i l = (pc c none (some l) : ℝ) - m := by
      simp only [Matrix.sub_apply, sum_sub_distrib]
      rw [Lm_colSum hc]
      congr 1
      unfold L0
      simp only [Matrix.of_apply, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_const,
        card_univ, nsmul_eq_mul, mul_one, ← hd]
      ring
    rw [e]
    exact hpc _ _ (by simp)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m * (d + 1))⁻¹), inv_mul_le_iff₀ (by positivity)]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

theorem abs_qv_le (v : E) (j : W) : |qv c v j| ≤ 1 := by
  unfold qv ind
  rw [Pi.sub_apply]
  split_ifs <;> norm_num

theorem abs_Ym [Nonempty W] (hc : ∀ v, c v 0 ≠ c v 1) (hm : 0 < m) (hδ1 : δ ≤ 1 / 4)
    (hpc : ∀ a b, a ≠ b → |(pc c a b : ℝ) - m| ≤ δ * m) {θ : W → ℝ} {T : ℝ}
    (hT : ∀ v, |Real.tan (phi c v θ)| ≤ T) (j l : W) : |Ym c m θ j l| ≤ 4 * T := by
  set d := Fintype.card W with hd
  have hd1 : 1 ≤ d := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hT0 : 0 ≤ T := by
    by_cases h : IsEmpty E
    · have := hT
      -- no vertex: all the pair counts vanish, which contradicts `m > 0`
      exfalso
      have h0 := hpc none (some (Classical.arbitrary W)) (by simp)
      have : pc c none (some (Classical.arbitrary W)) = 0 := by
        unfold pc
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun v => (h.false v).elim
      rw [this, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hm] at h0
      nlinarith
    · obtain ⟨v⟩ := not_isEmpty_iff.1 h
      exact (abs_nonneg _).trans (hT v)
  -- the number of vertices which touch a colour
  have hdeg : ∀ i : W, ∑ v, |qv c v i| ≤ d * ((1 + δ) * m) := by
    intro i
    have h1 : ∑ v, |qv c v i| ≤ Lm c i i := by
      unfold Lm
      rw [Matrix.of_apply]
      refine sum_le_sum fun v _ => le_of_eq ?_
      unfold qv ind
      rw [Pi.sub_apply]
      split_ifs <;> norm_num
    refine h1.trans ?_
    rw [Lm_diag hc]
    have hcard : (univ.erase (some i)).card = d := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, ← hd]; rfl
    refine (sum_le_sum fun b hb => ?_).trans_eq (by rw [sum_const, hcard, nsmul_eq_mul])
    have := (abs_le.1 (hpc (some i) b (mem_erase.1 hb).1.symm)).2
    linarith
  have htv : ∀ v (i : W), |tv c v i| ≤ 1 := by
    intro v i
    unfold tv ind
    rw [Pi.add_apply]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) (hc v)
    all_goals norm_num
  have htvs : ∀ v, |∑ i, tv c v i| ≤ 2 := by
    intro v
    unfold tv
    simp only [Pi.add_apply, sum_add_distrib, sum_ind]
    split_ifs <;> norm_num
  have h1 : |Dm c θ j l| ≤ T / 2 * (d * ((1 + δ) * m)) := by
    unfold Dm
    rw [Matrix.of_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun v _ => ?_).trans ((mul_sum univ (fun v => |qv c v l|) (T / 2)).symm.le.trans
      (mul_le_mul_of_nonneg_left (hdeg l) (by positivity)))
    rw [abs_mul, abs_mul, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_mul (by linarith [hT v]) (htv v j) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h2 : |∑ i, Dm c θ i l| ≤ T * (d * ((1 + δ) * m)) := by
    have e : ∑ i, Dm c θ i l = ∑ v, Real.tan (phi c v θ) / 2 * (∑ i, tv c v i) * qv c v l := by
      unfold Dm
      simp only [Matrix.of_apply]
      rw [sum_comm]
      exact sum_congr rfl fun v _ => by rw [mul_sum, sum_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun v _ => ?_).trans ((mul_sum univ (fun v => |qv c v l|) T).symm.le.trans
      (mul_le_mul_of_nonneg_left (hdeg l) hT0))
    rw [abs_mul, abs_mul, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_mul (by linarith [hT v] : |Real.tan (phi c v θ)| / 2 ≤ T / 2) (htvs v) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  unfold Ym
  rw [Matrix.smul_apply, smul_eq_mul, Li_mul, ← hd, abs_mul, abs_two, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (m * (d + 1))⁻¹)]
  have h3 : |Dm c θ j l + ∑ i, Dm c θ i l| ≤ 2 * T * (m * (d + 1)) := by
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have : T / 2 * (d * ((1 + δ) * m)) + T * (d * ((1 + δ) * m)) = (T * m) * (3 / 2 * d * (1 + δ)) := by ring
    rw [this]
    have e : 2 * T * (m * (d + 1)) = (T * m) * (2 * (d + 1)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) zero_le_two).trans_eq ?_
  field_simp
  ring

/-! ## The integrand -/

theorem xv_eq (v : E) (θ : W → ℝ) (h : Real.cos (phi c v θ) ≠ 0) (j : W) :
    xv c v θ j = Real.cos (phi c v θ) * ((qv c v j : ℂ) / 2 + I * (Real.tan (phi c v θ) / 2 * tv c v j : ℝ)) := by
  have hs : Real.sin (phi c v θ) = Real.cos (phi c v θ) * Real.tan (phi c v θ) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ h]
  have e1 : exp (phi c v θ * I) = Real.cos (phi c v θ) + Real.sin (phi c v θ) * I := by
    rw [exp_mul_I, ofReal_cos, ofReal_sin]
  have e2 : exp (-(phi c v θ * I)) = Real.cos (phi c v θ) - Real.sin (phi c v θ) * I := by
    rw [show -((phi c v θ : ℂ) * I) = (-(phi c v θ : ℂ)) * I by ring, exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ofReal_cos, ofReal_sin]
    ring
  unfold xv qv tv
  rw [e1, e2, hs, Pi.sub_apply, Pi.add_apply]
  push_cast
  ring

theorem Gf_central (θ : W → ℝ) (h : ∀ v, Real.cos (phi c v θ) ≠ 0) :
    Gf c θ = (∏ v, (Real.cos (phi c v θ) : ℂ)) *
      (Matrix.of fun j l => (Lm c j l : ℂ) / 2 + I * (Dm c θ j l : ℂ)).det := by
  set p : E → W → ℂ := fun v j => xv c v θ j / Real.cos (phi c v θ) with hp
  have hM : (Matrix.of fun j l => (Lm c j l : ℂ) / 2 + I * (Dm c θ j l : ℂ))
      = Matrix.of fun j l => ∑ v, p v j * (qv c v l : ℂ) := by
    ext j l
    simp only [Matrix.of_apply, Lm, Dm, ofReal_sum, ofReal_mul, sum_div, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have h' : (Real.cos (phi c v θ) : ℂ) ≠ 0 := by exact_mod_cast h v
    simp only [hp]
    rw [xv_eq v θ (h v), mul_div_cancel_left₀ _ h']
    push_cast; ring
  rw [hM, det_sum_rankOne_inj p fun v l => (qv c v l : ℂ), mul_sum]
  unfold Gf
  refine sum_congr rfl fun f hf => ?_
  have hinj : Function.Injective f := (mem_filter.1 hf).2
  rw [det_cast]
  have h1 : (∏ v, (Real.cos (phi c v θ) : ℂ)) * ∏ j, p (f j) j
      = (∏ j, xv c (f j) θ j) * ∏ v ∈ univ \ univ.image f, (Real.cos (phi c v θ) : ℂ) := by
    rw [← prod_sdiff (subset_univ (univ.image f)), prod_image fun a _ b _ e => hinj e, mul_assoc,
      ← prod_mul_distrib, mul_comm]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have h' : (Real.cos (phi c (f j) θ) : ℂ) ≠ 0 := by exact_mod_cast h (f j)
    simp only [hp]
    rw [mul_div_cancel₀ _ h']
  rw [← mul_assoc, h1]
  ring

theorem norm_xv_le (hc : ∀ v, c v 0 ≠ c v 1) (v : E) (θ : W → ℝ) (j : W) : ‖xv c v θ j‖ ≤ 1 := by
  have h1 : ∀ a : Option W, ‖(ind a j : ℂ)‖ ≤ 1 := by
    intro a
    unfold ind; split_ifs <;> simp
  unfold xv
  rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, mul_one, mul_one]
  linarith [h1 (c v 0), h1 (c v 1)]

/-- Outside the central box. -/
theorem Gf_tail (hc : ∀ v, c v 0 ≠ c v 1) (hpc : ∀ a b, a ≠ b → |(pc c a b : ℝ) - m| ≤ δ * m)
    (θ : W → ℝ) (hθ : θ ∈ box W π) :
    ‖Gf c θ‖ ≤ ((Fintype.card E : ℝ) * Fintype.card W) ^ Fintype.card W *
      Real.exp (-(((1 - δ) * m - Fintype.card W) / 8 * ∑ j, θ j ^ 2)) := by
  set d := Fintype.card W with hd
  have hθ' : ∀ j, |θ j| ≤ π := fun j => abs_le.2 (hθ j (Set.mem_univ j))
  -- the edges to the root
  set R : W → Finset E := fun j => univ.filter fun v =>
    c v 0 = none ∧ c v 1 = some j ∨ c v 0 = some j ∧ c v 1 = none with hR
  have hRcard : ∀ j, (1 - δ) * m ≤ (R j).card := by
    intro j
    have h := (abs_le.1 (hpc none (some j) (by simp))).1
    have e : (R j).card = pc c none (some j) := rfl
    rw [e]; linarith
  have hRdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j) := by
    intro i j hij
    rw [disjoint_left]
    intro v hi hj
    have a := (mem_filter.1 hi).2
    have b := (mem_filter.1 hj).2
    rcases a with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases b with ⟨b0, b1⟩ | ⟨b0, b1⟩
    · exact hij (Option.some.inj (a1.symm.trans b1))
    · exact Option.some_ne_none _ (b0.symm.trans a0)
    · exact Option.some_ne_none _ (a0.symm.trans b0)
    · exact hij (Option.some.inj (a0.symm.trans b0))
  have hcos : ∀ j, ∀ v ∈ R j, |Real.cos (phi c v θ)| ≤ Real.exp (-(θ j ^ 2 / 8)) := by
    intro j v hv
    have hphi : phi c v θ = θ j / 2 ∨ phi c v θ = -(θ j / 2) := by
      unfold phi
      rw [sum_qv]
      rcases (mem_filter.1 hv).2 with ⟨a0, a1⟩ | ⟨a0, a1⟩
      · right; rw [a0, a1]; simp only [ext0, Option.elim]; ring
      · left; rw [a0, a1]; simp only [ext0, Option.elim]; ring
    have h2 : |θ j / 2| ≤ π / 2 := by
      rw [abs_div, abs_two]; linarith [hθ' j]
    have h0 : 0 ≤ Real.cos (θ j / 2) := by
      have := abs_le.1 h2
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [this.1], this.2⟩
    have h3 : Real.cos (phi c v θ) = Real.cos (θ j / 2) := by
      rcases hphi with e | e <;> rw [e]
      rw [Real.cos_neg]
    rw [h3, abs_of_nonneg h0]
    refine (cos_le_gauss h2).trans_eq ?_
    congr 1; ring
  have hterm : ∀ f ∈ (injs : Finset (W → E)),
      ‖((Qf c f).det : ℂ) * (∏ j, xv c (f j) θ j) * ∏ v ∈ univ \ univ.image f, (Real.cos (phi c v θ) : ℂ)‖
        ≤ (d.factorial : ℝ) * Real.exp (-(((1 - δ) * m - d) / 8 * ∑ j, θ j ^ 2)) := by
    intro f hf
    rw [norm_mul, norm_mul]
    have h1 : ‖((Qf c f).det : ℂ)‖ ≤ d.factorial := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h := Matrix.det_le (A := Qf c f) (abv := AbsoluteValue.abs) (x := 1) fun i j => abs_qv_le _ _
      rw [one_pow, nsmul_eq_mul, mul_one, ← hd] at h
      exact h
    have h2 : ‖∏ j, xv c (f j) θ j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_xv_le hc _ _ _
    have h3 : ‖∏ v ∈ univ \ univ.image f, (Real.cos (phi c v θ) : ℂ)‖
        ≤ Real.exp (-(((1 - δ) * m - d) / 8 * ∑ j, θ j ^ 2)) := by
      rw [norm_prod]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      set U := univ \ univ.image f with hU
      have hsub : (univ.biUnion fun j => R j \ univ.image f) ⊆ U := by
        intro v hv
        obtain ⟨j, _, hv⟩ := mem_biUnion.1 hv
        exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hv).2⟩
      have h4 : ∏ v ∈ U, |Real.cos (phi c v θ)|
          ≤ ∏ v ∈ univ.biUnion fun j => R j \ univ.image f, |Real.cos (phi c v θ)| := by
        rw [← prod_sdiff hsub]
        refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) ?_
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => Real.abs_cos_le_one _
      refine h4.trans ?_
      rw [prod_biUnion fun i _ j _ hij => (hRdisj i j hij).mono sdiff_subset sdiff_subset]
      have h5 : ∀ j, ∏ v ∈ R j \ univ.image f, |Real.cos (phi c v θ)|
          ≤ Real.exp (-(((1 - δ) * m - d) / 8 * θ j ^ 2)) := by
        intro j
        refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v hv => hcos j v (mem_sdiff.1 hv).1).trans ?_
        rw [prod_const, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have h6 : (R j).card ≤ (R j \ univ.image f).card + d := by
          have := le_card_sdiff (univ.image f) (R j)
          have h7 : (univ.image f).card ≤ d := card_image_le.trans_eq (by rw [card_univ, ← hd])
          omega
        have h8 : (1 - δ) * m - d ≤ (R j \ univ.image f).card := by
          have : ((R j).card : ℝ) ≤ (R j \ univ.image f).card + d := by exact_mod_cast h6
          linarith [hRcard j]
        have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ θ j ^ 2 / 8)
        linarith
      refine (prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _) fun j _ => h5 j).trans_eq ?_
      rw [← Real.exp_sum, mul_sum, sum_neg_distrib]
    refine (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)) h3 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_one]
  unfold Gf
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 : (injs : Finset (W → E)).card ≤ Fintype.card E ^ d := by
    refine (card_le_univ _).trans_eq ?_
    rw [Fintype.card_fun, ← hd]
  have h2 : (injs : Finset (W → E)).card * d.factorial ≤ (Fintype.card E * d) ^ d := by
    rw [mul_pow]
    exact Nat.mul_le_mul h1 (Nat.factorial_le_pow d)
  exact_mod_cast h2

end main

end

end HamiltonDecompositions.Row
