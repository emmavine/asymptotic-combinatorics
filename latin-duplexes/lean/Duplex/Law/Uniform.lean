module

public import Duplex.Law.Values

@[expose] public section

/-!
# The phases at a stationary point are close to a word everywhere

The phases of a stationary point are written as a phase `Θ`, with small lifts `y` on the cells of positive weight, plus real numbers `ξ`
which are small in square mean. The equation of the stationary point shows that the numbers `ξ` and the deviations of the amplitudes are
small at every letter.
-/

namespace Duplex.Law
open Finset Function ProperPlex Duplex.Dense Duplex.Transfer Duplex.Selection Duplex.Points
open scoped ComplexConjugate

noncomputable section

variable {n m : ℕ} {L : Square n} {T : Finset (Cell n)} {q : Cell n → ℝ}

/-- The decomposition of a phase `θ` of the letters. -/
structure Split (L : Square n) (T : Finset (Cell n)) (m : ℕ) (q : Cell n → ℝ) (θ Θ : Phase n) (y : Cell n → ℝ) (ξ : Letter n → ℝ)
    (κ₁ κ₂ : ℝ) : Prop where
  split : ∀ v, cap L T v ≠ 0 → θ v = Θ v + (ξ v : UnitAddCircle)
  lift : ∀ e, q e ≠ 0 → (y e : UnitAddCircle) = cellSum (latin L) Θ e
  small : ∀ e, q e ≠ 0 → |y e| ≤ κ₁
  half : ∀ v, |ξ v| ≤ 1 / 2
  mean : ∑ v with cap L T v ≠ 0, ξ v ^ 2 ≤ κ₂ * m

namespace Lettering

variable (ℓ : Lettering L T m) {hm : 0 < m} {g J lam : ℝ} {u : Vect m} {Θ : Phase n} {y : Cell n → ℝ} {ξ : Letter n → ℝ} {κ₁ κ₂ ε : ℝ}

/-- The phases of a stationary point, at the letters. -/
abbrev phases (hm : 0 < m) (u : Vect m) : Phase n := ℓ.phaseOf hm (spin u)

theorem value_eq (hm : 0 < m) (hs : Stationary (ℓ.law q).weight u lam) (i : Fin 3) (a : Fin m) :
    u i a = wave (ℓ.phases hm u (i, ℓ.letter i a)) * ‖u i a‖ := by
  rw [ℓ.wave_phaseOf hm (φ := spin u) fun _ _ => Words.norm_phase _]
  have h := ℓ.stationary_copy hm hs (ℓ.letter_rep hm i a)
  rw [spin, h, Words.phase_mul]

/-- The remaining factor of a value, of phase `ξ`. -/
def part (ξ : Letter n → ℝ) (u : Vect m) (i : Fin 3) (a : Fin m) : ℂ := wave (ξ (i, ℓ.letter i a) : UnitAddCircle) * ‖u i a‖

theorem value_split (hs : Stationary (ℓ.law q).weight u lam) (S : Split L T m q (ℓ.phases hm u) Θ y ξ κ₁ κ₂) (i : Fin 3) (a : Fin m) :
    u i a = wave (Θ (i, ℓ.letter i a)) * ℓ.part ξ u i a := by
  rw [part, ← mul_assoc, ← wave_add, ← S.split _ (ℓ.cap_ne i a)]
  exact ℓ.value_eq hm hs i a

theorem part_sub_one (h : ∀ v, |ξ v| ≤ 1 / 2) (i : Fin 3) (a : Fin m) :
    ‖ℓ.part ξ u i a - 1‖ ^ 2 ≤ 2 * (‖u i a‖ - 1) ^ 2 + 128 * ξ (i, ℓ.letter i a) ^ 2 := by
  have h1 : ℓ.part ξ u i a - 1 = wave (ξ (i, ℓ.letter i a) : UnitAddCircle) * ((‖u i a‖ - 1 : ℝ) : ℂ) +
      (wave (ξ (i, ℓ.letter i a) : UnitAddCircle) - 1) := by
    rw [part]
    push_cast
    ring
  have h2 := norm_add_le (wave (ξ (i, ℓ.letter i a) : UnitAddCircle) * ((‖u i a‖ - 1 : ℝ) : ℂ)) (wave (ξ (i, ℓ.letter i a) : UnitAddCircle) - 1)
  rw [← h1, norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := wave_near (ξ (i, ℓ.letter i a) : UnitAddCircle)
  rw [norm_coe_eq (h _)] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (h2.trans (add_le_add_right h3 _)) 2
  rw [← sq_abs (‖u i a‖ - 1), ← sq_abs (ξ _)]
  nlinarith [sq_nonneg (|‖u i a‖ - 1| - 8 * |ξ (i, ℓ.letter i a)|)]

theorem sum_xi_le (S : Split L T m q (ℓ.phases hm u) Θ y ξ κ₁ κ₂) (i : Fin 3) : ∑ a, ξ (i, ℓ.letter i a) ^ 2 ≤ 2 * (κ₂ * m) := by
  rw [ℓ.sum_copies i fun b => ξ (i, b) ^ 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left S.mean (by norm_num))
  rw [mul_sum, sum_filter]
  calc _ ≤ ∑ b : Fin n, if cap L T (i, b) ≠ 0 then 2 * ξ (i, b) ^ 2 else 0 := sum_le_sum fun b _ => by
        split_ifs with h
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast cap_le (i, b)
        · rw [not_not.mp h, zero_smul]
    _ ≤ ∑ j, ∑ b : Fin n, if cap L T (j, b) ≠ 0 then 2 * ξ (j, b) ^ 2 else 0 :=
        single_le_sum (f := fun j => ∑ b : Fin n, if cap L T (j, b) ≠ 0 then 2 * ξ (j, b) ^ 2 else 0)
          (fun j _ => sum_nonneg fun b _ => by split_ifs <;> positivity) (mem_univ i)
    _ = _ := by rw [Fintype.sum_prod_type]

section
variable (hR : Regular g J (ℓ.law q).weight) (hg : 0 < g) (hg1 : g ≤ 1) (hJ : 1 ≤ J) (hs : Stationary (ℓ.law q).weight u lam)
  (hu : High g (ℓ.law q).weight u lam) (S : Split L T m q (ℓ.phases hm u) Θ y ξ κ₁ κ₂)
include hR hg hg1 hJ hs hu S

theorem part_mean (i : Fin 3) : (∑ a, ‖ℓ.part ξ u i a - 1‖ ^ 2) / m ≤ 16 / g * (1 - lam) + 256 * κ₂ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := sum_le_sum fun a (_ : a ∈ univ) => ℓ.part_sub_one (u := u) S.half i a
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h2 := ℓ.sum_xi_le S i
  have h3 := (amplitude_error hm hu.unit i).trans (mul_le_mul_of_nonneg_left (hu.deficit_le hm hR hg hg1) (by norm_num))
  rw [div_le_iff₀ hm'] at h3 ⊢
  have h4 : (16 / g * (1 - lam) + 256 * κ₂) * m = 2 * (2 * (4 / g * (1 - lam)) * m) + 128 * (2 * (κ₂ * m)) := by ring
  rw [h4]
  linarith

/-- The conditional square mean. -/
theorem part_cond (hε : J * (16 / g * (1 - lam) + 256 * κ₂) ≤ ε ^ 2) {i j : Fin 3} (hij : i ≠ j) (a : Fin m) :
    m * ∑ e : Triple m with e i = a, (ℓ.law q).weight e * ‖ℓ.part ξ u j (e j) - 1‖ ^ 2 ≤ ε ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [sum_fixed hm _ i j a fun b => ‖ℓ.part ξ u j b - 1‖ ^ 2]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ℓ.part_mean hR hg hg1 hJ hs hu S j) (by linarith)).trans hε)
  rw [← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hR.bounded i j hij a b) (sq_nonneg _)) hm'.le

/-- **The uniform estimate.** -/
theorem uniform (hε : J * (16 / g * (1 - lam) + 256 * κ₂) ≤ ε ^ 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ₁) (i : Fin 3) (a : Fin m) :
    ‖(lam : ℂ) * ‖u i a‖ * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) - 1‖ ≤ 8 * κ₁ + 3 * ε := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set μ := (ℓ.law q).weight with hμ
  let W (e : Triple m) : ℂ := ∏ t, wave (Θ (t, ℓ.letter t (e t)))
  have n : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 := by decide
  let B (e : Triple m) : ℂ := W e * (ℓ.part ξ u (i + 1) (e (i + 1)) * ℓ.part ξ u (i + 2) (e (i + 2)))
  have h1 : (lam : ℂ) * ‖u i a‖ * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) = m * ∑ e : Triple m with e i = a, (μ e : ℂ) * B e := by
    have h2 := congrArg (fun z => z * wave (Θ (i, ℓ.letter i a))) (hs.2.2 i a)
    have h3 : (lam : ℂ) * conj (u i a) * wave (Θ (i, ℓ.letter i a)) = lam * ‖u i a‖ * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) := by
      have h4 : conj (wave (Θ (i, ℓ.letter i a))) * wave (Θ (i, ℓ.letter i a)) = 1 := by
        rw [Complex.conj_mul', wave_norm]
        simp
      rw [ℓ.value_split hs S i a]
      have h5 : ‖wave (Θ (i, ℓ.letter i a)) * ℓ.part ξ u i a‖ = ‖u i a‖ := by rw [← ℓ.value_split hs S i a]
      rw [h5, map_mul, part, map_mul, Complex.conj_ofReal, wave_neg]
      linear_combination (lam * conj (wave (ξ (i, ℓ.letter i a) : UnitAddCircle)) * ‖u i a‖ : ℂ) * h4
    rw [← h3]
    refine h2.symm.trans ?_
    change (m : ℂ) * _ * _ = _
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr (by congr!) fun e he => ?_
    have he' : e i = a := (mem_filter.mp he).2
    rw [Gains.prod_others i fun j => u j (e j)]
    simp only [B, W]
    rw [← mul_prod_erase _ _ (mem_univ i), Gains.prod_others i fun t => wave (Θ (t, ℓ.letter t (e t))), he']
    rw [ℓ.value_split hs S (i + 1), ℓ.value_split hs S (i + 2)]
    ring
  have h2 : m * ∑ e : Triple m with e i = a, μ e = 1 := sum_fixed_one hm hR i a
  have h3 : ∀ e : Triple m, μ e * ‖B e - 1‖ ≤ μ e * (8 * κ₁ + ε) +
      (1 / (2 * ε) + 1 / 2) * (μ e * ‖ℓ.part ξ u (i + 1) (e (i + 1)) - 1‖ ^ 2 + μ e * ‖ℓ.part ξ u (i + 2) (e (i + 2)) - 1‖ ^ 2) := fun e => by
    by_cases h0 : μ e = 0
    · simp [h0]
    obtain ⟨c, hc, hqc⟩ := ℓ.exists_cell h0
    have hW : W e = wave (y c : UnitAddCircle) := by
      rw [S.lift c hqc, wave_cell, hc]
      rfl
    have hW1 : ‖W e - 1‖ ≤ 8 * κ₁ := by
      rw [hW]
      exact (wave_near _).trans (mul_le_mul_of_nonneg_left ((norm_coe_le _).trans (S.small c hqc)) (by norm_num))
    have hW2 : ‖W e‖ = 1 := by rw [hW, wave_norm]
    set b := ℓ.part ξ u (i + 1) (e (i + 1))
    set b' := ℓ.part ξ u (i + 2) (e (i + 2))
    have h4 : B e - 1 = (W e - 1) + W e * ((b - 1) + (b' - 1) + (b - 1) * (b' - 1)) := by
      simp only [B]
      ring
    have h5 : ‖B e - 1‖ ≤ 8 * κ₁ + (‖b - 1‖ + ‖b' - 1‖ + ‖b - 1‖ * ‖b' - 1‖) := by
      rw [h4]
      refine (norm_add_le _ _).trans (add_le_add hW1 ?_)
      rw [norm_mul, hW2, one_mul]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))
    have h6 (x : ℝ) : x ≤ ε / 2 + 1 / (2 * ε) * x ^ 2 := by
      have h7 : ε / 2 + 1 / (2 * ε) * x ^ 2 - x = (x - ε) ^ 2 / (2 * ε) := by
        field_simp
        ring
      have h8 : 0 ≤ (x - ε) ^ 2 / (2 * ε) := by positivity
      linarith
    have h7 := h6 ‖b - 1‖
    have h8 := h6 ‖b' - 1‖
    have h9 : ‖b - 1‖ * ‖b' - 1‖ ≤ 1 / 2 * ‖b - 1‖ ^ 2 + 1 / 2 * ‖b' - 1‖ ^ 2 := by nlinarith [sq_nonneg (‖b - 1‖ - ‖b' - 1‖)]
    have h10 : ‖B e - 1‖ ≤ (8 * κ₁ + ε) + (1 / (2 * ε) + 1 / 2) * (‖b - 1‖ ^ 2 + ‖b' - 1‖ ^ 2) := by
      have : (1 / (2 * ε) + 1 / 2) * (‖b - 1‖ ^ 2 + ‖b' - 1‖ ^ 2) = 1 / (2 * ε) * ‖b - 1‖ ^ 2 + 1 / (2 * ε) * ‖b' - 1‖ ^ 2 +
        (1 / 2 * ‖b - 1‖ ^ 2 + 1 / 2 * ‖b' - 1‖ ^ 2) := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left h10 (hR.nonneg e)).trans_eq ?_
    ring
  have h4 : (lam : ℂ) * ‖u i a‖ * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) - 1 = m * ∑ e : Triple m with e i = a, (μ e : ℂ) * (B e - 1) := by
    have h5 : ((m * ∑ e : Triple m with e i = a, μ e : ℝ) : ℂ) = 1 := by rw [h2]; simp
    push_cast at h5
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [h5, h1]
  have h5 := ℓ.part_cond hR hg hg1 hJ hs hu S hε (n i).1 a
  have h6 := ℓ.part_cond hR hg hg1 hJ hs hu S hε (n i).2 a
  rw [h4, norm_mul, Complex.norm_natCast]
  calc _ ≤ m * ∑ e : Triple m with e i = a, μ e * ‖B e - 1‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (sum_congr rfl fun e _ => ?_)) hm'.le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hR.nonneg e)]
    _ ≤ m * ∑ e : Triple m with e i = a, (μ e * (8 * κ₁ + ε) + (1 / (2 * ε) + 1 / 2) *
          (μ e * ‖ℓ.part ξ u (i + 1) (e (i + 1)) - 1‖ ^ 2 + μ e * ‖ℓ.part ξ u (i + 2) (e (i + 2)) - 1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h3 e) hm'.le
    _ = (m * ∑ e : Triple m with e i = a, μ e) * (8 * κ₁ + ε) + (1 / (2 * ε) + 1 / 2) *
          (m * ∑ e : Triple m with e i = a, μ e * ‖ℓ.part ξ u (i + 1) (e (i + 1)) - 1‖ ^ 2 +
            m * ∑ e : Triple m with e i = a, μ e * ‖ℓ.part ξ u (i + 2) (e (i + 2)) - 1‖ ^ 2) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib]
        ring
    _ ≤ 1 * (8 * κ₁ + ε) + (1 / (2 * ε) + 1 / 2) * (ε ^ 2 + ε ^ 2) := by
        rw [h2]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h5 h6) (by positivity))
    _ = 8 * κ₁ + 2 * ε + ε ^ 2 := by
        field_simp
        ring
    _ ≤ _ := by nlinarith

/-- **The phases and the amplitudes at every letter.** -/
theorem uniform_split (ht : Tight g J lam) (hε : J * (16 / g * (1 - lam) + 256 * κ₂) ≤ ε ^ 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ₁)
    (i : Fin 3) (a : Fin m) : |‖u i a‖ - 1| ≤ 8 * κ₁ + 3 * ε + 2 * (1 - lam) ∧ |ξ (i, ℓ.letter i a)| ≤ 8 * κ₁ + 3 * ε + 2 * (1 - lam) := by
  set κ := 8 * κ₁ + 3 * ε with hκd
  have h1 := ℓ.uniform hR hg hg1 hJ hs hu S hε hε0 hε1 hκ i a
  rw [← hκd] at h1
  have h2 : ‖u i a‖ ≤ 2 := amplitude_le hm hR hg hg1 hJ hs hu ht i a
  have h3 := hu.tau_nonneg hm hR hg hg1
  have h0 := hs.2.1
  have h4 : |lam * ‖u i a‖ - 1| ≤ κ := by
    have h5 := abs_norm_sub_norm_le ((lam : ℂ) * ‖u i a‖ * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle))) 1
    rw [norm_mul, norm_mul, wave_norm, norm_one, mul_one, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs, abs_of_pos h0] at h5
    exact h5.trans h1
  have h5 : |‖u i a‖ - 1| ≤ κ + 2 * (1 - lam) := by
    have h6 := abs_le.mp h4
    have h7 : 0 ≤ (1 - lam) * (2 - ‖u i a‖) := mul_nonneg h3 (by linarith)
    have h8 : 0 ≤ (1 - lam) * ‖u i a‖ := mul_nonneg h3 (norm_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨h5, ?_⟩
  have h6 : ‖wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) - 1‖ ≤ 2 * κ := by
    have h7 : wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) - 1 = ((lam : ℂ) * ‖u i a‖ * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) - 1) -
        ((lam * ‖u i a‖ - 1 : ℝ) : ℂ) * wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle)) := by
      push_cast
      ring
    rw [h7]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have h7 := near_wave (-(ξ (i, ℓ.letter i a) : UnitAddCircle))
  rw [norm_neg, norm_coe_eq (S.half _)] at h7
  have h8 := (norm_nonneg _).trans h1
  linarith

end

end Lettering

end

end Duplex.Law
