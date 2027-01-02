module

public import Duplex.Localize.Cap
public import SteinerMatchings.Localization.Data

@[expose] public section

/-!
# The sizes for the localization

The threshold of the values is `m ^ (-1 / 400)` and the cut is its square root times `m`. The radii of the contour are powers of the
threshold: the condition is `289 / 400 < 1`.
-/

namespace Duplex.Localize
open Finset Duplex.Scales Duplex.Words
open NearTransversals.Prox (Gaps envelope)
open scoped BigOperators Classical

noncomputable section

/-- The radii of the contour. -/
theorem exists_scale : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ K : ℝ, 1 ≤ K → K ≤ 6 * m ^ᵣ (1 / 10 ^ 7) →
    ∃ ρ η α a, SteinerMatchings.Localization.Scale (m ^ᵣ (-(1 / 400)) / 3) ρ η α a K 3 (3 * m) := by
  obtain ⟨m₀, hm⟩ := exists_large (η := 1 / 10 ^ 5) (by norm_num) (2 * 10 ^ 12)
  refine ⟨m₀, fun m hm₀ K hK1 hK => ?_⟩
  have h := hm m hm₀
  set δ := m ^ᵣ (-(1 / 400)) / 3 with hδ
  set η := δ ^ 4 / (2 * 10 ^ 12) with hη
  set α := η ^ 3 / (2 * K) with hα
  have z0 := h.pos (-(1 / 400))
  have z1 : m ^ᵣ (-(1 / 400)) ≤ 1 := h.pow_le_one (by norm_num)
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := by rw [hδ]; linarith
  have K0 : 0 < K := by linarith
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1 := by
    rw [hη, div_le_one (by norm_num)]
    exact (pow_le_one₀ δ0.le δ1).trans (by norm_num)
  have α0 : 0 < α := by positivity
  have c : 2 * K * α = η ^ 3 := by rw [hα]; field_simp
  have αη : α ≤ η := by
    have : η ^ 3 ≤ η := pow_le_of_le_one η0.le η1 (by norm_num)
    nlinarith
  -- lower bounds by powers
  have l1 : m ^ᵣ (-0.00251) ≤ δ := by
    rw [hδ, div_eq_inv_mul]
    exact h.ge_const_mul (by norm_num) (by norm_num) le_rfl (by norm_num)
  have l2 : m ^ᵣ (-0.01005) ≤ η := by
    rw [hη, div_eq_inv_mul]
    exact h.ge_const_mul (by norm_num) (by norm_num) (h.ge_pow (c := -0.01004) 4 l1 (by norm_num)) (by norm_num)
  have l3 : m ^ᵣ (-0.0302) ≤ α := by
    have k : 2 * K ≤ m ^ᵣ 0.00002 := by
      calc 2 * K ≤ 12 * m ^ᵣ (1 / 10 ^ 7) := by linarith
        _ ≤ _ := h.absorb (by norm_num) (by norm_num)
    exact h.ge_div (h.ge_pow (c := -0.03015) 3 l2 (by norm_num)) k (by positivity) (by norm_num)
  have l4 : m ^ᵣ (-0.73) ≤ δ / 200 * α ^ 24 := by
    have a1 : m ^ᵣ (-0.00253) ≤ δ / 200 := by
      rw [div_eq_inv_mul]; exact h.ge_const_mul (by norm_num) (by norm_num) l1 (by norm_num)
    exact h.ge_mul a1 (h.ge_pow (c := -0.7248) 24 l3 (by norm_num)) (by norm_num)
  have l5 : 1 ≤ δ / 200 * α ^ 24 * m := by
    have := h.ge_mul (c := 0) l4 h.self.ge (by norm_num)
    rwa [Real.rpow_zero] at this
  have ex : Real.exp 3 ≤ 21 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc _ ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      _ ≤ 21 := by norm_num
  have m1 := h.one
  refine ⟨δ / 100, η, α, δ / 100 * α ^ 6 / 6, ⟨⟨δ0, δ1, rfl, η0, η1, ?_⟩, by omega, hK1, α0, αη, c.le, by positivity, by ring, ?_⟩⟩
  · rw [envelope]
    have e : 42 * η * (Real.exp 3 * (9 / (δ / 100)) ^ 3) = δ * (Real.exp 3 * (42 * 900 ^ 3 / (2 * 10 ^ 12))) := by
      rw [hη]; field_simp; norm_num
    rw [e]
    have : Real.exp 3 * (42 * 900 ^ 3 / (2 * 10 ^ 12)) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_right ex (by norm_num)).trans (by norm_num)
    calc _ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left this δ0.le
      _ = _ := by ring
  · refine l5.trans_eq ?_
    push_cast; ring

/-- The conditions of the cap, from one small number `x` with threshold `x ^ 2`. -/
theorem fit_of_small {g c : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c) : ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (m K : ℕ) (x : ℝ), 0 < x → x ≤ x₀ →
    (K : ℝ) ≤ m * x → m * x / 2 ≤ K → Fit g c (x ^ 2) (g ^ 2 / 10 ^ 8) m K := by
  set r := g ^ 2 / 10 ^ 8 with hr
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := by rw [hr, div_lt_one (by norm_num)]; nlinarith
  have L0 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have L1 : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ r0).mpr r1)
  have L2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have bounds : ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 / 2 ∧ x₀ ≤ r ∧ x₀ ≤ g * r ^ 2 / 8 ∧ x₀ ≤ g * c / 128 ∧ x₀ ≤ Real.log (1 + r) / Real.log r⁻¹ ∧
      x₀ ≤ Real.log 2 / (2 * (12 / g + 2)) ∧ x₀ ≤ c / 64 := by
    refine ⟨min (1 / 2) (min r (min (g * r ^ 2 / 8) (min (g * c / 128) (min (Real.log (1 + r) / Real.log r⁻¹)
      (min (Real.log 2 / (2 * (12 / g + 2))) (c / 64)))))), ?_, ?_⟩
    · simp only [lt_min_iff]
      refine ⟨by norm_num, r0, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  obtain ⟨x₀, h0, b1, b2, b3, b4, b5, b6, b7⟩ := bounds
  refine ⟨x₀, h0, fun m K x hx hxx hK hK' => ?_⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have x1 : x ≤ 1 / 2 := hxx.trans b1
  have sq : x ^ 2 ≤ x := by nlinarith
  have sq2 : x ^ 2 ≤ 1 / 2 := sq.trans x1
  have gi : 0 < 8 / g := by positivity
  have low : Real.exp (m * (-(2 * x ^ 2))) ≤ (1 - x ^ 2) ^ m := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
    have h1 : 0 < 1 - x ^ 2 := by linarith
    have h2 := Real.add_one_le_exp (2 * x ^ 2)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
    refine le_trans ?_ h2
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith [sq_nonneg x]
  have pw (y : ℝ) (hy : 0 < y) : y ^ K = Real.exp (K * Real.log y) := by rw [Real.exp_nat_mul, Real.exp_log hy]
  refine ⟨?_, r0, le_rfl, by positivity, sq.trans (hxx.trans b2), ?_, ?_, ?_, ?_, ?_⟩
  · have : (K : ℝ) ≤ m := hK.trans (mul_le_of_le_one_right m0 (by linarith))
    exact_mod_cast this
  · calc 8 / g * x ^ 2 ≤ 8 / g * (g * r ^ 2 / 8) := by gcongr; exact sq.trans (hxx.trans b3)
      _ = _ := by field_simp
  · calc 8 / g * x ^ 2 ≤ 8 / g * (g * c / 128) := by gcongr; exact sq.trans (hxx.trans b4)
      _ = _ := by field_simp; norm_num
  · rw [← inv_pow, pw _ (inv_pos.mpr r0), show (1 + r) ^ m = Real.exp (m * Real.log (1 + r)) by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]]
    refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hK L1.le).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ m0
    have := hxx.trans b5
    rwa [le_div_iff₀ L1] at this
  · refine le_trans ?_ low
    rw [← inv_pow, pw _ (by norm_num), Real.log_inv, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hxx.trans b6
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_right hK' L2.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hx.le) m0
    have e : (m : ℝ) * (3 * (8 / g * x ^ 2)) / 2 = m * (x * (x * (2 * (12 / g)))) / 2 := by ring
    rw [e]
    nlinarith
  · refine le_trans ?_ low
    rw [pw _ (by norm_num), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (K : ℝ) * Real.log 2 ≤ m * x := (mul_le_of_le_one_right (Nat.cast_nonneg K) L3).trans hK
    have h2 := mul_le_mul_of_nonneg_left (hxx.trans b7) m0
    have h3 := mul_le_mul_of_nonneg_left sq m0
    linarith

/-- The cut of the perpendicular degree satisfies the conditions of the cap. -/
theorem exists_fit {g c : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Fit g c (m ^ᵣ (-(1 / 400))) (g ^ 2 / 10 ^ 8) m (cutoff (1 / 400) m) := by
  obtain ⟨x₀, h0, hx⟩ := fit_of_small hg hg1 hc
  obtain ⟨m₀, hm⟩ := exists_large (η := 1 / 800) (by norm_num) (max 2 x₀⁻¹)
  refine ⟨m₀, fun m hm₀ => ?_⟩
  have h := hm m hm₀
  have e1 : m ^ᵣ (-(1 / 400)) = (m ^ᵣ (-(1 / 800))) ^ 2 := by rw [h.pow]; norm_num
  have e2 : (m : ℝ) * m ^ᵣ (-(1 / 800)) = m ^ᵣ (1 - 1 / 400 / 2) := by
    conv_lhs => rw [show (m : ℝ) * m ^ᵣ (-(1 / 800)) = m ^ᵣ 1 * m ^ᵣ (-(1 / 800)) by rw [← h.self]]
    rw [h.mul]; norm_num
  rw [e1]
  refine hx m _ _ (h.pos _) ?_ ?_ ?_
  · have := h.le_inv_const (C := x₀⁻¹) (a := -(1 / 800)) (le_max_right _ _) (by positivity) (by norm_num)
    rwa [inv_inv] at this
  · rw [e2]; exact Nat.floor_le (h.pos _).le
  · rw [e2]
    have h1 := Nat.lt_floor_add_one (m ^ᵣ (1 - 1 / 400 / 2))
    have h2 : 2 ≤ m ^ᵣ (1 - 1 / 400 / 2) := h.const_le (le_max_left _ _) (by norm_num)
    rw [cutoff]; linarith

/-- The final bound is below `1 / m`. -/
theorem exists_final : ∃ m₀ : ℕ, ∀ m ≥ m₀, cost m * (1 - m ^ᵣ (-(1 / 400)) / 3 / 4) ^ (3 * m) ≤ (m : ℝ)⁻¹ := by
  obtain ⟨m₀, hm⟩ := exists_large (η := 1 / 100) (by norm_num) (7 * (4 ^ 7 * 5040))
  refine ⟨m₀, fun m hm₀ => ?_⟩
  have h := hm m hm₀
  have m1 := h.one_le
  have m0 := h.n_pos
  set z := m ^ᵣ (-(1 / 400)) with hz
  have z0 : 0 < z := h.pos _
  have z1 : z ≤ 1 := h.pow_le_one (by norm_num)
  set y := (m : ℝ) * z / 4 with hy
  have y0 : 0 < y := by positivity
  have h1 : (1 - z / 3 / 4) ^ (3 * m) ≤ Real.exp (-y) := by
    have : 1 - z / 3 / 4 ≤ Real.exp (-(z / 12)) := by have := Real.add_one_le_exp (-(z / 12)); linarith
    refine (pow_le_pow_left₀ (by linarith) this _).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [hy]; ring
  have h2 := Real.pow_div_factorial_le_exp y y0.le 7
  have h3 : cost m ≤ 7 * (m : ℝ) ^ 4 := by
    have a1 : (m : ℝ) ≤ m ^ 4 := le_self_pow₀ m1 (by norm_num)
    have a2 : (1 : ℝ) ≤ m ^ 4 := one_le_pow₀ m1
    have a3 : (m : ℝ) ^ 3 ≤ m ^ 4 := pow_le_pow_right₀ m1 (by norm_num)
    have a4 : (m : ℝ) ^ 3 * (m + 1) = m ^ 4 + m ^ 3 := by ring
    unfold cost; rw [a4]; linarith
  have h4 : 7 * (4 ^ 7 * 5040) * (m : ℝ) ^ 5 ≤ ((m : ℝ) * z) ^ 7 := by
    have e1 : (m : ℝ) * z = m ^ᵣ (399 / 400) := by
      conv_lhs => rw [hz, show (m : ℝ) * m ^ᵣ (-(1 / 400)) = m ^ᵣ 1 * m ^ᵣ (-(1 / 400)) by rw [← h.self]]
      rw [h.mul]; norm_num
    rw [e1, h.pow, h.npow]
    exact h.absorb le_rfl (by norm_num)
  have e0 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  have X0 := Real.exp_pos y
  have h5 : 7 * (m : ℝ) ^ 5 ≤ Real.exp y := by
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by positivity), hy, div_pow, le_div_iff₀ (by norm_num), show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]]
    refine le_trans (le_of_eq ?_) h4
    ring
  calc _ ≤ 7 * (m : ℝ) ^ 4 * (Real.exp y)⁻¹ := by
        rw [← e0]; exact mul_le_mul h3 h1 (pow_nonneg (by linarith) _) (by positivity)
    _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ X0, inv_mul_eq_div, le_div_iff₀ m0]
        refine le_trans (le_of_eq ?_) h5; ring

end

end Duplex.Localize
