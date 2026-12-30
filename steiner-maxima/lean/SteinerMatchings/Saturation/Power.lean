module

public import SteinerMatchings.Saturation.Amplitude

@[expose] public section

/-! Finite powers and the consequences of near equality in the product bound. -/

namespace SteinerMatchings.Saturation

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Laws Directions
open scoped Real

variable {d n k r : ℕ} {w : Table d n} {v : Vec (Fin n)} {ε : ℝ}
variable {E : System n} {η γ δ : ℝ}

variable {b L T Z U : ℝ}

/-- Bernoulli's estimate in a form that also works for a zero base. -/
theorem power_gap (hb : 0 ≤ b) (k : ℕ) :
    (k : ℝ) * (1 - b) * b^k ≤ 1 - b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 0 ≤ (1 - b) * (1 - b^(k+1)) := by
      rcases le_total b 1 with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_one₀ hb h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (one_le_pow₀ h))
    rw [pow_succ] at he ⊢
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right ih hb]

theorem size_ratio (s : Size d n δ) (hk : n = d * k + 2) :
    (n : ℝ) / (2 * d) ≤ k ∧ (k : ℝ) ≤ n := by
  have he : (n : ℝ) = d * (k : ℝ) + 2 := by exact_mod_cast hk
  have hd : (4 : ℝ) ≤ d := by exact_mod_cast s.dim
  have hn : (d : ℝ) ≤ n := by exact_mod_cast s.dn
  constructor
  · rw [div_le_iff₀ (by linarith : 0 < 2 * (d : ℝ))]
    linarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem scaled_gap (s : Size d n δ) (hk : n = d * k + 2)
    (hL : 0 ≤ L) (he : L ≤ (n : ℝ) * (1 - b) + δ) :
    L / (2 * d) - δ ≤ (k : ℝ) * (1 - b) := by
  obtain ⟨hl, hu⟩ := size_ratio s hk
  apply le_of_mul_le_mul_left _ s.npos
  calc
    _ = (n : ℝ) / (2 * d) * L - (n : ℝ) * δ := by ring
    _ ≤ (k : ℝ) * L - (k : ℝ) * δ :=
      sub_le_sub (mul_le_mul_of_nonneg_right hl hL) (mul_le_mul_of_nonneg_right hu s.pos.le)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]

theorem power_budget (s : Size d n δ) (hk : n = d * k + 2)
    (hb : 0 ≤ b) (hL : 0 ≤ L) (he : L ≤ (n : ℝ) * (1 - b) + δ) :
    b^k * (1 - δ + L / (2 * d)) ≤ 1 := by
  have hh := scaled_gap s hk hL he
  linarith [power_gap hb k, mul_le_mul_of_nonneg_right hh (pow_nonneg hb k)]

theorem power_upper (s : Size d n δ) (hm : Margin d η γ) (hδ : 2 * δ ≤ γ)
    (ht : 0 ≤ T) (hL : 0 ≤ L) (he : T * (1 - δ + L / (2 * d)) ≤ 1) :
    T ≤ 1 + 2 * δ := by
  have hp : 0 < 1 - δ := by linarith [hm.small]
  have hx : 0 ≤ L / (2 * d) := by positivity
  apply le_of_mul_le_mul_right _ hp
  have hh : T * (1 - δ) ≤ 1 := by linarith [mul_nonneg ht hx]
  nlinarith [s.pos, hm.small]

theorem power_loss (s : Size d n δ) (hm : Margin d η γ) (hδ : 2 * δ ≤ γ)
    (ht : 1 - γ ≤ T) (hL : 0 ≤ L) (he : T * (1 - δ + L / (2 * d)) ≤ 1) :
    L ≤ 8 * d * γ := by
  have hp : 1 / 2 ≤ T := by linarith [hm.small]
  have hx : 0 ≤ L / (2 * d) := by positivity
  have hu : L / (2 * d) ≤ 4 * γ := by
    have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 - δ by linarith [hm.small])
    linarith [mul_le_mul_of_nonneg_right hp hx, mul_nonneg hm.pos.le s.pos.le, hm.pos]
  rw [div_le_iff₀ (by have := s.dpos; positivity : 0 < 2 * (d : ℝ))] at hu
  linarith

theorem product_upper (ht : 0 ≤ T) (hz : 0 ≤ Z) (hz' : Z ≤ 1) (hu' : U ≤ 1) :
    T * Z * U ≤ T :=
  (mul_le_of_le_one_right (mul_nonneg ht hz) hu').trans (mul_le_of_le_one_right ht hz')

theorem factor_lower (hg : 0 ≤ γ) (ht : 0 ≤ T) (ht' : T ≤ 1 + γ)
    (hz : 0 ≤ Z) (hz' : Z ≤ 1) (hu' : U ≤ 1) (he : 1 - γ ≤ T * Z * U) :
    1 - 2 * γ ≤ Z := by
  have hh := (he.trans (mul_le_of_le_one_right (mul_nonneg ht hz) hu')).trans
    (mul_le_mul_of_nonneg_right ht' hz)
  linarith [mul_le_of_le_one_right hg hz']

theorem factors_lower (hg : 0 ≤ γ) (ht : 0 ≤ T) (ht' : T ≤ 1 + γ)
    (hz : 0 ≤ Z) (hz' : Z ≤ 1) (hu : 0 ≤ U) (hu' : U ≤ 1) (he : 1 - γ ≤ T * Z * U) :
    1 - γ ≤ T ∧ 1 - 2 * γ ≤ Z ∧ 1 - 2 * γ ≤ U := by
  refine ⟨he.trans (product_upper ht hz hz' hu'), factor_lower hg ht ht' hz hz' hu' he, ?_⟩
  rw [mul_right_comm] at he
  exact factor_lower hg ht ht' hu hu' hz' he

end

end SteinerMatchings.Saturation
