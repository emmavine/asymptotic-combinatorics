module

/- Adapted from ProperPlex/Tails/Cost.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Codes

/-! # Reconstruction cost at fixed support size -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem gauge_exp (hs : Scale n r) (hm : m ≤ r) (hgrid : GridGauges Γ b (modulus n)) :
    ((gaugeSet Γ b (modulus n)).card : ℝ) ≤ Real.exp (303 * (r : ℝ) ^ 2) := by
  calc
    _ ≤ (modulus n : ℝ) ^ (3 * m) := by exact_mod_cast hgrid.card
    _ ≤ Real.exp (101 * r) ^ (3 * m) := pow_le_pow_left₀ (by positivity) (modulus_exp hs) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_right
        (by exact_mod_cast hm : (m : ℝ) ≤ r) (Nat.cast_nonneg r)]

theorem records_exp (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n)
    (b : Fin m) (j : ℕ) :
    (Fintype.card (Records b V (modulus n) j) : ℝ) ≤ Real.exp (j * (103 * (r : ℝ) ^ 2)) := by
  rw [records_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul (vertices_exp hs hv)
    (pow_le_pow_left₀ (by positivity) (modulus_exp hs) _) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hr := (growth_of_scale hs).r_one
  have hh : ((m - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast (Nat.sub_le m 1).trans hm
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg r)]

theorem encoding_exp (hs : Scale n r) (hm : m ≤ r) (hv : Fintype.card V ≤ 3 * n)
    (hgrid : GridGauges Γ b (modulus n)) {j : ℕ} (hj : 1 ≤ j) :
    ((gaugeSet Γ b (modulus n)).card : ℝ) * Fintype.card (Records b V (modulus n) j) ≤
      Real.exp (406 * j * (r : ℝ) ^ 2) := by
  refine (mul_le_mul (gauge_exp hs hm hgrid) (records_exp hs hm hv b j)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (1 : ℝ) ≤ j)
    (sq_nonneg (r : ℝ))]

theorem fixed_cost (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r)
    {j : ℕ} (hj : 1 ≤ j) :
    406 * j * (r : ℝ) ^ 2 + (1 - α ^ 2 * j * (r : ℝ) ^ 4 / 16384) ≤
      -7 * tailCost α r := by
  have hr' := (growth_of_scale hs).r_one
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h₁ := tailCost_large hs ha hr
  have h₂ : 0 ≤ tailCost α r := (by positivity : 0 ≤ 1000 * (r : ℝ) ^ 3).trans h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg j)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (by decide : 2 ≤ 3))
    (Nat.cast_nonneg j)
  have h₅ := one_le_mul_of_one_le_of_one_le hj' (one_le_pow₀ (n := 2) hr')
  linarith only [h₃, h₄, h₅, mul_le_mul_of_nonneg_right hj' h₂,
    mul_le_mul_of_nonneg_left (tailCost_action α r) (Nat.cast_nonneg j)]

theorem fixed_weight (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r)
    (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n)) {j : ℕ} (hj : 1 ≤ j) :
    ((gaugeSet Γ b (modulus n)).card : ℝ) * Fintype.card (Records b V (modulus n) j) *
      Real.exp (1 - α ^ 2 * j * (r : ℝ) ^ 4 / 16384) ≤ Real.exp (-7 * tailCost α r) := by
  refine (mul_le_mul_of_nonneg_right (encoding_exp hs (tailOrder_m hr) hv hgrid hj)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (fixed_cost hs ha hr hj)

end ProperPlex.Fourier

end
