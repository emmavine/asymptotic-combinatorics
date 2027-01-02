module

public import Duplex.Words.Weight

@[expose] public section

/-!
# A sector as a matrix with amplitudes

`Axis` collects what the count of the words uses of a stationary point: the amplitudes, the matrix of the pairs, its kernel and
its size.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {σ : Type} [Fintype σ]

/-- The pair matrix `B` of a stationary point with amplitudes `a`; `b` is the block of a letter. -/
structure Axis (b : σ → Fin 3) (a : σ → ℝ) (B : Matrix σ σ ℂ) (θ E ρ : ℝ) : Prop where
  symm : B.IsSymm
  trace : B.trace = 0
  kernel : ∀ i v, ∑ w with b w = i, B v w * a w = 0
  theta : 0 ≤ θ
  small : Small θ B
  energy : Pairs.energy B ≤ E
  row : ∀ v, mass (B v) ≤ ρ
  entry : ∀ v w, ‖B v w‖ ≤ ρ
  nonneg : ∀ v, 0 ≤ a v
  le : ∀ v, a v ≤ 2
  square : ∑ v, a v ^ 2 = Fintype.card σ

/-- The word with multiplicities `k`: the product of the series of values of the letters. -/
def word (M : ℕ) (b : σ → Fin 3) (a : σ → ℝ) (k : σ → ℕ) : MvPolynomial σ Ring3 :=
  prodPoly M fun v => rowSeries (MvPolynomial.C (a v : ℂ)) (1 + MvPolynomial.X (b v)) (k v)

/-- The letters after the resummation. -/
def letters (b : σ → Fin 3) (a : σ → ℝ) (k : σ → ℕ) (v : σ) : PowerSeries Ring3 :=
  letter (MvPolynomial.C (bias (a v) : ℂ)) (MvPolynomial.C (a v : ℂ)) (1 + MvPolynomial.X (b v)) (k v)

/-- The pair matrix with coefficients in the ring of polynomials. -/
def lift (B : Matrix σ σ ℂ) : Matrix σ σ Ring3 := B.map MvPolynomial.C

variable {b : σ → Fin 3} {a : σ → ℝ} {B : Matrix σ σ ℂ} {θ E ρ r δ : ℝ} {M : ℕ}

lemma lift_symm (h : B.IsSymm) : (lift B).IsSymm := by ext v w; simp [lift, h.apply]

lemma prodPoly_scale (e : σ → Ring3) (c : σ → PowerSeries Ring3) :
    prodPoly M (fun v => PowerSeries.C (e v) * c v) = MvPolynomial.C (∏ v, e v) * prodPoly M c := by
  rw [prodPoly_eq, prodPoly_eq, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [MvPolynomial.C_mul_monomial, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun v _ => PowerSeries.coeff_C_mul _ _ _

lemma prod_bias (h : ∑ v, a v ^ 2 = Fintype.card σ) : ∏ v, bias (a v) = 1 := by
  simp only [bias]
  rw [← Real.exp_sum, ← sum_div, sum_sub_distrib, h]
  simp

/-- The resummation of a word. -/
theorem Axis.level_word (x : Axis b a B θ E ρ) (k : σ → ℕ) {h : ℕ} (hM : 2 * h ≤ M) :
    level (lift B) h (word M b a k) = PowerSeries.coeff h
      (factor (lift B) * pairings (resolvent (lift B)) (MvPolynomial.map PowerSeries.C (prodPoly M (letters b a k)))) := by
  let u : σ → Ring3 := fun v => (1 + MvPolynomial.X (b v) - 1) * MvPolynomial.C (a v : ℂ)
  have hu : (lift B).mulVec u = 0 := by
    funext v
    have e : ∑ w, lift B v w * u w = ∑ i, MvPolynomial.X i * MvPolynomial.C (∑ w with b w = i, B v w * a w) := by
      rw [← sum_fiberwise univ b fun w => lift B v w * u w]
      refine sum_congr rfl fun i _ => ?_
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [lift, Matrix.map_apply, map_mul]
      simp only [u, (mem_filter.1 hw).2]
      ring
    change ∑ w, lift B v w * u w = 0
    rw [e]
    exact sum_eq_zero fun i _ => by rw [x.kernel i v, map_zero, mul_zero]
  rw [← level_gauss (lift B) (lift_symm x.symm) _ hM]
  have g : (fun v => gauss Ring3 * letters b a k v) = fun v => PowerSeries.C (MvPolynomial.C (bias (a v) : ℂ)) *
      (expo (u v) * rowSeries (MvPolynomial.C (a v : ℂ)) (1 + MvPolynomial.X (b v)) (k v)) :=
    funext fun v => gauss_letter _ _ _ _
  have p : ∏ v, (MvPolynomial.C (bias (a v) : ℂ) : Ring3) = 1 := by
    rw [← map_prod, ← Complex.ofReal_prod, prod_bias x.square, Complex.ofReal_one, map_one]
  rw [g, prodPoly_scale, p, map_one, one_mul, level_shift (lift B) (lift_symm x.symm) u hu _ hM]
  rfl

/-! ### Sizes -/

/-- A series with constant coefficients. -/
lemma below_lift (hδ : 0 ≤ δ) {F : PowerSeries ℂ} {c : ℝ}
    (h : ∀ n, ∑ q ∈ range n, ‖PowerSeries.coeff q F‖ * r ^ q ≤ c) :
    Below (wt δ) r (PowerSeries.map (MvPolynomial.C (σ := Fin 3)) F) c := fun n => by
  simpa only [PowerSeries.coeff_map, wt_C hδ] using h n

lemma Axis.factor_below (x : Axis b a B θ E ρ) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (h1 : r * θ < 1) :
    Below (wt δ) r (factor (lift B)) (factorCost E θ r) := by
  rw [lift, factor_map]
  refine below_lift hδ fun n => (factor_bound x.small x.symm x.trace x.theta hr h1 n).trans ?_
  refine Real.exp_le_exp.2 ?_
  have i : 0 ≤ (1 - r * θ)⁻¹ := inv_nonneg.2 (by linarith)
  have := x.energy
  gcongr

/-- The constant of the entries of the new matrix. -/
def entryCost (θ ρ r : ℝ) : ℝ := ρ * (r + r ^ 2 * (1 - r * θ)⁻¹)

lemma lift_pow (B : Matrix σ σ ℂ) (q : ℕ) (v w : σ) : (lift B ^ q) v w = MvPolynomial.C ((B ^ q) v w) := by
  rw [lift, show B.map MvPolynomial.C = (MvPolynomial.C (σ := Fin 3)).mapMatrix B from rfl, ← map_pow]; rfl

lemma Axis.resolvent_below (x : Axis b a B θ E ρ) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (h1 : r * θ < 1) (v w : σ) :
    Below (wt δ) r (resolvent (lift B) v w) (entryCost θ ρ r) := by
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans (x.entry v w)
  have t0 := x.theta
  have i0 : 0 ≤ (1 - r * θ)⁻¹ := inv_nonneg.2 (by linarith)
  have c (q : ℕ) : wt δ (PowerSeries.coeff q (resolvent (lift B) v w)) = if q = 0 then 0 else ‖(B ^ q) v w‖ := by
    rw [resolvent, Matrix.of_apply, PowerSeries.coeff_mk]
    split_ifs
    · exact (wt_size hδ).zero
    · rw [lift_pow, ← map_one (MvPolynomial.C (σ := Fin 3) (R := ℂ)), ← map_neg, ← map_pow, ← map_mul, wt_C hδ]
      simp
  intro n
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show n ≤ n + 2 by omega)) fun _ _ _ =>
    mul_nonneg ((wt_size hδ).nonneg _) (pow_nonneg hr _)).trans ?_
  rw [sum_range_succ', sum_range_succ']
  simp only [c, Nat.succ_ne_zero, if_false, if_true, zero_mul, add_zero, zero_add, pow_one]
  have g : ∑ q ∈ range n, ‖(B ^ (q + 1 + 1)) v w‖ * r ^ (q + 1 + 1) ≤ ρ * (r ^ 2 * (1 - r * θ)⁻¹) := by
    have s : √(mass (B v)) * √(mass (B w)) ≤ ρ := by
      refine (mul_le_mul (Real.sqrt_le_sqrt (x.row v)) (Real.sqrt_le_sqrt (x.row w)) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ρ0)
    calc _ ≤ ∑ q ∈ range n, ρ * r ^ 2 * (r * θ) ^ q := sum_le_sum fun q _ => by
          refine (mul_le_mul_of_nonneg_right ((x.small.entry x.symm t0 q v w).trans
            (mul_le_mul_of_nonneg_right s (pow_nonneg t0 q))) (pow_nonneg hr _)).trans_eq ?_
          rw [mul_pow]; ring
      _ ≤ ρ * r ^ 2 * (1 - r * θ)⁻¹ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (geometric_le (mul_nonneg hr t0) h1 n) (by positivity)
      _ = _ := by ring
  have f := mul_le_mul_of_nonneg_right (x.entry v w) hr
  rw [entryCost, mul_add]
  linarith

lemma resolvent_zero (B : Matrix σ σ ℂ) (v w : σ) : PowerSeries.coeff 0 (resolvent (lift B) v w) = 0 := by
  simp [resolvent]

end

end Duplex.Words
