module

public import Duplex.Points.Forms

@[expose] public section

/-!
# The modulus of the cubic form and the amplitudes

With `b i` the mean of `|u i|`, the product `|Λ(u)| ∏ b i` is at most `1 - deficit u / 12`, and for a small deficit
`|Λ(u)| ≤ 1 - g / 4 * deficit u`. At a value close to one the amplitudes and the products of the phases are close to one.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d : ℝ}

/-! ### Real inequalities -/

lemma coarse_arith {b0 b1 b2 t0 t1 t2 : ℝ} (h0 : b0 ^ 2 + t0 ^ 2 = 1) (h1 : b1 ^ 2 + t1 ^ 2 = 1) (h2 : b2 ^ 2 + t2 ^ 2 = 1) :
    (b0 * b1 * b2 + 0.51 * (b0 * (t1 * t2) + b1 * (t2 * t0) + b2 * (t0 * t1)) + 5 / 2 * (t0 * t1 * t2)) * (b0 * b1 * b2) ≤
      1 - (t0 ^ 2 + t1 ^ 2 + t2 ^ 2) / 12 := by
  have s1 : b0 * (t1 * t2) * (b0 * b1 * b2) ≤ (b0 ^ 2 * b1 ^ 2 * t2 ^ 2 + b0 ^ 2 * b2 ^ 2 * t1 ^ 2) / 2 := by
    nlinarith [sq_nonneg (b0 * b1 * t2 - b0 * b2 * t1)]
  have s2 : b1 * (t2 * t0) * (b0 * b1 * b2) ≤ (b1 ^ 2 * b0 ^ 2 * t2 ^ 2 + b1 ^ 2 * b2 ^ 2 * t0 ^ 2) / 2 := by
    nlinarith [sq_nonneg (b1 * b0 * t2 - b1 * b2 * t0)]
  have s3 : b2 * (t0 * t1) * (b0 * b1 * b2) ≤ (b2 ^ 2 * b0 ^ 2 * t1 ^ 2 + b2 ^ 2 * b1 ^ 2 * t0 ^ 2) / 2 := by
    nlinarith [sq_nonneg (b2 * b0 * t1 - b2 * b1 * t0)]
  have c : ∀ x y : ℝ, 5 / 6 * (x * y) ≤ 1 / 4 * x ^ 2 + 3 / 4 * y ^ 2 := fun x y => by
    nlinarith [sq_nonneg (x - 5 / 3 * y)]
  have c0 := c (t0 * b1 * b2) (b0 * t1 * t2)
  have c1 := c (t1 * b0 * b2) (b1 * t0 * t2)
  have c2 := c (t2 * b0 * b1) (b2 * t0 * t1)
  have e0 : b0 ^ 2 = 1 - t0 ^ 2 := by linarith
  have e1 : b1 ^ 2 = 1 - t1 ^ 2 := by linarith
  have e2 : b2 ^ 2 = 1 - t2 ^ 2 := by linarith
  have x0 : t0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg b0]
  have x1 : t1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg b1]
  have x2 : t2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg b2]
  have q : (b0 * b1 * b2) * (b0 * b1 * b2) = b0 ^ 2 * b1 ^ 2 * b2 ^ 2 := by ring
  simp only [mul_pow] at c0 c1 c2
  have y0 := sq_nonneg t0; have y1 := sq_nonneg t1; have y2 := sq_nonneg t2
  have key : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ 1 → y ≤ 1 → z ≤ 1 →
      (1 - x) * (1 - y) * (1 - z) + 0.76 * (x * (1 - y) * (1 - z) + y * (1 - x) * (1 - z) + z * (1 - x) * (1 - y)) +
        0.75 * ((1 - x) * y * z + (1 - y) * x * z + (1 - z) * x * y) ≤ 1 - (x + y + z) / 12 := by
    intro x y z hx hy hz hx1 hy1 hz1
    have p1 := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hy1)) (sub_nonneg.mpr hz1)
    have p2 := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hz1)
    have p3 := mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hx1)) (sub_nonneg.mpr hy1)
    have p4 := mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hz1)
    have p5 := mul_nonneg (mul_nonneg hx hz) (sub_nonneg.mpr hy1)
    have p6 := mul_nonneg (mul_nonneg hy hz) (sub_nonneg.mpr hx1)
    have p7 := mul_nonneg (mul_nonneg hx hy) hz
    nlinarith
  have := key _ _ _ y0 y1 y2 x0 x1 x2
  rw [e0, e1, e2] at s1 s2 s3 c0 c1 c2 q
  nlinarith

/-- The terms of the expansion at the point `c u + v`, with `n i` the size of `v i` and `D² = ∑ n i²`. -/
lemma collect_arith {l ε D c0 c1 c2 n0 n1 n2 : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (h0 : c0 ^ 2 + n0 ^ 2 = 1) (h1 : c1 ^ 2 + n1 ^ 2 = 1) (h2 : c2 ^ 2 + n2 ^ 2 = 1) (h : D ^ 2 = n0 ^ 2 + n1 ^ 2 + n2 ^ 2) :
    l * (c0 * c1 * c2) + ε * (n0 + n1 + n2) +
        5 / 2 * ((1 - c0) * (n1 * n2) + (1 - c1) * (n2 * n0) + (1 - c2) * (n0 * n1)) + 5 / 2 * (n0 * n1 * n2) ≤
      l + 3 * ε * D + D ^ 2 * (5 / 4 * D + 11 / 8 * D ^ 2 - l / 2) := by
  have small : ∀ c n : ℝ, 0 ≤ c → c ^ 2 + n ^ 2 = 1 → c ≤ 1 - n ^ 2 / 2 := fun c n _ h => by nlinarith [sq_nonneg (1 - c)]
  have one : ∀ c n : ℝ, 0 ≤ c → c ^ 2 + n ^ 2 = 1 → 1 - c ≤ n ^ 2 := fun c n hc h => by
    have : c ≤ 1 := by nlinarith [sq_nonneg n]
    nlinarith
  have a0 := small c0 n0 hc0 h0; have a1 := small c1 n1 hc1 h1; have a2 := small c2 n2 hc2 h2
  have b0 := one c0 n0 hc0 h0; have b1 := one c1 n1 hc1 h1; have b2 := one c2 n2 hc2 h2
  have le : ∀ n : ℝ, 0 ≤ n → n ^ 2 ≤ D ^ 2 → n ≤ D := fun n _ h => by
    by_contra hh; push Not at hh; nlinarith
  have d0 := le n0 hn0 (by nlinarith [sq_nonneg n1, sq_nonneg n2])
  have d1 := le n1 hn1 (by nlinarith [sq_nonneg n0, sq_nonneg n2])
  have d2 := le n2 hn2 (by nlinarith [sq_nonneg n0, sq_nonneg n1])
  have p12 : n1 * n2 ≤ D ^ 2 / 2 := by nlinarith [sq_nonneg (n1 - n2), sq_nonneg n0]
  have p20 : n2 * n0 ≤ D ^ 2 / 2 := by nlinarith [sq_nonneg (n2 - n0), sq_nonneg n1]
  have p01 : n0 * n1 ≤ D ^ 2 / 2 := by nlinarith [sq_nonneg (n0 - n1), sq_nonneg n2]
  have q0 : (1 - c0) * (n1 * n2) ≤ n0 ^ 2 * (D ^ 2 / 2) := mul_le_mul b0 p12 (mul_nonneg hn1 hn2) (sq_nonneg _)
  have q1 : (1 - c1) * (n2 * n0) ≤ n1 ^ 2 * (D ^ 2 / 2) := mul_le_mul b1 p20 (mul_nonneg hn2 hn0) (sq_nonneg _)
  have q2 : (1 - c2) * (n0 * n1) ≤ n2 ^ 2 * (D ^ 2 / 2) := mul_le_mul b2 p01 (mul_nonneg hn0 hn1) (sq_nonneg _)
  have q3 : n0 * n1 * n2 ≤ D ^ 2 / 2 * D := mul_le_mul p01 d2 hn2 (by positivity)
  have q4 : ε * (n0 + n1 + n2) ≤ ε * (3 * D) := mul_le_mul_of_nonneg_left (by linarith) hε
  have q5 : c0 * c1 * c2 ≤ 1 - D ^ 2 / 2 + D ^ 4 / 8 := by
    have y0 : 0 ≤ 1 - n0 ^ 2 / 2 := hc0.trans a0
    have y1 : 0 ≤ 1 - n1 ^ 2 / 2 := hc1.trans a1
    have y2 : 0 ≤ 1 - n2 ^ 2 / 2 := hc2.trans a2
    have r1 : c0 * c1 * c2 ≤ (1 - n0 ^ 2 / 2) * (1 - n1 ^ 2 / 2) * (1 - n2 ^ 2 / 2) :=
      mul_le_mul (mul_le_mul a0 a1 hc1 y0) a2 hc2 (mul_nonneg y0 y1)
    refine r1.trans ?_
    have e : D ^ 4 = (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) ^ 2 := by rw [← h]; ring
    rw [e, h]
    have : 0 ≤ n0 ^ 2 * n1 ^ 2 * n2 ^ 2 := by positivity
    linarith [sq_nonneg (n0 ^ 2), sq_nonneg (n1 ^ 2), sq_nonneg (n2 ^ 2)]
  have q6 : l * (c0 * c1 * c2) ≤ l - l * D ^ 2 / 2 + D ^ 4 / 8 := by
    have := mul_le_mul_of_nonneg_left q5 hl
    have : l * (D ^ 4 / 8) ≤ 1 * (D ^ 4 / 8) := mul_le_mul_of_nonneg_right hl1 (by positivity)
    linarith
  have e : (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (D ^ 2 / 2) = D ^ 4 / 2 := by rw [← h]; ring
  linarith

lemma sum_turns {A : Type*} [AddCommMonoid A] (f : Fin 3 → Fin 3 → Fin 3 → A) :
    ∑ k, f k (k + 1) (k + 2) = f 0 1 2 + f 1 2 0 + f 2 0 1 := Fin.sum_univ_three _

/-! ### The moduli -/

/-- The mean of the modulus in a block. -/
def mean (u : Vect m) (i : Fin 3) : ℝ := (∑ a, ‖u i a‖) / m

lemma deficit_eq (u : Vect m) : deficit u = ∑ i, (1 - mean u i ^ 2) := rfl

lemma mean_nonneg (u : Vect m) (i : Fin 3) : 0 ≤ mean u i := by unfold mean; positivity

def modulus (u : Vect m) : Vect m := fun i a => ((‖u i a‖ : ℝ) : ℂ)

lemma cubic_modulus (μ : Triple m → ℝ) (u : Vect m) : cubic μ (modulus u) = ((∑ e, μ e * ∏ i, ‖u i (e i)‖ : ℝ) : ℂ) := by
  rw [cubic]; push_cast; rfl

lemma modulus_nonneg (h : Regular g d μ) (u : Vect m) : 0 ≤ ∑ e, μ e * ∏ i, ‖u i (e i)‖ :=
  sum_nonneg fun e _ => mul_nonneg (h.nonneg e) (prod_nonneg fun _ _ => norm_nonneg _)

lemma norm_cubic_modulus (h : Regular g d μ) (u : Vect m) : ‖cubic μ (modulus u)‖ = ∑ e, μ e * ∏ i, ‖u i (e i)‖ := by
  rw [cubic_modulus, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (modulus_nonneg h u)]

lemma norm_cubic_le (h : Regular g d μ) (u : Vect m) : ‖cubic μ u‖ ≤ ‖cubic μ (modulus u)‖ := by
  rw [norm_cubic_modulus h]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun e _ => ?_)
  rw [norm_mul, Complex.norm_real, norm_prod, Real.norm_eq_abs, abs_of_nonneg (h.nonneg e)]

/-- The difference between the modulus and its mean. -/
def centred (u : Vect m) : Vect m := fun i a => ((‖u i a‖ - mean u i : ℝ) : ℂ)

lemma sum_norm (hm : 0 < m) (u : Vect m) (i : Fin 3) : ∑ a, ‖u i a‖ = m * mean u i := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mean, mul_div_cancel₀ _ this]

lemma centred_sum (hm : 0 < m) (u : Vect m) (i : Fin 3) : ∑ a, centred u i a = 0 := by
  have : ∑ a, centred u i a = ((∑ a, (‖u i a‖ - mean u i) : ℝ) : ℂ) := by simp [centred]
  rw [this, sum_sub_distrib, sum_norm hm]; simp

lemma centred_size (hm : 0 < m) {u : Vect m} (hu : Unit u) (i : Fin 3) : mean u i ^ 2 + size (centred u i) ^ 2 = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : ∑ a, ‖centred u i a‖ ^ 2 = m - m * mean u i ^ 2 := by
    have e : ∀ a, ‖centred u i a‖ ^ 2 = ‖u i a‖ ^ 2 - 2 * mean u i * ‖u i a‖ + mean u i ^ 2 := fun a => by
      rw [centred, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_norm hm, hu i]
    simp; ring
  rw [size_sq, this]; field_simp; ring

/-- The expansion around the means. -/
lemma modulus_expand (hm : 0 < m) (h : Regular g d μ) (u : Vect m) : cubic μ (modulus u) =
    (∏ i, (mean u i : ℂ)) + ∑ k, (mean u k : ℂ) * cross μ (k + 1) (k + 2) (centred u (k + 1)) (centred u (k + 2)) +
      cubic μ (centred u) := by
  have e : modulus u = fun i a => (mean u i : ℂ) * (1 : Vect m) i a + centred u i a := by
    funext i a; simp [modulus, centred]
  have one : cubic μ (1 : Vect m) = 1 := by
    have := total hm h
    simp only [cubic, Pi.one_apply, prod_const_one, mul_one]
    exact_mod_cast this
  have lin : ∀ i, cubic μ (update (1 : Vect m) i (centred u i)) = 0 := by
    intro i
    rw [cubic_update]
    simp only [Pi.one_apply, mul_one]
    rw [sum_one h, centred_sum hm, zero_div]
  have quad : ∀ k, cubic μ (update (centred u) k ((1 : Vect m) k)) =
      cross μ (k + 1) (k + 2) (centred u (k + 1)) (centred u (k + 2)) := by
    intro k
    rw [cubic_update]
    simp only [Pi.one_apply, one_mul]
    rw [sum_mul_mul hm, centred_sum hm, centred_sum hm]; simp
  rw [e, cubic_expand, one]
  simp only [lin, quad]
  simp

lemma modulus_le (hm : 0 < m) (h : Regular g d μ) (u : Vect m) : ‖cubic μ (modulus u)‖ ≤
    ∏ i, mean u i + ∑ k, mean u k * (0.51 * (size (centred u (k + 1)) * size (centred u (k + 2)))) +
      5 / 2 * ∏ i, size (centred u i) := by
  rw [modulus_expand hm h]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) (cubic_le hm h.norm _))
  · rw [norm_prod]
    exact le_of_eq (prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mean_nonneg u i)])
  · refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mean_nonneg u k)]
    exact mul_le_mul_of_nonneg_left (cross_le hm h (by revert k; decide) _ _) (mean_nonneg u k)

lemma deficit_sizes (hm : 0 < m) {u : Vect m} (hu : Unit u) : deficit u = ∑ i, size (centred u i) ^ 2 := by
  rw [deficit_eq]; exact sum_congr rfl fun i _ => by linarith [centred_size hm hu i]

/-- **The product with the means.** -/
theorem coarse_bound (hm : 0 < m) (h : Regular g d μ) {u : Vect m} (hu : Unit u) :
    ‖cubic μ u‖ * ∏ i, (∑ a, ‖u i a‖) / m ≤ 1 - deficit u / 12 := by
  have h1 := (norm_cubic_le h u).trans (modulus_le hm h u)
  have h2 : 0 ≤ ∏ i, mean u i := prod_nonneg fun i _ => mean_nonneg u i
  refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
  rw [deficit_sizes hm hu]
  rw [sum_turns fun k i j => mean u k * (0.51 * (size (centred u i) * size (centred u j)))]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three]
  have := coarse_arith (centred_size hm hu 0) (centred_size hm hu 1) (centred_size hm hu 2)
  refine le_trans (le_of_eq ?_) this
  ring

/-- **The bound for a small deficit.** -/
theorem fine_bound (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) {u : Vect m} (hu : Unit u)
    (hd : deficit u ≤ (g / 50) ^ 2) : ‖cubic μ (modulus u)‖ ≤ 1 - g / 4 * deficit u := by
  set X : Fin 3 → ℂ := fun k => cross μ (k + 1) (k + 2) (centred u (k + 1)) (centred u (k + 2)) with hX
  set n : Fin 3 → ℝ := fun i => size (centred u i) with hn
  have n0 : ∀ i, 0 ≤ n i := fun i => size_nonneg _
  have b0 := mean_nonneg u
  have hs := centred_size hm hu
  have b1 : ∀ i, mean u i ≤ 1 := fun i => by nlinarith [hs i, b0 i, sq_nonneg (size (centred u i))]
  have h1 : ∑ k, (mean u k : ℂ) * X k = ∑ k, X k + ∑ k, ((mean u k - 1 : ℝ) : ℂ) * X k := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring
  have h2 : ‖∑ k, X k‖ ≤ (1 - g) / 2 * deficit u := by rw [deficit_sizes hm hu]; exact cross_sum_le hm h _
  have h3 : ‖∑ k, ((mean u k - 1 : ℝ) : ℂ) * X k‖ ≤ ∑ k, 5 / 2 * ((1 - mean u k) * (n (k + 1) * n (k + 2))) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (b1 k))]
    have := mul_le_mul_of_nonneg_left (cross_le hm h (by revert k; decide : k + 1 ≠ k + 2) (centred u (k + 1)) (centred u (k + 2)))
      (sub_nonneg.mpr (b1 k))
    have := mul_nonneg (sub_nonneg.mpr (b1 k)) (mul_nonneg (n0 (k + 1)) (n0 (k + 2)))
    simp only [hX, hn] at *
    linarith
  have h4 := cubic_le hm h.norm (centred u)
  have h5 : ‖∏ i, (mean u i : ℂ)‖ = ∏ i, mean u i := by
    rw [norm_prod]; exact prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b0 i)]
  set D := √(deficit u) with hD
  have dn : 0 ≤ deficit u := by rw [deficit_sizes hm hu]; positivity
  have D2 : D ^ 2 = deficit u := Real.sq_sqrt dn
  have D0 : 0 ≤ D := Real.sqrt_nonneg _
  have D1 : D ≤ g / 50 := Real.sqrt_le_iff.mpr ⟨by positivity, hd⟩
  have key := collect_arith (l := 1) (ε := 0) zero_le_one le_rfl le_rfl D0 (b0 0) (b0 1) (b0 2) (n0 0) (n0 1) (n0 2)
    (hs 0) (hs 1) (hs 2) (by rw [D2, deficit_sizes hm hu, Fin.sum_univ_three])
  rw [sum_turns fun k i j => 5 / 2 * ((1 - mean u k) * (n i * n j))] at h3
  rw [Fin.prod_univ_three] at h4
  have h6 : ‖cubic μ (modulus u)‖ ≤ ‖∏ i, (mean u i : ℂ)‖ + (‖∑ k, X k‖ + ‖∑ k, ((mean u k - 1 : ℝ) : ℂ) * X k‖) + ‖cubic μ (centred u)‖ := by
    rw [modulus_expand hm h, h1]
    exact norm_add₃_le.trans (by gcongr; exact norm_add_le _ _)
  rw [h5, Fin.prod_univ_three] at h6
  rw [← D2] at h2 ⊢
  have h7 : D ^ 2 * (5 / 4 * D + 11 / 8 * D ^ 2) ≤ D ^ 2 * (g / 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg D)
  simp only [hn] at *
  linarith

end

end Duplex.Points
