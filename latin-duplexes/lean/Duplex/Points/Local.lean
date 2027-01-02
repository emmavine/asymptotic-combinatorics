module

public import Duplex.Points.Amplitudes

@[expose] public section

/-!
# The cubic form near a point of value close to one

`High` is a point of real value `lam` with a small deficit. At such a point the products of phases and amplitudes are close to
one in square mean, and the quadratic terms keep a part of the spectral gap. This gives the strict decrease `drift`.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam : ℝ} {u : Vect m}

lemma next_all : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ (univ : Finset (Fin 3)) = {k, k + 1, k + 2} ∧ k + 1 ≠ k + 2 := by decide

lemma next_ne : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide

structure High (g : ℝ) (μ : Triple m → ℝ) (u : Vect m) (lam : ℝ) : Prop where
  unit : Unit u
  value : cubic μ u = (lam : ℂ)
  deficit : Gains.deficit u ≤ (g / 50) ^ 2

/-- Phases, one at the zeros. -/
def spin (u : Vect m) : Vect m := fun i a => phase (u i a)

def turn (u : Vect m) (e : Triple m) : ℂ := ∏ i, spin u i (e i)

lemma norm_turn (u : Vect m) (e : Triple m) : ‖turn u e‖ = 1 := by
  rw [turn, norm_prod]; exact prod_eq_one fun i _ => norm_phase _

lemma spin_mul (u : Vect m) (i : Fin 3) (a : Fin m) : spin u i a * ‖u i a‖ = u i a := phase_mul _

/-- The product of the moduli. -/
def height (u : Vect m) (e : Triple m) : ℝ := ∏ i, ‖u i (e i)‖

lemma prod_spin (u : Vect m) (e : Triple m) : turn u e * (height u e : ℂ) = ∏ i, u i (e i) := by
  rw [turn, height]; push_cast
  rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => spin_mul u i _

/-- The square mean of `|u i| - 1`. -/
lemma amplitude_error (hm : 0 < m) (hu : Unit u) (i : Fin 3) :
    (∑ a, (‖u i a‖ - 1) ^ 2) / m ≤ 2 * deficit u := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : ∑ a, (‖u i a‖ - 1) ^ 2 = m * (2 - 2 * mean u i) := by
    have : ∀ a, (‖u i a‖ - 1) ^ 2 = ‖u i a‖ ^ 2 - 2 * ‖u i a‖ + 1 := fun a => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_norm hm, hu i]
    simp; ring
  have hs := centred_size hm hu
  have b1 : mean u i ≤ 1 := by nlinarith [hs i, mean_nonneg u i, sq_nonneg (size (centred u i))]
  have h1 : 1 - mean u i ^ 2 ≤ deficit u := by
    rw [deficit_eq]
    exact single_le_sum (f := fun i => 1 - mean u i ^ 2) (fun j _ => by nlinarith [hs j, sq_nonneg (size (centred u j))]) (mem_univ i)
  rw [e, mul_div_cancel_left₀ _ hm']
  nlinarith [mean_nonneg u i]

lemma one_sub_re (z : ℂ) (h : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h]; norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; linarith

namespace High
variable (hu : High g μ u lam) (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1)
include hu hm h hg hg1

lemma modulus_le : ∑ e, μ e * height u e ≤ 1 - g / 4 * Gains.deficit u := by
  have := fine_bound hm h hg hg1 hu.unit hu.deficit
  rwa [norm_cubic_modulus h] at this

lemma lam_le : lam ≤ 1 - g / 4 * Gains.deficit u := by
  have h1 := norm_cubic_le h u
  rw [hu.value, Complex.norm_real, norm_cubic_modulus h] at h1
  exact (le_abs_self _).trans (h1.trans (hu.modulus_le hm h hg hg1))

lemma deficit_le : Gains.deficit u ≤ 4 / g * (1 - lam) := by
  have := hu.lam_le hm h hg hg1
  rw [div_mul_eq_mul_div, le_div_iff₀ hg]; linarith

lemma tau_nonneg : 0 ≤ 1 - lam := by
  have h1 := hu.lam_le hm h hg hg1
  have h2 : 0 ≤ Gains.deficit u := by rw [deficit_sizes hm hu.unit]; positivity
  have := mul_nonneg (by linarith : 0 ≤ g / 4) h2
  linarith

/-- The products of phases. -/
lemma turn_le : ∑ e, μ e * (1 - (turn u e).re) ≤ 200 / g * (1 - lam) := by
  have h0 := hu.tau_nonneg hm h hg hg1
  have re : ∀ e, 0 ≤ 1 - (turn u e).re ∧ 1 - (turn u e).re ≤ 2 := fun e => by
    have h1 := abs_le.mp ((Complex.abs_re_le_norm (turn u e)).trans_eq (norm_turn u e))
    constructor <;> linarith
  have h1 : ∀ e, 1 - (turn u e).re ≤ 8 * (height u e * (1 - (turn u e).re)) + 8 * ∑ i, (‖u i (e i)‖ - 1) ^ 2 := by
    intro e
    obtain ⟨r0, r2⟩ := re e
    have p0 : 0 ≤ height u e := prod_nonneg fun _ _ => norm_nonneg _
    by_cases hc : ∃ i, ‖u i (e i)‖ < 1 / 2
    · obtain ⟨i, hi⟩ := hc
      have h2 := single_le_sum (f := fun i => (‖u i (e i)‖ - 1) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
      have h3 : 1 / 4 ≤ (‖u i (e i)‖ - 1) ^ 2 := by nlinarith [norm_nonneg (u i (e i))]
      have := mul_nonneg p0 r0
      linarith
    · push Not at hc
      have h2 : (1 / 8 : ℝ) ≤ height u e := by
        rw [height, Fin.prod_univ_three]
        have h3 := mul_le_mul (hc 0) (hc 1) (by norm_num) (norm_nonneg _)
        have h4 := mul_le_mul h3 (hc 2) (by norm_num) (by positivity)
        linarith
      have h3 : 0 ≤ ∑ i, (‖u i (e i)‖ - 1) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h2 r0]
  have h2 : ∑ e, μ e * (height u e * (1 - (turn u e).re)) ≤ 1 - lam := by
    have e1 : ∑ e, μ e * height u e * (turn u e).re = lam := by
      have := congrArg Complex.re hu.value
      rw [Complex.ofReal_re, cubic, Complex.re_sum] at this
      rw [← this]
      refine sum_congr rfl fun e _ => ?_
      rw [Complex.re_ofReal_mul, ← prod_spin, mul_comm (turn u e), Complex.re_ofReal_mul, mul_assoc]
    have e2 := hu.modulus_le hm h hg hg1
    have e3 : 0 ≤ g / 4 * Gains.deficit u := by rw [deficit_sizes hm hu.unit]; positivity
    have e4 : ∑ e, μ e * (height u e * (1 - (turn u e).re)) =
        ∑ e, μ e * height u e - ∑ e, μ e * height u e * (turn u e).re := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun e _ => by ring
    rw [e4, e1]; linarith
  have h3 : ∑ e, μ e * ∑ i, (‖u i (e i)‖ - 1) ^ 2 ≤ 6 * Gains.deficit u := by
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun i _ => (sum_one_real h i fun a => (‖u i a‖ - 1) ^ 2).trans_le (amplitude_error hm hu.unit i)).trans_eq ?_
    simp; ring
  have h4 := sum_le_sum fun e (_ : e ∈ univ) => mul_le_mul_of_nonneg_left (h1 e) (h.nonneg e)
  have h5 : ∑ e, μ e * (8 * (height u e * (1 - (turn u e).re)) + 8 * ∑ i, (‖u i (e i)‖ - 1) ^ 2) =
      8 * ∑ e, μ e * (height u e * (1 - (turn u e).re)) + 8 * ∑ e, μ e * ∑ i, (‖u i (e i)‖ - 1) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  rw [h5] at h4
  have h6 := hu.deficit_le hm h hg hg1
  have h7 : 8 * (1 - lam) ≤ 8 / g * (1 - lam) := by
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [le_div_iff₀ hg]; linarith
  have h8 : 8 / g * (1 - lam) + 48 * (4 / g * (1 - lam)) = 200 / g * (1 - lam) := by ring
  linarith

/-- The products of two blocks of phases with one amplitude. -/
lemma weight_le (k : Fin 3) : ∑ e, μ e * ‖turn u e * (‖u k (e k)‖ : ℂ) - 1‖ ^ 2 ≤ 816 / g * (1 - lam) := by
  have h1 : ∀ e, ‖turn u e * (‖u k (e k)‖ : ℂ) - 1‖ ^ 2 ≤ 2 * (‖u k (e k)‖ - 1) ^ 2 + 4 * (1 - (turn u e).re) := by
    intro e
    have e1 : turn u e * (‖u k (e k)‖ : ℂ) - 1 = turn u e * ((‖u k (e k)‖ - 1 : ℝ) : ℂ) + (turn u e - 1) := by push_cast; ring
    have e2 := norm_add_le (turn u e * ((‖u k (e k)‖ - 1 : ℝ) : ℂ)) (turn u e - 1)
    rw [← e1, norm_mul, norm_turn, one_mul, Complex.norm_real, Real.norm_eq_abs] at e2
    have e3 := one_sub_re _ (norm_turn u e)
    have e4 := sq_abs (‖u k (e k)‖ - 1)
    have e5 := pow_le_pow_left₀ (norm_nonneg _) e2 2
    nlinarith [sq_nonneg (|‖u k (e k)‖ - 1| - ‖turn u e - 1‖)]
  have h2 := sum_le_sum fun e (_ : e ∈ univ) => mul_le_mul_of_nonneg_left (h1 e) (h.nonneg e)
  have h3 : ∑ e, μ e * (2 * (‖u k (e k)‖ - 1) ^ 2 + 4 * (1 - (turn u e).re)) =
      2 * ∑ e, μ e * (‖u k (e k)‖ - 1) ^ 2 + 4 * ∑ e, μ e * (1 - (turn u e).re) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  have h4 := (sum_one_real h k fun a => (‖u k a‖ - 1) ^ 2).trans_le (amplitude_error hm hu.unit k)
  have h5 := hu.turn_le hm h hg hg1
  have h6 := hu.deficit_le hm h hg hg1
  have h7 : 4 * (4 / g * (1 - lam)) + 4 * (200 / g * (1 - lam)) = 816 / g * (1 - lam) := by ring
  rw [h3] at h2
  linarith

end High

/-- Cauchy's inequality for the weight `μ`. -/
lemma weighted_cauchy (h : ∀ e, 0 ≤ μ e) (F G : Triple m → ℂ) :
    ‖∑ e, (μ e : ℂ) * (F e * G e)‖ ≤ √(∑ e, μ e * ‖F e‖ ^ 2) * √(∑ e, μ e * ‖G e‖ ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun e => √(μ e) * ‖F e‖) fun e => √(μ e) * ‖G e‖
  simp only [mul_pow, Real.sq_sqrt (h _)] at h1
  refine le_trans ((norm_sum_le _ _).trans_eq (sum_congr rfl fun e _ => ?_)) h1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h e)]
  nth_rw 1 [← Real.mul_self_sqrt (h e)]; ring

lemma pair_square (hm : 0 < m) (h : Regular g d μ) {i j : Fin 3} (hij : i ≠ j) (x y : Fin m → ℂ) :
    ∑ e, μ e * ‖x (e i) * y (e j)‖ ^ 2 ≤ d * (size x * size y) ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [sum_two_real hm μ i j fun a b => ‖x a * y b‖ ^ 2, div_le_iff₀ (by positivity)]
  have h1 : ∑ a, ∑ b, pair μ i j a b * ‖x a * y b‖ ^ 2 ≤ ∑ a, ∑ b, d * ‖x a * y b‖ ^ 2 :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h.bounded i j hij a b) (sq_nonneg _)
  refine h1.trans_eq ?_
  simp only [norm_mul, mul_pow, ← mul_sum, ← sum_mul, size_mass hm]; ring

/-- Orthogonal to `u` in every block. -/
def Orth (u v : Vect m) : Prop := ∀ i, ∑ a, conj (u i a) * v i a = 0

/-- The smallness condition used below. -/
def Tight (g d lam : ℝ) : Prop := d * (816 / g * (1 - lam)) ≤ (g / 32) ^ 2

/-- **The quadratic terms.** -/
theorem quadratic_le (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hu : High g μ u lam)
    (ht : Tight g d lam) {v : Vect m} (hv : Orth u v) :
    ‖∑ k, cubic μ (update v k (u k))‖ ≤ ((1 - g) / 2 + g / 16) * ∑ i, size (v i) ^ 2 := by
  set w : Vect m := fun i a => conj (spin u i a) * v i a with hw
  have hvw : ∀ i a, v i a = spin u i a * w i a := fun i a => by
    have : spin u i a * conj (spin u i a) = 1 := by rw [mul_comm]; exact phase_conj _
    rw [hw, ← mul_assoc, this, one_mul]
  have hsw : ∀ i, size (w i) = size (v i) := fun i => by
    simp only [size, hw, norm_mul, Complex.norm_conj, spin, norm_phase, one_mul]
  have tau := hu.tau_nonneg hm h hg hg1
  have q0 : 0 ≤ 816 / g * (1 - lam) := by positivity
  have small : 816 / g * (1 - lam) ≤ (g / 32) ^ 2 := by
    refine le_trans ?_ ht
    nlinarith
  have hmean : ∀ i, ‖(∑ a, w i a) / (m : ℂ)‖ ≤ g / 32 * size (v i) := by
    intro i
    have e1 : ∑ a, w i a = ∑ a, ((1 - ‖u i a‖ : ℝ) : ℂ) * w i a := by
      have : ∑ a, (‖u i a‖ : ℂ) * w i a = 0 := by
        rw [← hv i]
        refine sum_congr rfl fun a _ => ?_
        rw [hw, ← spin_mul u i a, map_mul, Complex.conj_ofReal, ← spin_mul u i a]
        simp only [spin_mul]; ring
      push_cast
      simp only [sub_mul, one_mul, sum_sub_distrib, this, sub_zero]
    rw [e1]
    refine (norm_mean_mul_le _ _).trans ?_
    rw [hsw]
    refine mul_le_mul_of_nonneg_right (size_le_of _ (by positivity) ?_) (size_nonneg _)
    have e2 : ∀ a, ‖((1 - ‖u i a‖ : ℝ) : ℂ)‖ ^ 2 = (‖u i a‖ - 1) ^ 2 := fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp only [e2]
    refine (amplitude_error hm hu.unit i).trans (le_trans ?_ small)
    have := hu.deficit_le hm h hg hg1
    have e3 : 816 / g * (1 - lam) = 204 * (4 / g * (1 - lam)) := by ring
    have : 0 ≤ 4 / g * (1 - lam) := by positivity
    linarith
  have hk : ∀ k, cubic μ (update v k (u k)) = cross μ (k + 1) (k + 2) (w (k + 1)) (w (k + 2)) +
      ((∑ a, w (k + 1) a) / m * ((∑ a, w (k + 2) a) / m) +
        ∑ e, (μ e : ℂ) * ((turn u e * (‖u k (e k)‖ : ℂ) - 1) * (w (k + 1) (e (k + 1)) * w (k + 2) (e (k + 2))))) := by
    intro k
    rw [← add_assoc, ← sum_mul_mul hm, ← sum_add_distrib, cubic_update]
    refine sum_congr rfl fun e _ => ?_
    have e1 : turn u e = spin u k (e k) * (spin u (k + 1) (e (k + 1)) * spin u (k + 2) (e (k + 2))) := by
      rw [turn, ← mul_prod_erase _ _ (mem_univ k), prod_others k fun i => spin u i (e i)]
    rw [hvw (k + 1), hvw (k + 2), e1]
    nth_rw 1 [← spin_mul u k (e k)]
    ring
  have hr : ∀ k, ‖(∑ a, w (k + 1) a) / (m : ℂ) * ((∑ a, w (k + 2) a) / m) +
        ∑ e, (μ e : ℂ) * ((turn u e * (‖u k (e k)‖ : ℂ) - 1) * (w (k + 1) (e (k + 1)) * w (k + 2) (e (k + 2))))‖ ≤
      g / 16 * (size (v (k + 1)) * size (v (k + 2))) := by
    intro k
    have n0 := mul_nonneg (size_nonneg (v (k + 1))) (size_nonneg (v (k + 2)))
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖(∑ a, w (k + 1) a) / (m : ℂ) * ((∑ a, w (k + 2) a) / m)‖ ≤ g / 32 * (size (v (k + 1)) * size (v (k + 2))) := by
      rw [norm_mul]
      refine (mul_le_mul (hmean _) (hmean _) (norm_nonneg _) (by have := size_nonneg (v (k + 1)); positivity)).trans ?_
      nlinarith [mul_nonneg hg.le n0]
    have a2 := weighted_cauchy h.nonneg (fun e => turn u e * (‖u k (e k)‖ : ℂ) - 1)
      fun e => w (k + 1) (e (k + 1)) * w (k + 2) (e (k + 2))
    have a3 := hu.weight_le hm h hg hg1 k
    have a4 := pair_square hm h (next_ne k) (w (k + 1)) (w (k + 2))
    rw [hsw, hsw] at a4
    have a5 : √(∑ e, μ e * ‖turn u e * (‖u k (e k)‖ : ℂ) - 1‖ ^ 2) * √(∑ e, μ e * ‖w (k + 1) (e (k + 1)) * w (k + 2) (e (k + 2))‖ ^ 2) ≤
        g / 32 * (size (v (k + 1)) * size (v (k + 2))) := by
      rw [← Real.sqrt_mul (sum_nonneg fun e _ => mul_nonneg (h.nonneg e) (sq_nonneg _))]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      refine (mul_le_mul a3 a4 (sum_nonneg fun e _ => mul_nonneg (h.nonneg e) (sq_nonneg _)) q0).trans ?_
      have := mul_le_mul_of_nonneg_right ht (sq_nonneg (size (v (k + 1)) * size (v (k + 2))))
      refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring
    linarith
  simp only [hk]
  rw [sum_add_distrib]
  refine (norm_add_le _ _).trans ?_
  have b1 := cross_sum_le hm h w
  have b2 := (norm_sum_le univ fun k => (∑ a, w (k + 1) a) / (m : ℂ) * ((∑ a, w (k + 2) a) / m) +
        ∑ e, (μ e : ℂ) * ((turn u e * (‖u k (e k)‖ : ℂ) - 1) * (w (k + 1) (e (k + 1)) * w (k + 2) (e (k + 2))))).trans
      (sum_le_sum fun k _ => hr k)
  simp only [hsw] at b1
  rw [← mul_sum, sum_turns fun k i j => size (v i) * size (v j)] at b2
  rw [Fin.sum_univ_three fun i => size (v i) ^ 2] at b1 ⊢
  have b3 : size (v 1) * size (v 2) + size (v 2) * size (v 0) + size (v 0) * size (v 1) ≤
      size (v 0) ^ 2 + size (v 1) ^ 2 + size (v 2) ^ 2 := by
    nlinarith [sq_nonneg (size (v 1) - size (v 2)), sq_nonneg (size (v 2) - size (v 0)), sq_nonneg (size (v 0) - size (v 1))]
  have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ g / 16)
  linarith

/-- The value decreases away from a point of value close to one. -/
theorem drift (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hu : High g μ u lam) (hl : 0 ≤ lam)
    (ht : Tight g d lam) {v : Vect m} (hv : Orth u v) {c : Fin 3 → ℝ} (hc : ∀ i, 0 ≤ c i) (hcv : ∀ i, c i ^ 2 + size (v i) ^ 2 = 1)
    {ε D : ℝ} (hε : 0 ≤ ε) (hlin : ∀ i, ‖cubic μ (update u i (v i))‖ ≤ ε * size (v i)) (hD : 0 ≤ D) (hDg : D ≤ g / 64)
    (hDv : D ^ 2 = ∑ i, size (v i) ^ 2) :
    ‖cubic μ (fun i a => c i * u i a + v i a)‖ ≤ lam + 3 * ε * D - g / 4 * D ^ 2 := by
  have tau := hu.tau_nonneg hm h hg hg1
  have hunit := (unit_iff hm u).mp hu.unit
  have n0 : ∀ i, 0 ≤ size (v i) := fun i => size_nonneg _
  have c1 : ∀ i, c i ≤ 1 := fun i => by nlinarith [hcv i, hc i, sq_nonneg (size (v i))]
  have t1 : 1 - lam ≤ g / 16 := by
    have h1 : 816 / g * (1 - lam) ≤ (g / 32) ^ 2 := by
      refine le_trans ?_ ht
      have : 0 ≤ 816 / g * (1 - lam) := by positivity
      nlinarith
    have h2 : 1 - lam ≤ 816 / g * (1 - lam) := by
      have : 1 ≤ 816 / g := by rw [le_div_iff₀ hg]; linarith
      nlinarith
    nlinarith
  rw [show (fun i a => (c i : ℂ) * u i a + v i a) = fun i a => (fun i => (c i : ℂ)) i * u i a + v i a from rfl, cubic_expand, hu.value]
  have e1 : ∑ k, (c k : ℂ) * cubic μ (update v k (u k)) =
      ∑ k, cubic μ (update v k (u k)) + ∑ k, ((c k - 1 : ℝ) : ℂ) * cubic μ (update v k (u k)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring
  have b1 : ‖(∏ i, (c i : ℂ)) * (lam : ℂ)‖ = lam * (c 0 * c 1 * c 2) := by
    rw [Fin.prod_univ_three, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hc 0) (hc 1)) (hc 2)) hl)]; ring
  have b2 : ‖∑ i, (c (i + 1) : ℂ) * c (i + 2) * cubic μ (update u i (v i))‖ ≤ ε * (size (v 0) + size (v 1) + size (v 2)) := by
    rw [← Fin.sum_univ_three fun i => size (v i), mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc _), abs_of_nonneg (hc _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (c1 _) (hc _) (c1 _))).trans (hlin i)
  have b3 := quadratic_le hm h hg hg1 hd hu ht hv
  have b4 : ‖∑ k, ((c k - 1 : ℝ) : ℂ) * cubic μ (update v k (u k))‖ ≤
      ∑ k, 5 / 2 * ((1 - c k) * (size (v (k + 1)) * size (v (k + 2)))) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (c1 k))]
    have h1 := cubic_le hm h.norm (update v k (u k))
    have h2 : ∏ i, size (update v k (u k) i) = size (v (k + 1)) * size (v (k + 2)) := by
      have h3 : ∀ i : Fin 3, i ≠ k → size (update v k (u k) i) = size (v i) := fun i hi => by rw [update_of_ne hi]
      have h4 := next_all k
      rw [h4.2.2.1, prod_insert (by simp [h4.1.symm, h4.2.1.symm]), prod_pair h4.2.2.2, h3 _ h4.1, h3 _ h4.2.1, update_self, hunit k, one_mul]
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (c1 k))
    linarith
  have b5 := cubic_le hm h.norm v
  rw [Fin.prod_univ_three] at b5
  rw [sum_turns fun k i j => 5 / 2 * ((1 - c k) * (size (v i) * size (v j)))] at b4
  rw [← hDv] at b3
  have key := collect_arith hl (by linarith) hε hD (hc 0) (hc 1) (hc 2) (n0 0) (n0 1) (n0 2) (hcv 0) (hcv 1) (hcv 2)
    (by rw [hDv, Fin.sum_univ_three])
  have n : ‖(∏ i, (c i : ℂ)) * (lam : ℂ) + ∑ i, (c (i + 1) : ℂ) * c (i + 2) * cubic μ (update u i (v i)) +
      ∑ k, (c k : ℂ) * cubic μ (update v k (u k)) + cubic μ v‖ ≤
      ‖(∏ i, (c i : ℂ)) * (lam : ℂ)‖ + ‖∑ i, (c (i + 1) : ℂ) * c (i + 2) * cubic μ (update u i (v i))‖ +
      (‖∑ k, cubic μ (update v k (u k))‖ + ‖∑ k, ((c k - 1 : ℝ) : ℂ) * cubic μ (update v k (u k))‖) + ‖cubic μ v‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_add₃_le).trans ?_) _)
    gcongr
    exact norm_add_le _ _
  refine n.trans ?_
  rw [b1]
  have k1 : D ^ 2 * (5 / 4 * D + 11 / 8 * D ^ 2 - lam / 2 + ((1 - g) / 2 + g / 16)) ≤ D ^ 2 * (-(g / 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
    nlinarith
  linarith

end

end Duplex.Points
