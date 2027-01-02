module

public import Duplex.Points.Matrix

@[expose] public section

/-!
# The amplitudes at a stationary point

They are at most two, and the sum of `|a² - 1|` over the letters is at most a constant times `d m (1 - lam)`.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam : ℝ} {u : Vect m}

/-- The sum over the triples with one fixed coordinate. -/
lemma sum_fixed (hm : 0 < m) (μ : Triple m → ℝ) (i j : Fin 3) (x : Fin m) (F : Fin m → ℝ) :
    m * ∑ e : Triple m with e i = x, μ e * F (e j) = (∑ b, pair μ i j x b * F b) / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := sum_two_real hm μ i j fun a b => if a = x then F b else 0
  have h2 : ∑ a, ∑ b, pair μ i j a b * (if a = x then F b else 0) = ∑ b, pair μ i j x b * F b := by
    rw [sum_eq_single x (fun a _ ha => sum_eq_zero fun b _ => by rw [if_neg ha, mul_zero]) (by simp)]
    simp
  have h3 : ∑ e : Triple m with e i = x, μ e * F (e j) = ∑ e, μ e * (if e i = x then F (e j) else 0) := by
    rw [sum_filter]; exact sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [h3, h1, h2]; field_simp

lemma sum_fixed_one (hm : 0 < m) (h : Regular g d μ) (i : Fin 3) (x : Fin m) : m * ∑ e : Triple m with e i = x, μ e = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [h.uniform]; field_simp

/-- The amplitude at a stationary point, as a mean with a fixed letter. -/
lemma amplitude_eq (hs : Duplex.Stationary μ u lam) (i : Fin 3) (x : Fin m) :
    lam * ‖u i x‖ = m * ∑ e : Triple m with e i = x, μ e * ((turn u e).re * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖)) := by
  have h1 := congrArg (fun z => phase (u i x) * z) (hs.2.2 i x)
  have h2 : phase (u i x) * ((lam : ℂ) * conj (u i x)) = ((lam * ‖u i x‖ : ℝ) : ℂ) := by
    push_cast; rw [← phase_mul_conj]; ring
  have h3 : phase (u i x) * ((m : ℂ) * ∑ e : Triple m with e i = x, (μ e : ℂ) * ∏ j ∈ univ.erase i, u j (e j)) =
      m * ∑ e : Triple m with e i = x, ((μ e * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖) : ℝ) : ℂ) * turn u e := by
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun e he => ?_
    rw [prod_others i fun j => u j (e j), turn, ← mul_prod_erase _ _ (mem_univ i), prod_others i fun j => spin u j (e j), (mem_filter.mp he).2]
    push_cast
    nth_rw 1 [← spin_mul u (i + 1), ← spin_mul u (i + 2)]
    simp only [spin]; ring
  rw [h2, h3] at h1
  have h4 := congrArg Complex.re h1
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at h4
  rw [← h4]
  congr 1
  exact sum_congr rfl fun e _ => by rw [Complex.re_ofReal_mul]; ring

section
variable (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hs : Duplex.Stationary μ u lam) (hu : High g μ u lam)
  (ht : Tight g d lam)
include hm h hg hg1 hd hs hu ht

/-- **The amplitudes are at most two.** -/
theorem amplitude_le (i : Fin 3) (x : Fin m) : ‖u i x‖ ≤ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have tau := hu.tau_nonneg hm h hg hg1
  have X : 816 / g * (d * (1 - lam)) ≤ 1 / 1024 := by
    have e : 816 / g * (d * (1 - lam)) = d * (816 / g * (1 - lam)) := by ring
    rw [e]; refine ht.trans ?_; nlinarith
  have X1 : 1 - lam ≤ 1 / 1024 := by
    have h1 : 1 - lam ≤ d * (1 - lam) := le_mul_of_one_le_left tau hd
    have h2 : d * (1 - lam) ≤ 816 / g * (d * (1 - lam)) := le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ hg]; linarith)
    linarith
  -- the square mean of one factor
  have sq : ∀ j, i ≠ j → m * ∑ e : Triple m with e i = x, μ e * ‖u j (e j)‖ ^ 2 ≤ 3 / 2 := by
    intro j hij
    have h1 : ∀ b, ‖u j b‖ ^ 2 ≤ 5 / 4 + 5 * (‖u j b‖ - 1) ^ 2 := fun b => by nlinarith [sq_nonneg (4 * ‖u j b‖ - 5)]
    have h2 : m * ∑ e : Triple m with e i = x, μ e * ‖u j (e j)‖ ^ 2 ≤
        5 / 4 * (m * ∑ e : Triple m with e i = x, μ e) + 5 * (m * ∑ e : Triple m with e i = x, μ e * (‖u j (e j)‖ - 1) ^ 2) := by
      have : ∑ e : Triple m with e i = x, μ e * ‖u j (e j)‖ ^ 2 ≤ ∑ e : Triple m with e i = x, (5 / 4 * μ e + 5 * (μ e * (‖u j (e j)‖ - 1) ^ 2)) :=
        sum_le_sum fun e _ => by nlinarith [mul_le_mul_of_nonneg_left (h1 (e j)) (h.nonneg e)]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
      nlinarith
    rw [sum_fixed_one hm h, sum_fixed hm μ i j x fun b => (‖u j b‖ - 1) ^ 2] at h2
    have h3 : (∑ b, pair μ i j x b * (‖u j b‖ - 1) ^ 2) / m ≤ d * (2 * deficit u) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (amplitude_error hm hu.unit j) (by linarith))
      rw [← mul_div_assoc, mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h.bounded i j hij x b) (sq_nonneg _)) hm'.le
    have h4 := mul_le_mul_of_nonneg_left (hu.deficit_le hm h hg hg1) (by linarith : 0 ≤ d)
    have h5 : d * (4 / g * (1 - lam)) = 1 / 204 * (816 / g * (d * (1 - lam))) := by ring
    linarith
  have h1 : lam * ‖u i x‖ ≤ 3 / 2 := by
    rw [amplitude_eq hs]
    have n : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 := by decide
    have a1 := sq (i + 1) (n i).1
    have a2 := sq (i + 2) (n i).2
    have a3 : ∑ e : Triple m with e i = x, μ e * ((turn u e).re * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖)) ≤
        ∑ e : Triple m with e i = x, (1 / 2 * (μ e * ‖u (i + 1) (e (i + 1))‖ ^ 2) + 1 / 2 * (μ e * ‖u (i + 2) (e (i + 2))‖ ^ 2)) := by
      refine sum_le_sum fun e _ => ?_
      have b1 : (turn u e).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm_turn u e)
      have b2 : (turn u e).re * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖) ≤ ‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖ :=
        mul_le_of_le_one_left (by positivity) b1
      have b3 : (turn u e).re * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖) ≤
          1 / 2 * ‖u (i + 1) (e (i + 1))‖ ^ 2 + 1 / 2 * ‖u (i + 2) (e (i + 2))‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u (i + 1) (e (i + 1))‖ - ‖u (i + 2) (e (i + 2))‖)]
      have := mul_le_mul_of_nonneg_left b3 (h.nonneg e)
      linarith
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at a3
    nlinarith
  nlinarith [norm_nonneg (u i x)]

/-- The deviation of the amplitudes, one family. -/
def dev (u : Vect m) (v : Coord m) : ℝ := ‖u v.1 v.2‖ - 1

/-- The part of the deviation which is not given by the matrix of the densities. -/
def rest (μ : Triple m → ℝ) (u : Vect m) (v : Coord m) : ℝ := dev u v - ∑ w, flat μ v w * dev u w

omit hg hg1 hd hu ht in
lemma rest_eq (i : Fin 3) (x : Fin m) : rest μ u (i, x) = (mean u (i + 1) - 1) + (mean u (i + 2) - 1) + (1 - lam) * ‖u i x‖ +
    m * ∑ e : Triple m with e i = x, μ e * (dev u (i + 1, e (i + 1)) * dev u (i + 2, e (i + 2))) -
    m * ∑ e : Triple m with e i = x, μ e * ((1 - (turn u e).re) * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have n : i ≠ i + 1 ∧ i ≠ i + 2 := by revert i; decide
  have a := amplitude_eq hs i x
  have one := sum_fixed_one hm h i x
  have p : ∀ j, i ≠ j → ∑ b, flat μ (i, x) (j, b) * dev u (j, b) = m * ∑ e : Triple m with e i = x, μ e * dev u (j, e j) - (mean u j - 1) := by
    intro j hij
    rw [sum_fixed hm μ i j x fun b => dev u (j, b)]
    have h1 : mean u j - 1 = (∑ b, dev u (j, b)) / m := by
      simp only [dev, sum_sub_distrib, mean]; simp; field_simp
    rw [h1, ← sub_div, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun b _ => ?_
    simp only [flat, Matrix.of_apply, if_neg hij]; ring
  have q : ∑ w, flat μ (i, x) w * dev u w = ∑ b, flat μ (i, x) (i + 1, b) * dev u (i + 1, b) + ∑ b, flat μ (i, x) (i + 2, b) * dev u (i + 2, b) := by
    rw [Fintype.sum_prod_type, sum_three i]; simp [flat]
  have s : ∑ e : Triple m with e i = x, μ e * ((turn u e).re * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖)) =
      ∑ e : Triple m with e i = x, μ e + ∑ e : Triple m with e i = x, μ e * dev u (i + 1, e (i + 1)) +
        ∑ e : Triple m with e i = x, μ e * dev u (i + 2, e (i + 2)) +
        ∑ e : Triple m with e i = x, μ e * (dev u (i + 1, e (i + 1)) * dev u (i + 2, e (i + 2))) -
        ∑ e : Triple m with e i = x, μ e * ((1 - (turn u e).re) * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp only [dev]; ring
  rw [s] at a
  rw [rest, q, p _ n.1, p _ n.2]
  have e : dev u (i, x) = ‖u i x‖ - 1 := rfl
  rw [e]
  linear_combination a + one

/-- The rest is small in mean. -/
lemma rest_sum : ∑ v, |rest μ u v| ≤ 2451 / g * (m * (1 - lam)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have tau := hu.tau_nonneg hm h hg hg1
  have cs := centred_size hm hu.unit
  have hD := hu.deficit_le hm h hg hg1
  have b1 : ∀ j, mean u j ≤ 1 := fun j => by nlinarith [cs j, mean_nonneg u j, sq_nonneg (size (centred u j))]
  have b2 : ∀ j, |mean u j - 1| ≤ deficit u := fun j => by
    have h2 : 1 - mean u j ^ 2 ≤ deficit u := by
      rw [deficit_eq]
      exact single_le_sum (f := fun i => 1 - mean u i ^ 2) (fun j _ => by nlinarith [cs j, sq_nonneg (size (centred u j))]) (mem_univ j)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (b1 j))]
    nlinarith [mean_nonneg u j, b1 j]
  have two := amplitude_le hm h hg hg1 hd hs hu ht
  have re0 : ∀ e, 0 ≤ 1 - (turn u e).re := fun e => by
    have := (Complex.re_le_norm (turn u e)).trans_eq (norm_turn u e); linarith
  have key : ∀ i, ∑ x, |rest μ u (i, x)| ≤ 817 / g * (m * (1 - lam)) := by
    intro i
    have a1 : ∀ x, |rest μ u (i, x)| ≤ 2 * deficit u + (1 - lam) * ‖u i x‖ +
        m * ∑ e : Triple m with e i = x, μ e * (1 / 2 * dev u (i + 1, e (i + 1)) ^ 2 + 1 / 2 * dev u (i + 2, e (i + 2)) ^ 2) +
        m * ∑ e : Triple m with e i = x, μ e * (4 * (1 - (turn u e).re)) := by
      intro x
      rw [rest_eq hm h hs]
      have c1 : |m * ∑ e : Triple m with e i = x, μ e * (dev u (i + 1, e (i + 1)) * dev u (i + 2, e (i + 2)))| ≤
          m * ∑ e : Triple m with e i = x, μ e * (1 / 2 * dev u (i + 1, e (i + 1)) ^ 2 + 1 / 2 * dev u (i + 2, e (i + 2)) ^ 2) := by
        rw [abs_mul, abs_of_pos hm']
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)) hm'.le
        rw [abs_mul, abs_of_nonneg (h.nonneg e)]
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (h.nonneg e)
        · nlinarith [sq_nonneg (dev u (i + 1, e (i + 1)) + dev u (i + 2, e (i + 2)))]
        · nlinarith [sq_nonneg (dev u (i + 1, e (i + 1)) - dev u (i + 2, e (i + 2)))]
      have c2 : |m * ∑ e : Triple m with e i = x, μ e * ((1 - (turn u e).re) * (‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖))| ≤
          m * ∑ e : Triple m with e i = x, μ e * (4 * (1 - (turn u e).re)) := by
        rw [abs_of_nonneg (mul_nonneg hm'.le (sum_nonneg fun e _ => mul_nonneg (h.nonneg e) (mul_nonneg (re0 e) (by positivity))))]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg e)) hm'.le
        have : ‖u (i + 1) (e (i + 1))‖ * ‖u (i + 2) (e (i + 2))‖ ≤ 2 * 2 :=
          mul_le_mul (two _ _) (two _ _) (norm_nonneg _) (by norm_num)
        nlinarith [re0 e]
      have c3 : 0 ≤ (1 - lam) * ‖u i x‖ := by positivity
      have d1 := abs_le.mp (b2 (i + 1)); have d2 := abs_le.mp (b2 (i + 2))
      have d3 := abs_le.mp c1; have d4 := abs_le.mp c2
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2]
    refine (sum_le_sum fun x _ => a1 x).trans ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [sum_fiber i fun e => μ e * (1 / 2 * dev u (i + 1, e (i + 1)) ^ 2 + 1 / 2 * dev u (i + 2, e (i + 2)) ^ 2),
      sum_fiber i fun e => μ e * (4 * (1 - (turn u e).re)), sum_norm hm]
    have e1 : ∑ e, μ e * (1 / 2 * dev u (i + 1, e (i + 1)) ^ 2 + 1 / 2 * dev u (i + 2, e (i + 2)) ^ 2) ≤ 2 * deficit u := by
      have f1 := (sum_one_real h (i + 1) fun a => (‖u (i + 1) a‖ - 1) ^ 2).trans_le (amplitude_error hm hu.unit (i + 1))
      have f2 := (sum_one_real h (i + 2) fun a => (‖u (i + 2) a‖ - 1) ^ 2).trans_le (amplitude_error hm hu.unit (i + 2))
      have f3 : ∑ e, μ e * (1 / 2 * dev u (i + 1, e (i + 1)) ^ 2 + 1 / 2 * dev u (i + 2, e (i + 2)) ^ 2) =
          1 / 2 * ∑ e, μ e * (‖u (i + 1) (e (i + 1))‖ - 1) ^ 2 + 1 / 2 * ∑ e, μ e * (‖u (i + 2) (e (i + 2))‖ - 1) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun e _ => by simp only [dev]; ring
      linarith
    have e2 : ∑ e, μ e * (4 * (1 - (turn u e).re)) ≤ 800 / g * (1 - lam) := by
      have f1 := hu.turn_le hm h hg hg1
      have f2 : ∑ e, μ e * (4 * (1 - (turn u e).re)) = 4 * ∑ e, μ e * (1 - (turn u e).re) := by
        rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
      have f3 : 800 / g * (1 - lam) = 4 * (200 / g * (1 - lam)) := by ring
      linarith
    have e3 : (1 - lam) * (m * mean u i) ≤ 1 / g * (m * (1 - lam)) := by
      have f1 : (1 - lam) * (m * mean u i) ≤ m * (1 - lam) := by
        have := mul_le_mul_of_nonneg_left (b1 i) (mul_nonneg tau hm'.le); linarith
      exact f1.trans (le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ hg]; linarith))
    have e4 : ∑ _x : Fin m, 2 * deficit u = m * (2 * deficit u) := by simp
    have g1 := mul_le_mul_of_nonneg_left e1 hm'.le
    have g2 := mul_le_mul_of_nonneg_left e2 hm'.le
    have g3 := mul_le_mul_of_nonneg_left hD hm'.le
    have e5 : 817 / g * (m * (1 - lam)) = 4 * (m * (4 / g * (1 - lam))) + 1 / g * (m * (1 - lam)) + m * (800 / g * (1 - lam)) := by ring
    have e6 : ∑ _x : Fin m, deficit u = m * deficit u := by simp
    simp only [e6]
    linarith
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => key i).trans_eq ?_
  simp; ring

omit hm hg hg1 hs hu ht in
lemma flat_entry (v w : Coord m) : |flat μ v w| ≤ d / m := by
  simp only [flat, Matrix.of_apply]
  split_ifs with hvw
  · rw [abs_zero]; positivity
  · rw [abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (Nat.cast_nonneg m)
    · linarith [pair_nonneg h v.1 w.1 v.2 w.2]
    · linarith [h.bounded v.1 w.1 hvw v.2 w.2]

/-- **The sum of the deviations.** -/
theorem dev_sum : ∑ v, |dev u v| ≤ 9804 / g ^ 2 * (d * (m * (1 - lam))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have tau := hu.tau_nonneg hm h hg hg1
  set X := 2451 / g * (m * (1 - lam)) with hX
  have X0 : 0 ≤ X := by positivity
  have hR : ∑ v, |rest μ u v| ≤ X := rest_sum hm h hg hg1 hd hs hu ht
  set p : Coord m → ℝ := fun v => ∑ w, flat μ v w * dev u w with hp
  set q : Coord m → ℝ := fun v => ∑ w, flat μ v w * rest μ u w with hq
  have split : ∀ v, dev u v = rest μ u v + p v := fun v => by rw [rest, hp]; ring
  have hpq : ∀ v, p v = q v + ∑ w, flat μ v w * p w := by
    intro v
    rw [hq, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by rw [split w]; ring
  have qle : ∀ v, |q v| ≤ d / m * X := by
    intro v
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hR (by positivity)))
    rw [mul_sum]
    exact sum_le_sum fun w _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (flat_entry h hd v w) (abs_nonneg _)
  have cardσ : (Fintype.card (Coord m) : ℝ) = 3 * m := by simp [Fintype.card_prod]
  have hqs : ∑ v, q v ^ 2 ≤ 3 * m * (d / m * X) ^ 2 := by
    have : ∀ v ∈ univ, q v ^ 2 ≤ (d / m * X) ^ 2 := fun v _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (qle v) 2
    refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, cardσ]
  have hps : g ^ 2 * ∑ v, p v ^ 2 ≤ ∑ v, q v ^ 2 := by
    have e1 : ∑ v, p v ^ 2 = ∑ v, p v * q v + bil (flat μ) p p := by
      rw [bil, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      have : ∑ w, flat μ v w * (p v * p w) = p v * ∑ w, flat μ v w * p w := by
        rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
      rw [this, ← mul_add, ← hpq, sq]
    have e2 := (abs_le.mp (flat_form h p)).2
    have e3 : 2 * g * ∑ v, p v * q v ≤ g ^ 2 * ∑ v, p v ^ 2 + ∑ v, q v ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun v _ => by nlinarith [sq_nonneg (g * p v - q v)]
    have e4 : g * ∑ v, p v ^ 2 ≤ ∑ v, p v * q v := by linarith
    have e5 := mul_le_mul_of_nonneg_left e4 (by linarith : 0 ≤ 2 * g)
    nlinarith
  have hpa : ∑ v, |p v| ≤ 3 * d * X / g := by
    have e1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Coord m))) (f := fun v => |p v|)
    simp only [sq_abs, card_univ] at e1
    rw [cardσ] at e1
    have e2 : g ^ 2 * (∑ v, |p v|) ^ 2 ≤ (3 * d * X) ^ 2 := by
      calc g ^ 2 * (∑ v, |p v|) ^ 2 ≤ g ^ 2 * (3 * m * ∑ v, p v ^ 2) := by gcongr
        _ = 3 * m * (g ^ 2 * ∑ v, p v ^ 2) := by ring
        _ ≤ 3 * m * (3 * m * (d / m * X) ^ 2) := mul_le_mul_of_nonneg_left (hps.trans hqs) (by positivity)
        _ = (3 * d * X) ^ 2 := by field_simp
    rw [← mul_pow] at e2
    have e3 := abs_le_of_sq_le_sq e2 (by positivity)
    have e4 := (le_abs_self _).trans e3
    rw [le_div_iff₀ hg]; linarith
  have tri : ∑ v, |dev u v| ≤ ∑ v, |rest μ u v| + ∑ v, |p v| := by
    rw [← sum_add_distrib]; exact sum_le_sum fun v _ => by rw [split v]; exact abs_add_le _ _
  have e1 : X ≤ d * X / g := by
    rw [le_div_iff₀ hg]
    have : X * g ≤ X * 1 := mul_le_mul_of_nonneg_left hg1 X0
    have : 1 * X ≤ d * X := mul_le_mul_of_nonneg_right hd X0
    linarith
  have e2 : 9804 / g ^ 2 * (d * (m * (1 - lam))) = d * X / g + 3 * d * X / g := by rw [hX]; field_simp; ring
  rw [e2]; linarith

/-- **The sum of the drops.** -/
theorem drop_sum : ∑ v, drop (amps (letter u)) v ≤ 29412 / g ^ 2 * (d * (m * (1 - lam))) := by
  have h1 := dev_sum hm h hg hg1 hd hs hu ht
  have h2 : ∑ v, drop (amps (letter u)) v ≤ 3 * ∑ v, |dev u v| := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have a := amplitude_le hm h hg hg1 hd hs hu ht v.1 v.2
    have e : drop (amps (letter u)) v = |dev u v| * (‖u v.1 v.2‖ + 1) := by
      have e1 : ‖u v.1 v.2‖ ^ 2 - 1 = (‖u v.1 v.2‖ - 1) * (‖u v.1 v.2‖ + 1) := by ring
      change |‖u v.1 v.2‖ ^ 2 - 1| = |‖u v.1 v.2‖ - 1| * _
      rw [e1, abs_mul, abs_of_pos (by positivity : 0 < ‖u v.1 v.2‖ + 1)]
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have e : 29412 / g ^ 2 * (d * (m * (1 - lam))) = 3 * (9804 / g ^ 2 * (d * (m * (1 - lam)))) := by ring
  rw [e]; linarith

end

end

end Duplex.Points
