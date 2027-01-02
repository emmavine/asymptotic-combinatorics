module

public import Duplex.Points.Nets

@[expose] public section

/-!
# The matrix of the pairs at a stationary point

It is close to the matrix of the densities, hence keeps a part of the spectral gap. The amplitudes are at most two.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words NearTransversals
open Duplex.Pairs (mass Small mass_nonneg dot_le)
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam : ℝ} {u : Vect m}

/-! ### Norms of matrices -/

section
variable {σ : Type} [Fintype σ]

lemma mass_add_le (x y : σ → ℂ) : mass (fun v => x v + y v) ≤ (√(mass x) + √(mass y)) ^ 2 := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun v => ‖x v‖) fun v => ‖y v‖
  have h2 : mass (fun v => x v + y v) ≤ mass x + 2 * ∑ v, ‖x v‖ * ‖y v‖ + mass y := by
    rw [mass, mass, mass, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq ?_
    ring
  have h3 := Real.sq_sqrt (mass_nonneg x)
  have h4 := Real.sq_sqrt (mass_nonneg y)
  have h5 : ∑ v, ‖x v‖ * ‖y v‖ ≤ √(mass x) * √(mass y) := h1
  nlinarith

lemma mass_mulVec_le (R : Matrix σ σ ℂ) (x : σ → ℂ) : mass (R.mulVec x) ≤ Pairs.energy R * mass x := by
  rw [Pairs.energy, sum_mul, mass]
  refine sum_le_sum fun v _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (dot_le (R v) x) 2
  rw [mul_pow, Real.sq_sqrt (mass_nonneg _), Real.sq_sqrt (mass_nonneg _)] at h1
  exact h1

lemma small_add {A R : Matrix σ σ ℂ} {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hA : Small a A) (hR : Pairs.energy R ≤ r ^ 2) :
    Small (a + r) (A + R) := by
  intro x
  have h1 : mass ((A + R).mulVec x) ≤ (√(mass (A.mulVec x)) + √(mass (R.mulVec x))) ^ 2 := by
    rw [Matrix.add_mulVec]; exact mass_add_le _ _
  have n := mass_nonneg x
  have h2 : √(mass (A.mulVec x)) ≤ a * √(mass x) := by
    refine (Real.sqrt_le_sqrt (hA x)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  have h3 : √(mass (R.mulVec x)) ≤ r * √(mass x) := by
    refine (Real.sqrt_le_sqrt ((mass_mulVec_le R x).trans (mul_le_mul_of_nonneg_right hR n))).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]
  refine h1.trans ((pow_le_pow_left₀ (by positivity) (add_le_add h2 h3) 2).trans_eq ?_)
  rw [← add_mul, mul_pow, Real.sq_sqrt n]

lemma energy_add_le (A R : Matrix σ σ ℂ) : Pairs.energy (A + R) ≤ 2 * Pairs.energy A + 2 * Pairs.energy R := by
  simp only [Pairs.energy, mass, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A v w) (R v w)) 2
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (‖A v w‖ - ‖R v w‖)]
end

/-! ### The entries -/

/-- The letters as one family. -/
def letter (u : Vect m) : Point m := fun v => u v.1 v.2

/-- The entry of the pair without the coordinate `i`, times `m`. -/
def entry (μ : Triple m → ℝ) (u : Vect m) (lam : ℝ) (i : Fin 3) (y z : Fin m) : ℂ :=
  (m : ℂ) ^ 2 * ∑ x, (μ (put i x y z) : ℂ) * (turn u (put i x y z) * (‖u i x‖ : ℂ)) -
    ((lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) : ℝ) : ℂ)

lemma phase_mul_conj (z : ℂ) : phase z * conj z = (‖z‖ : ℂ) := by
  have := congrArg conj (conj_phase_mul z)
  simpa using this

lemma entry_eq (i : Fin 3) (y z : Fin m) :
    phase (u (i + 1) y) * phase (u (i + 2) z) * pairRem (table μ) (letter u) lam i (y, z) = entry μ u lam i y z := by
  have e1 : ∀ x, phase (u (i + 1) y) * phase (u (i + 2) z) * u i x = turn u (put i x y z) * (‖u i x‖ : ℂ) := by
    intro x
    rw [turn, ← mul_prod_erase _ _ (mem_univ i), prod_others i fun j => spin u j (put i x y z j), put_first, put_second, put_third]
    conv_lhs => rw [← phase_mul (u i x)]
    simp only [spin]; ring
  rw [pairRem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, entry]
  congr 1
  · rw [fiber, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← e1, NearTransversals.wheel, raw_table, letter]
    push_cast; ring
  · rw [pairAxis]
    simp only [letter]
    push_cast
    rw [← phase_mul_conj (u (i + 1) y), ← phase_mul_conj (u (i + 2) z)]; ring

lemma pair_put (μ : Triple m → ℝ) (i : Fin 3) (y z : Fin m) : (m : ℝ) ^ 2 * ∑ x, μ (put i x y z) = pair μ (i + 1) (i + 2) y z := by
  have e : ∑ v : Triple m with v (i + 1) = y ∧ v (i + 2) = z, μ v = ∑ x, μ (put i x y z) := by
    rw [sum_filter, box_sum_last i, sum_eq_single y (fun y' _ hy => ?_) (by simp), sum_eq_single z (fun z' _ hz => ?_) (by simp)]
    · simp
    · exact sum_eq_zero fun x _ => by rw [put_second, put_third, if_neg fun h => hz h.2]
    · exact sum_eq_zero fun z' _ => sum_eq_zero fun x _ => by rw [put_second, put_third, if_neg fun h => hy h.1]
  rw [pair, e]

lemma entry_le (h : Regular g d μ) (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hu : ∀ i a, ‖u i a‖ ≤ 2) (i : Fin 3) (y z : Fin m) :
    ‖entry μ u lam i y z‖ ≤ 2 * d + 4 := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : ‖∑ x, (μ (put i x y z) : ℂ) * (turn u (put i x y z) * (‖u i x‖ : ℂ))‖ ≤ (∑ x, μ (put i x y z)) * 2 := by
      rw [sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_mul, norm_turn, one_mul, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]
      exact mul_le_mul_of_nonneg_left (hu i x) (h.nonneg _)
    have h2 := h.bounded _ _ (next_ne i) y z
    rw [← pair_put] at h2
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ))
    linarith
  · have a := norm_nonneg (u (i + 1) y)
    have b := norm_nonneg (u (i + 2) z)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ‖u (i + 1) y‖ * ‖u (i + 2) z‖ ≤ 2 * 2 := mul_le_mul (hu _ _) (hu _ _) b (by norm_num)
    nlinarith [mul_nonneg a b]

/-- The square distance to the densities, for one pair of blocks. -/
lemma entry_distance (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hu : High g μ u lam) (hl : 0 ≤ lam)
    (i : Fin 3) : ∑ y, ∑ z, ‖entry μ u lam i y z - ((pair μ (i + 1) (i + 2) y z - 1 : ℝ) : ℂ)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * (1666 / g * (d * (1 - lam))) := by
  have tau := hu.tau_nonneg hm h hg hg1
  set f : Triple m → ℂ := fun e => turn u e * (‖u i (e i)‖ : ℂ) - 1 with hf
  have e1 : ∀ y z, entry μ u lam i y z - ((pair μ (i + 1) (i + 2) y z - 1 : ℝ) : ℂ) =
      (m : ℂ) ^ 2 * ∑ x, (μ (put i x y z) : ℂ) * f (put i x y z) - ((lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1 : ℝ) : ℂ) := by
    intro y z
    simp only [hf, put_first, mul_sub, mul_one, sum_sub_distrib]
    rw [← pair_put, entry]; push_cast; ring
  have b1 : ∀ y z, ‖(m : ℂ) ^ 2 * ∑ x, (μ (put i x y z) : ℂ) * f (put i x y z)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * d * ∑ x, μ (put i x y z) * ‖f (put i x y z)‖ ^ 2 := by
    intro y z
    have h1 : ‖∑ x, (μ (put i x y z) : ℂ) * f (put i x y z)‖ ≤ ∑ x, √(μ (put i x y z)) * (√(μ (put i x y z)) * ‖f (put i x y z)‖) := by
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.nonneg _), ← mul_assoc, Real.mul_self_sqrt (h.nonneg _)]
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq univ _ _)
    simp only [mul_pow, Real.sq_sqrt (h.nonneg _)] at h2
    have h3 := h.bounded _ _ (next_ne i) y z
    rw [← pair_put] at h3
    have n : 0 ≤ ∑ x, μ (put i x y z) * ‖f (put i x y z)‖ ^ 2 := sum_nonneg fun x _ => mul_nonneg (h.nonneg _) (sq_nonneg _)
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((m : ℝ) ^ 2) ^ 2 * ((∑ x, μ (put i x y z)) * ∑ x, μ (put i x y z) * ‖f (put i x y z)‖ ^ 2) := by gcongr
      _ = (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 * ∑ x, μ (put i x y z)) * ∑ x, μ (put i x y z) * ‖f (put i x y z)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b2 : ∑ y, ∑ z, ∑ x, μ (put i x y z) * ‖f (put i x y z)‖ ^ 2 ≤ 816 / g * (1 - lam) := by
    rw [← box_sum_last i fun e => μ e * ‖f e‖ ^ 2]; exact hu.weight_le hm h hg hg1 i
  have b3 : ∑ y, ∑ z, (lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1) ^ 2 ≤ (m : ℝ) ^ 2 * (17 / g * (1 - lam)) := by
    have s : ∑ y, ∑ z, (lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1) ^ 2 =
        (m : ℝ) ^ 2 * ((1 - lam) ^ 2 + 2 * lam * (1 - mean u (i + 1) * mean u (i + 2))) := by
      have e : ∀ y z, (lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1) ^ 2 =
          lam ^ 2 * (‖u (i + 1) y‖ ^ 2 * ‖u (i + 2) z‖ ^ 2) - 2 * lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) + 1 := fun y z => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hu.unit _, sum_norm hm]
      simp; ring
    rw [s]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hs := centred_size hm hu.unit
    have b : ∀ j, mean u j ≤ 1 ∧ 1 - mean u j ≤ deficit u := fun j => by
      have h1 : mean u j ≤ 1 := by nlinarith [hs j, mean_nonneg u j, sq_nonneg (size (centred u j))]
      have h2 : 1 - mean u j ^ 2 ≤ deficit u := by
        rw [deficit_eq]
        exact single_le_sum (f := fun i => 1 - mean u i ^ 2) (fun j _ => by nlinarith [hs j, sq_nonneg (size (centred u j))]) (mem_univ j)
      exact ⟨h1, by nlinarith [mean_nonneg u j]⟩
    obtain ⟨p1, p2⟩ := b (i + 1)
    obtain ⟨q1, q2⟩ := b (i + 2)
    have h3 : 0 ≤ 1 - mean u (i + 1) * mean u (i + 2) := by nlinarith [mean_nonneg u (i + 1), mean_nonneg u (i + 2)]
    have h4 : 1 - mean u (i + 1) * mean u (i + 2) ≤ 2 * deficit u := by nlinarith
    have h5 := hu.deficit_le hm h hg hg1
    have h6 : 1 - lam ≤ 1 / g * (1 - lam) := le_mul_of_one_le_left tau (by rw [le_div_iff₀ hg]; linarith)
    have h7 : 17 / g * (1 - lam) = 1 / g * (1 - lam) + 4 * (4 / g * (1 - lam)) := by ring
    nlinarith
  have b4 : ∑ y, ∑ z, ‖entry μ u lam i y z - ((pair μ (i + 1) (i + 2) y z - 1 : ℝ) : ℂ)‖ ^ 2 ≤
      2 * ((m : ℝ) ^ 2 * d * ∑ y, ∑ z, ∑ x, μ (put i x y z) * ‖f (put i x y z)‖ ^ 2) +
        2 * ∑ y, ∑ z, (lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1) ^ 2 := by
    simp only [mul_sum (s := univ) (a := (2 : ℝ)), mul_sum (s := univ) (a := (m : ℝ) ^ 2 * d), ← sum_add_distrib]
    refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    rw [e1]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((m : ℂ) ^ 2 * ∑ x, (μ (put i x y z) : ℂ) * f (put i x y z))
      ((lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1 : ℝ) : ℂ)) 2
    have h2 := b1 y z
    have h3 : ‖((lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1 : ℝ) : ℂ)‖ ^ 2 = (lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← mul_sum, ← mul_sum]
    nlinarith [sq_nonneg (‖(m : ℂ) ^ 2 * ∑ x, (μ (put i x y z) : ℂ) * f (put i x y z)‖ - ‖((lam * (‖u (i + 1) y‖ * ‖u (i + 2) z‖) - 1 : ℝ) : ℂ)‖)]
  have b5 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ (m : ℝ) ^ 2 * d)
  have b6 : (m : ℝ) ^ 2 * (17 / g * (1 - lam)) ≤ (m : ℝ) ^ 2 * (17 / g * (d * (1 - lam))) := by
    gcongr; exact le_mul_of_one_le_left tau hd
  refine b4.trans ?_
  have e : (m : ℝ) ^ 2 * (1666 / g * (d * (1 - lam))) = 2 * ((m : ℝ) ^ 2 * d * (816 / g * (1 - lam))) + 2 * ((m : ℝ) ^ 2 * (17 / g * (d * (1 - lam)))) := by ring
  linarith

/-! ### The matrix -/

lemma matrix_same (p : Fin 3) (y z : Fin m) : pairMatrix (table μ) (letter u) lam (p, y) (p, z) = 0 := by
  simp [pairMatrix, rem_same]

lemma matrix_next (p : Fin 3) (y z : Fin m) : pairMatrix (table μ) (letter u) lam (p, y) (p + 1, z) = entry μ u lam (p + 2) y z / m := by
  have := entry_eq (μ := μ) (u := u) (lam := lam) (p + 2) y z
  rw [turn21, turn22] at this
  rw [← this, pairMatrix, Matrix.of_apply, rem_next]; rfl

lemma matrix_last (p : Fin 3) (y z : Fin m) : pairMatrix (table μ) (letter u) lam (p, y) (p + 2, z) = entry μ u lam (p + 1) z y / m := by
  have := entry_eq (μ := μ) (u := u) (lam := lam) (p + 1) z y
  rw [turn11, turn12] at this
  rw [← this, pairMatrix, Matrix.of_apply, rem_last]
  simp only [letter]; ring

lemma base_next (p : Fin 3) (y z : Fin m) : base μ (p, y) (p + 1, z) = ((pair μ (p + 2 + 1) (p + 2 + 2) y z - 1 : ℝ) : ℂ) / m := by
  have : p ≠ p + 1 := by revert p; decide
  rw [turn21, turn22]
  simp [base, this]

lemma base_last (p : Fin 3) (y z : Fin m) : base μ (p, y) (p + 2, z) = ((pair μ (p + 1 + 1) (p + 1 + 2) z y - 1 : ℝ) : ℂ) / m := by
  have : p ≠ p + 2 := by revert p; decide
  rw [turn11, turn12, pair_symm]
  simp [base, this]

/-- The energy of a matrix without diagonal blocks. -/
lemma energy_blocks {B : Matrix (Coord m) (Coord m) ℂ} {X : ℝ} (h0 : ∀ p y z, B (p, y) (p, z) = 0)
    (h1 : ∀ p, ∑ y, ∑ z, ‖B (p, y) (p + 1, z)‖ ^ 2 ≤ X) (h2 : ∀ p, ∑ y, ∑ z, ‖B (p, y) (p + 2, z)‖ ^ 2 ≤ X) :
    Pairs.energy B ≤ 6 * X := by
  have key : ∀ p, ∑ y, mass (B (p, y)) ≤ 2 * X := by
    intro p
    have e : ∀ y, mass (B (p, y)) = ∑ z, ‖B (p, y) (p + 1, z)‖ ^ 2 + ∑ z, ‖B (p, y) (p + 2, z)‖ ^ 2 := by
      intro y
      rw [mass, Fintype.sum_prod_type, sum_three p]
      simp [h0]
    simp only [e, sum_add_distrib]
    linarith [h1 p, h2 p]
  rw [Pairs.energy, Fintype.sum_prod_type]
  refine (sum_le_sum fun p _ => key p).trans_eq ?_
  simp; ring

lemma base_energy (hm : 0 < m) (h : Regular g d μ) : Pairs.energy (base μ) ≤ 8 / 5 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have k : ∀ i : Fin 3, ∑ y, ∑ z, ‖((pair μ (i + 1) (i + 2) y z - 1 : ℝ) : ℂ) / m‖ ^ 2 ≤ 0.51 ^ 2 := by
    intro i
    simp only [norm_div, Complex.norm_real, Complex.norm_natCast, div_pow, Real.norm_eq_abs, sq_abs, ← sum_div]
    rw [div_le_iff₀ (by positivity)]
    exact h.close _ _ (next_ne i)
  refine (energy_blocks (X := 0.51 ^ 2) (fun p y z => by simp [base]) (fun p => ?_) fun p => ?_).trans (by norm_num)
  · simp only [base_next]; exact k (p + 2)
  · simp only [base_last]; rw [sum_comm]; exact k (p + 1)

theorem distance_energy (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hu : High g μ u lam) (hl : 0 ≤ lam) :
    Pairs.energy (pairMatrix (table μ) (letter u) lam - base μ) ≤ 9996 / g * (d * (1 - lam)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have k : ∀ i, ∑ y, ∑ z, ‖entry μ u lam i y z / (m : ℂ) - ((pair μ (i + 1) (i + 2) y z - 1 : ℝ) : ℂ) / m‖ ^ 2 ≤
      1666 / g * (d * (1 - lam)) := by
    intro i
    simp only [← sub_div, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact entry_distance hm h hg hg1 hd hu hl i
  refine (energy_blocks (X := 1666 / g * (d * (1 - lam))) (fun p y z => ?_) (fun p => ?_) fun p => ?_).trans_eq (by ring)
  · rw [Matrix.sub_apply, matrix_same]; simp [base]
  · simp only [Matrix.sub_apply, base_next, matrix_next]; exact k (p + 2)
  · simp only [Matrix.sub_apply, base_last, matrix_last]; rw [sum_comm]; exact k (p + 1)

lemma matrix_entry_le (h : Regular g d μ) (hd : 1 ≤ d) (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hu : ∀ i a, ‖u i a‖ ≤ 2) (v w : Coord m) :
    ‖pairMatrix (table μ) (letter u) lam v w‖ ≤ 6 * d / m := by
  obtain ⟨p, y⟩ := v
  obtain ⟨q, z⟩ := w
  have k : ∀ i y z, ‖entry μ u lam i y z / (m : ℂ)‖ ≤ 6 * d / m := fun i y z => by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((entry_le h hl hl1 hu i y z).trans (by linarith)) (Nat.cast_nonneg m)
  rcases turns q p with rfl | rfl | rfl
  · rw [matrix_same, norm_zero]; positivity
  · rw [matrix_next]; exact k _ _ _
  · rw [matrix_last]; exact k _ _ _

end

end Duplex.Points
