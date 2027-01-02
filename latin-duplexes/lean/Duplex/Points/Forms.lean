module

public import Duplex.Points.Quadratic

@[expose] public section

/-!
# Means, pairs and the expansion of the cubic form

`cross μ i j` is the bilinear form of `(d - 1) / m²`, where `d` is the density of the coordinates `i` and `j`. `cubic_expand` is the
expansion of the cubic form at a sum of two points.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d : ℝ}

/-! ### Sizes -/

lemma size_mass (hm : 0 < m) (v : Fin m → ℂ) : ∑ a, ‖v a‖ ^ 2 = m * size v ^ 2 := by
  rw [size_sq, mul_div_cancel₀]; exact_mod_cast hm.ne'

lemma size_le_of (v : Fin m → ℂ) {r : ℝ} (hr : 0 ≤ r) (h : (∑ a, ‖v a‖ ^ 2) / m ≤ r ^ 2) : size v ≤ r :=
  Real.sqrt_le_iff.mpr ⟨hr, h⟩

lemma size_smul (c : ℂ) (v : Fin m → ℂ) : size (fun a => c * v a) = ‖c‖ * size v := by
  simp only [size, norm_mul, mul_pow, ← mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma size_one (hm : 0 < m) : size (fun _ : Fin m => (1 : ℂ)) = 1 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [size, this]

lemma unit_iff (hm : 0 < m) (u : Vect m) : Unit u ↔ ∀ i, size (u i) = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine forall_congr' fun i => ?_
  rw [size_mass hm]
  constructor
  · intro h
    have : size (u i) ^ 2 = 1 := by field_simp at h; exact h
    nlinarith [size_nonneg (u i)]
  · intro h; rw [h]; ring

lemma size_zero_iff (hm : 0 < m) (v : Fin m → ℂ) : size v = 0 ↔ ∀ a, v a = 0 := by
  constructor
  · intro h a
    have h1 := size_mass hm v
    rw [h, zero_pow two_ne_zero, mul_zero, sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h1
    simpa using h1 a (mem_univ a)
  · intro h; simp [size, h]

lemma mean_mul_le (x y : Fin m → ℂ) : (∑ a, ‖x a‖ * ‖y a‖) / m ≤ size x * size y := by
  rw [size, size, ← Real.sqrt_mul (by positivity), div_mul_div_comm, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul_self (Nat.cast_nonneg m), Real.sqrt_mul (by positivity)]
  exact div_le_div_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Nat.cast_nonneg m)

lemma norm_mean_mul_le (x y : Fin m → ℂ) : ‖(∑ a, x a * y a) / (m : ℂ)‖ ≤ size x * size y := by
  refine le_trans ?_ (mean_mul_le x y)
  rw [norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans_eq ?_) (Nat.cast_nonneg m)
  exact sum_congr rfl fun a _ => norm_mul _ _

/-! ### Means of functions of one or two coordinates -/

lemma sum_fiber {A : Type*} [AddCommMonoid A] (i : Fin 3) (F : Triple m → A) : ∑ a, ∑ e : Triple m with e i = a, F e = ∑ e, F e :=
  sum_fiberwise univ (fun e : Triple m => e i) F

lemma sum_one (h : Regular g d μ) (i : Fin 3) (F : Fin m → ℂ) : ∑ e, (μ e : ℂ) * F (e i) = (∑ a, F a) / m := by
  rw [← sum_fiberwise univ (fun e : Triple m => e i), sum_div]
  refine sum_congr rfl fun a _ => ?_
  have h1 : ∑ e : Triple m with e i = a, (μ e : ℂ) = 1 / m := by rw [← Complex.ofReal_sum, h.uniform]; push_cast; rfl
  rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], ← sum_mul, h1]; ring

lemma sum_one_real (h : Regular g d μ) (i : Fin 3) (F : Fin m → ℝ) : ∑ e, μ e * F (e i) = (∑ a, F a) / m := by
  have := sum_one h i fun a => (F a : ℂ)
  apply Complex.ofReal_injective
  push_cast; exact this

lemma sum_two (hm : 0 < m) (μ : Triple m → ℝ) (i j : Fin 3) (F : Fin m → Fin m → ℂ) :
    ∑ e, (μ e : ℂ) * F (e i) (e j) = (∑ a, ∑ b, (pair μ i j a b : ℂ) * F a b) / (m : ℂ) ^ 2 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [eq_div_iff (pow_ne_zero 2 hm'), ← Fintype.sum_prod_type' (f := fun a b => (pair μ i j a b : ℂ) * F a b),
    ← sum_fiberwise univ (fun e : Triple m => (e i, e j)), sum_mul]
  refine sum_congr rfl fun p _ => ?_
  have h1 : ((pair μ i j p.1 p.2 : ℝ) : ℂ) = (m : ℂ) ^ 2 * ∑ e : Triple m with (e i, e j) = p, (μ e : ℂ) := by
    rw [pair]; push_cast
    congr 1
  rw [h1, sum_congr rfl fun e he => by
    rw [show F (e i) (e j) = F p.1 p.2 by rw [← (mem_filter.mp he).2]], ← sum_mul]
  ring

lemma sum_two_real (hm : 0 < m) (μ : Triple m → ℝ) (i j : Fin 3) (F : Fin m → Fin m → ℝ) :
    ∑ e, μ e * F (e i) (e j) = (∑ a, ∑ b, pair μ i j a b * F a b) / (m : ℝ) ^ 2 := by
  have := sum_two hm μ i j fun a b => (F a b : ℂ)
  apply Complex.ofReal_injective
  push_cast; exact this

lemma pair_symm (μ : Triple m → ℝ) (i j : Fin 3) (a b : Fin m) : pair μ i j a b = pair μ j i b a := by
  simp only [pair, and_comm]

lemma pair_nonneg (h : Regular g d μ) (i j : Fin 3) (a b : Fin m) : 0 ≤ pair μ i j a b :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => h.nonneg _)

lemma total (hm : 0 < m) (h : Regular g d μ) : ∑ e, μ e = 1 := by
  have := sum_one_real h 0 fun _ => 1
  simpa [hm.ne'] using this

/-! ### The form of a pair -/

def cross (μ : Triple m → ℝ) (i j : Fin 3) (x y : Fin m → ℂ) : ℂ :=
  (∑ a, ∑ b, ((pair μ i j a b - 1 : ℝ) : ℂ) * (x a * y b)) / (m : ℂ) ^ 2

lemma cross_symm (μ : Triple m → ℝ) (i j : Fin 3) (x y : Fin m → ℂ) : cross μ i j x y = cross μ j i y x := by
  rw [cross, cross, sum_comm]
  congr 1
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [pair_symm]; ring

/-- The mean of a product of functions of two coordinates. -/
lemma sum_mul_mul (hm : 0 < m) (μ : Triple m → ℝ) (i j : Fin 3) (x y : Fin m → ℂ) :
    ∑ e, (μ e : ℂ) * (x (e i) * y (e j)) = cross μ i j x y + (∑ a, x a) / m * ((∑ a, y a) / m) := by
  rw [sum_two hm μ i j fun a b => x a * y b, cross, div_mul_div_comm, ← sq, ← add_div, sum_mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ => by push_cast; ring

lemma cross_le (hm : 0 < m) (h : Regular g d μ) {i j : Fin 3} (hij : i ≠ j) (x y : Fin m → ℂ) :
    ‖cross μ i j x y‖ ≤ 0.51 * (size x * size y) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : ‖∑ a, ∑ b, ((pair μ i j a b - 1 : ℝ) : ℂ) * (x a * y b)‖ ≤
      √(∑ p : Fin m × Fin m, |pair μ i j p.1 p.2 - 1| ^ 2) * √(∑ p : Fin m × Fin m, (‖x p.1‖ * ‖y p.2‖) ^ 2) := by
    rw [← Fintype.sum_prod_type' (f := fun a b => ((pair μ i j a b - 1 : ℝ) : ℂ) * (x a * y b))]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h2 : √(∑ p : Fin m × Fin m, |pair μ i j p.1 p.2 - 1| ^ 2) ≤ 0.51 * m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [Fintype.sum_prod_type, mul_pow]
    simp only [sq_abs]; exact h.close i j hij
  have h3 : √(∑ p : Fin m × Fin m, (‖x p.1‖ * ‖y p.2‖) ^ 2) = m * (size x * size y) := by
    have : ∑ p : Fin m × Fin m, (‖x p.1‖ * ‖y p.2‖) ^ 2 = (m * (size x * size y)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [mul_pow, ← mul_sum, ← sum_mul, size_mass hm]; ring
    rw [this, Real.sqrt_sq (mul_nonneg hm'.le (mul_nonneg (size_nonneg _) (size_nonneg _)))]
  rw [cross, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  rw [h3] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by have := size_nonneg x; have := size_nonneg y; positivity)).trans_eq ?_)
  ring

/-- The real matrix of the densities. -/
def flat (μ : Triple m → ℝ) : Matrix (Coord m) (Coord m) ℝ :=
  Matrix.of fun v w => if v.1 = w.1 then 0 else (pair μ v.1 w.1 v.2 w.2 - 1) / m

lemma base_eq (μ : Triple m → ℝ) : base μ = (flat μ).map fun r => (r : ℂ) := by
  ext v w
  simp only [base, flat, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma flat_symm (μ : Triple m → ℝ) : (flat μ).IsSymm := by
  ext v w
  simp only [flat, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := w.1), pair_symm μ w.1]

lemma flat_form (h : Regular g d μ) (y : Coord m → ℝ) : |bil (flat μ) y y| ≤ (1 - g) * ∑ v, y v ^ 2 := by
  have h1 := h.gap fun i a => y (i, a)
  rw [Fintype.sum_prod_type]
  refine le_of_eq_of_le ?_ h1
  congr 1
  rw [bil, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  rw [sum_comm]
  rw [sum_congr rfl fun a (_ : a ∈ univ) => Fintype.sum_prod_type _, sum_comm]
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) (fun j hj => ?_) fun j hj => ?_
  · have : i = j := by simpa [eq_comm] using hj
    subst this
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by simp [flat]
  · have : i ≠ j := (ne_of_mem_erase hj).symm
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp [flat, this]

/-- The three pair forms together, with the spectral gap. -/
theorem cross_sum_le (hm : 0 < m) (h : Regular g d μ) (v : Vect m) :
    ‖∑ k, cross μ (k + 1) (k + 2) (v (k + 1)) (v (k + 2))‖ ≤ (1 - g) / 2 * ∑ i, size (v i) ^ 2 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := form_le (flat_symm μ) (flat_form h) fun p : Coord m => v p.1 p.2
  have e1 : Pairs.mass (fun p : Coord m => v p.1 p.2) = m * ∑ i, size (v i) ^ 2 := by
    rw [Pairs.mass, Fintype.sum_prod_type, mul_sum]; exact sum_congr rfl fun i _ => size_mass hm _
  have S : ∀ i j, ∑ a, ∑ b, (flat μ (i, a) (j, b) : ℂ) * (v i a * v j b) = if i = j then 0 else m * cross μ i j (v i) (v j) := by
    intro i j
    split_ifs with hij
    · exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by simp [flat, hij]
    · rw [cross, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hmc), sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [flat, Matrix.of_apply, if_neg hij]
      push_cast; field_simp
  have e2 : ∑ p : Coord m, ∑ q : Coord m, (flat μ p q : ℂ) * (v p.1 p.2 * v q.1 q.2) =
      2 * m * ∑ k, cross μ (k + 1) (k + 2) (v (k + 1)) (v (k + 2)) := by
    have : ∑ p : Coord m, ∑ q : Coord m, (flat μ p q : ℂ) * (v p.1 p.2 * v q.1 q.2) =
        ∑ i, ∑ j, ∑ a, ∑ b, (flat μ (i, a) (j, b) : ℂ) * (v i a * v j b) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
    rw [this]
    simp only [S, Fin.sum_univ_three]
    have a1 : (0 : Fin 3) + 1 = 1 := rfl
    have a2 : (0 : Fin 3) + 2 = 2 := rfl
    have a3 : (1 : Fin 3) + 1 = 2 := rfl
    have a4 : (1 : Fin 3) + 2 = 0 := rfl
    have a5 : (2 : Fin 3) + 1 = 0 := rfl
    have a6 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [a1, a2, a3, a4, a5, a6]
    rw [cross_symm μ 1 0, cross_symm μ 2 1, cross_symm μ 0 2]
    simp only [show ((0 : Fin 3) = 1) = False by simp, show ((0 : Fin 3) = 2) = False by simp, show ((1 : Fin 3) = 0) = False by simp,
      show ((1 : Fin 3) = 2) = False by simp, show ((2 : Fin 3) = 0) = False by simp, show ((2 : Fin 3) = 1) = False by simp,
      if_true, if_false]
    ring
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two] at h1
  refine le_of_mul_le_mul_left (h1.trans_eq ?_) (show (0 : ℝ) < 2 * m by positivity)
  ring

/-! ### The cubic form -/

lemma cubic_rotate (μ : Triple m → ℝ) (z : Fin 3 → ℂ) (u : Vect m) :
    cubic μ (fun i a => z i * u i a) = (∏ i, z i) * cubic μ u := by
  rw [cubic, cubic, mul_sum]
  exact sum_congr rfl fun e _ => by rw [prod_mul_distrib]; ring

/-- The cubic form at the point `c u + v`. -/
theorem cubic_expand (μ : Triple m → ℝ) (c : Fin 3 → ℂ) (u v : Vect m) :
    cubic μ (fun i a => c i * u i a + v i a) = (∏ i, c i) * cubic μ u +
      ∑ i, c (i + 1) * c (i + 2) * cubic μ (update u i (v i)) + ∑ k, c k * cubic μ (update v k (u k)) + cubic μ v := by
  have a1 : (0 : Fin 3) + 1 = 1 := rfl
  have a2 : (0 : Fin 3) + 2 = 2 := rfl
  have a3 : (1 : Fin 3) + 1 = 2 := rfl
  have a4 : (1 : Fin 3) + 2 = 0 := rfl
  have a5 : (2 : Fin 3) + 1 = 0 := rfl
  have a6 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [cubic, Fin.sum_univ_three, Fin.prod_univ_three, a1, a2, a3, a4, a5, a6, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp [update]
  ring

lemma cubic_update (μ : Triple m → ℝ) (k : Fin 3) (v : Vect m) (x : Fin m → ℂ) :
    cubic μ (update v k x) = ∑ e, (μ e : ℂ) * (x (e k) * (v (k + 1) (e (k + 1)) * v (k + 2) (e (k + 2)))) := by
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ k), prod_others, update_self, update_of_ne, update_of_ne]
  all_goals revert k; decide

end

end Duplex.Points
