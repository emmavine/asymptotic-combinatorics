module

public import Duplex.Points.Local
public import Duplex.Signs.Points

@[expose] public section

/-!
# Distances modulo phases, and the decrease in terms of distances

A point `w` is written `z (c u + v)` in each block, with `v` orthogonal to `u`. The size of `v` is comparable to the distance
of `w` to the phases of `u`.
-/

namespace Duplex.Points
open Finset Function Duplex.Signs Duplex.Gains Duplex.Words
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {μ : Triple m → ℝ} {g d lam : ℝ} {u w : Vect m}

/-! ### Distances -/

lemma gapSq_eq (z : Fin 3 → ℂ) (u v : Vect m) : gapSq z u v = ∑ i, size (fun a => u i a - z i * v i a) ^ 2 := by
  rw [gapSq, sum_div]; exact sum_congr rfl fun i _ => (size_sq _).symm

lemma gapSq_nonneg (z : Fin 3 → ℂ) (u v : Vect m) : 0 ≤ gapSq z u v := by rw [gapSq_eq]; positivity

lemma unit_mul_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by rw [Complex.mul_conj', h]; simp

lemma gapSq_left {z : Fin 3 → ℂ} (hz : Phases z) (t : Fin 3 → ℂ) (w u : Vect m) :
    gapSq t (fun i a => z i * w i a) u = gapSq (fun i => conj (z i) * t i) w u := by
  rw [gapSq, gapSq]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  have : z i * w i a - t i * u i a = z i * (w i a - conj (z i) * t i * u i a) := by
    linear_combination (t i * u i a) * unit_mul_conj (hz i)
  rw [this, norm_mul, hz i, one_mul]

lemma gapSq_right (y t : Fin 3 → ℂ) (w u : Vect m) :
    gapSq t w (fun i a => y i * u i a) = gapSq (fun i => t i * y i) w u := by
  simp only [gapSq, mul_assoc]

lemma gapSq_swap {t : Fin 3 → ℂ} (ht : Phases t) (w u : Vect m) : gapSq t w u = gapSq (fun i => conj (t i)) u w := by
  rw [gapSq, gapSq]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  have : w i a - t i * u i a = -t i * (u i a - conj (t i) * w i a) := by
    linear_combination (-(w i a)) * unit_mul_conj (ht i)
  rw [this, norm_mul, norm_neg, ht i, one_mul]

lemma gapSq_triangle (x y u : Vect m) : gapSq 1 x u ≤ 2 * gapSq 1 x y + 2 * gapSq 1 y u := by
  simp only [gapSq, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun a _ => ?_) (Nat.cast_nonneg m)
  simp only [Pi.one_apply, one_mul]
  have h1 := norm_add_le (x i a - y i a) (y i a - u i a)
  rw [sub_add_sub_cancel] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x i a - y i a‖ - ‖y i a - u i a‖)]

lemma phases_conj {z : Fin 3 → ℂ} (h : Phases z) : Phases fun i => conj (z i) := fun i => by rw [Complex.norm_conj, h i]

lemma phases_mul {z y : Fin 3 → ℂ} (h : Phases z) (h' : Phases y) : Phases fun i => z i * y i := fun i => by
  rw [norm_mul, h i, h' i, one_mul]

lemma phases_one : Phases 1 := fun i => by simp

lemma phases_prod {z : Fin 3 → ℂ} (h : Phases z) : ‖∏ i, z i‖ = 1 := by
  rw [norm_prod]; exact prod_eq_one fun i _ => h i

lemma unit_rotate {z : Fin 3 → ℂ} (hz : Phases z) (hu : Unit u) : Unit fun i a => z i * u i a := fun i => by
  simp only [norm_mul, hz i, one_mul]; exact hu i

lemma norm_rotate {z : Fin 3 → ℂ} (hz : Phases z) (u : Vect m) : ‖cubic μ fun i a => z i * u i a‖ = ‖cubic μ u‖ := by
  rw [cubic_rotate, norm_mul, phases_prod hz, one_mul]

/-- The deficit changes little between neighbours. -/
lemma deficit_near (hm : 0 < m) (hu : Unit u) (hw : Unit w) : deficit w ≤ 2 * gapSq 1 w u + 4 * deficit u := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have key : ∀ i, 1 - mean w i ^ 2 ≤ 2 * ((∑ a, ‖w i a - (1 : Fin 3 → ℂ) i * u i a‖ ^ 2) / m) + 4 * (1 - mean u i ^ 2) := by
    intro i
    have e : ∀ {x : Vect m}, Unit x → ∑ a, (‖x i a‖ - 1) ^ 2 = m * (2 - 2 * mean x i) := fun {x} hx => by
      have : ∀ a, (‖x i a‖ - 1) ^ 2 = ‖x i a‖ ^ 2 - 2 * ‖x i a‖ + 1 := fun a => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_norm hm, hx i]
      simp; ring
    have b1 : mean u i ≤ 1 := by nlinarith [centred_size hm hu i, mean_nonneg u i, sq_nonneg (size (centred u i))]
    have h1 : ∑ a, (‖w i a‖ - 1) ^ 2 ≤ 2 * ∑ a, ‖w i a - (1 : Fin 3 → ℂ) i * u i a‖ ^ 2 + 2 * ∑ a, (‖u i a‖ - 1) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [Pi.one_apply, one_mul]
      have h2 := abs_norm_sub_norm_le (w i a) (u i a)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      nlinarith [sq_nonneg ((‖w i a‖ - ‖u i a‖) - (‖u i a‖ - 1))]
    rw [e hw, e hu] at h1
    have h4 : 2 - 2 * mean w i ≤ 2 * ((∑ a, ‖w i a - (1 : Fin 3 → ℂ) i * u i a‖ ^ 2) / m) + 2 * (2 - 2 * mean u i) := by
      rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hm']; linarith
    nlinarith [mean_nonneg u i, sq_nonneg (1 - mean w i)]
  rw [deficit_eq, deficit_eq, gapSq, sum_div, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => key i

/-! ### The decomposition of a block -/

lemma size_sub_sq (hm : 0 < m) {x y : Fin m → ℂ} (hx : size x = 1) (hy : size y = 1) (t : ℂ) :
    size (fun a => x a - t * y a) ^ 2 = 1 + ‖t‖ ^ 2 - 2 * (conj t * ((∑ a, conj (y a) * x a) / m)).re := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : ∀ a, ‖x a - t * y a‖ ^ 2 = ‖x a‖ ^ 2 + ‖t‖ ^ 2 * ‖y a‖ ^ 2 - 2 * (conj t * (conj (y a) * x a)).re := by
    intro a
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul, map_mul]
    simp only [Complex.normSq_eq_norm_sq]
    congr 3; ring
  have e2 : (conj t * ((∑ a, conj (y a) * x a) / (m : ℂ))).re = (∑ a, (conj t * (conj (y a) * x a)).re) / m := by
    rw [← mul_div_assoc, mul_sum, ← Complex.re_sum, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  rw [size_sq, e2]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, size_mass hm, hx, hy]
  field_simp

lemma split_block (hm : 0 < m) {x y : Fin m → ℂ} (hx : size x = 1) (hy : size y = 1) :
    ∃ (z : ℂ) (c : ℝ) (v : Fin m → ℂ), ‖z‖ = 1 ∧ 0 ≤ c ∧ ∑ a, conj (y a) * v a = 0 ∧ c ^ 2 + size v ^ 2 = 1 ∧
      (∀ a, x a = z * (c * y a + v a)) ∧ (∀ t : ℂ, ‖t‖ = 1 → size v ^ 2 ≤ size (fun a => x a - t * y a) ^ 2) ∧
      size (fun a => x a - z * y a) ^ 2 ≤ 2 * size v ^ 2 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set p : ℂ := (∑ a, conj (y a) * x a) / m with hp
  set z := phase p with hz
  have z1 : ‖z‖ = 1 := norm_phase p
  have zz := unit_mul_conj z1
  have hpz : conj z * p = (‖p‖ : ℂ) := by
    conv_lhs => rw [← phase_mul p]
    rw [← mul_assoc, phase_conj, one_mul]
  set v : Fin m → ℂ := fun a => conj z * x a - ‖p‖ * y a with hv
  have hxv : ∀ a, x a = z * (‖p‖ * y a + v a) := fun a => by
    rw [hv]; linear_combination (-(x a)) * zz
  have hyy : ∑ a, conj (y a) * y a = m := by
    have h1 := size_mass hm y
    rw [hy] at h1
    simp only [Complex.conj_mul']
    exact_mod_cast h1.trans (by ring)
  have orth : ∑ a, conj (y a) * v a = 0 := by
    have e1 : ∑ a, conj (y a) * v a = conj z * (m * p) - ‖p‖ * m := by
      have e2 : (m : ℂ) * p = ∑ a, conj (y a) * x a := by rw [hp, mul_div_cancel₀ _ hm']
      rw [e2, ← hyy, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by rw [hv]; ring
    rw [e1]; linear_combination (m : ℂ) * hpz
  have sv : size v ^ 2 = 1 - ‖p‖ ^ 2 := by
    have e1 : size v = size fun a => x a - (z * ‖p‖) * y a := by
      have : (fun a => x a - (z * ‖p‖) * y a) = fun a => z * v a := by funext a; rw [hxv a]; ring
      rw [this, size_smul, z1, one_mul]
    rw [e1, size_sub_sq hm hx hy, ← hp, map_mul, Complex.conj_ofReal]
    have : conj z * (‖p‖ : ℂ) * p = ((‖p‖ * ‖p‖ : ℝ) : ℂ) := by push_cast; linear_combination (‖p‖ : ℂ) * hpz
    rw [this, Complex.ofReal_re, norm_mul, z1, Complex.norm_real, norm_norm]; ring
  have p1 : ‖p‖ ≤ 1 := by nlinarith [sq_nonneg (size v), norm_nonneg p]
  refine ⟨z, ‖p‖, v, z1, norm_nonneg p, orth, by rw [sv]; ring, hxv, fun t ht => ?_, ?_⟩
  · rw [size_sub_sq hm hx hy, ← hp, sv, ht]
    have := Complex.re_le_norm (conj t * p)
    rw [norm_mul, Complex.norm_conj, ht, one_mul] at this
    nlinarith [norm_nonneg p]
  · rw [size_sub_sq hm hx hy, ← hp, hpz, Complex.ofReal_re, z1, sv]
    nlinarith [norm_nonneg p]

/-! ### The decrease -/

/-- The linear terms at `u` are at most `ε`. -/
def Flat1 (μ : Triple m → ℝ) (u : Vect m) (ε : ℝ) : Prop :=
  ∀ i (h : Fin m → ℂ), ∑ a, conj (u i a) * h a = 0 → ‖cubic μ (update u i h)‖ ≤ ε * size h

/-- **The value decreases with the distance modulo phases.** -/
theorem rigid (hm : 0 < m) (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1) (hd : 1 ≤ d) (hu : High g μ u lam) (hl : 0 ≤ lam)
    (ht : Tight g d lam) {ε : ℝ} (hε : 0 ≤ ε) (hf : Flat1 μ u ε) (hw : Unit w) {t : Fin 3 → ℂ} (hp : Phases t)
    (hn : gapSq t w u ≤ (g / 64) ^ 2) :
    ∃ z D, Phases z ∧ 0 ≤ D ∧ gapSq z w u ≤ 2 * D ^ 2 ∧ ‖cubic μ w‖ ≤ lam + 3 * ε * D - g / 4 * D ^ 2 := by
  have hu' := (unit_iff hm u).mp hu.unit
  have hw' := (unit_iff hm w).mp hw
  choose z c v h1 h2 h3 h4 h5 h6 h7 using fun i => split_block hm (hw' i) (hu' i)
  have s0 : 0 ≤ ∑ i, size (v i) ^ 2 := by positivity
  have hD : √(∑ i, size (v i) ^ 2) ^ 2 = ∑ i, size (v i) ^ 2 := Real.sq_sqrt s0
  refine ⟨z, √(∑ i, size (v i) ^ 2), h1, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [hD, gapSq_eq, mul_sum]; exact sum_le_sum fun i _ => h7 i
  · have e : w = fun i a => z i * (fun i a => (c i : ℂ) * u i a + v i a) i a := by funext i a; exact h5 i a
    rw [e, norm_rotate h1]
    refine drift hm h hg hg1 hd hu hl ht h3 h2 h4 hε (fun i => hf i _ (h3 i)) (Real.sqrt_nonneg _) ?_ hD
    refine Real.sqrt_le_iff.mpr ⟨by positivity, le_trans ?_ hn⟩
    rw [gapSq_eq]; exact sum_le_sum fun i _ => h6 i (t i) (hp i)

lemma stationary_value (hm : 0 < m) (hs : Duplex.Stationary μ u lam) : cubic μ u = (lam : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := Signs.test_equation hs 0 (u 0)
  rw [update_eq_self] at h1
  have h2 : ∑ a, u 0 a * conj (u 0 a) = m := by
    simp only [Complex.mul_conj']
    exact_mod_cast hs.1 0
  rw [h2, mul_comm] at h1
  exact (mul_left_cancel₀ hm' h1).symm

lemma stationary_flat (hm : 0 < m) (hs : Duplex.Stationary μ u lam) : Flat1 μ u 0 := by
  intro i h ho
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := Signs.test_equation hs i h
  have h2 : ∑ a, h a * conj (u i a) = 0 := by rw [← ho]; exact sum_congr rfl fun a _ => mul_comm _ _
  rw [h2, mul_zero, eq_comm, mul_eq_zero, or_iff_right hm'] at h1
  rw [h1]; simp

end

end Duplex.Points
