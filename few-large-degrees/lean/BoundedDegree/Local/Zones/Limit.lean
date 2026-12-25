module

public import BoundedDegree.Local.CentralPlan
public import BoundedDegree.Local.ZeroFree.Basic

@[expose] public section

/-!
# The homogeneous site factor away from the two zones (Lemma XVII.4 of the article)
-/

namespace BoundedDegree.Local.Zones

open Finset Complex MeasureTheory BoundedDegree.Local Filter
open scoped Real Classical Topology

noncomputable section

/-- The Fourier coefficient of `exp (c (z - 1))`. -/
lemma int_exp_coeff (c : ℂ) (a : ℕ) :
    ∫ φ, cexp (c * (circ φ - 1)) * (circ φ)⁻¹ ^ a ∂arc = 2 * π * (cexp (-c) * c ^ a / a.factorial) := by
  have mono : ∀ n : ℕ, ∫ φ, circ φ ^ n * (circ φ)⁻¹ ^ a ∂arc = if n = a then 2 * (π:ℂ) else 0 := by
    intro n
    set m : ℤ := (n:ℤ) - a with hm
    have e : ∀ φ : ℝ, circ φ ^ n * (circ φ)⁻¹ ^ a = cexp (((m:ℂ) * I) * φ) := by
      intro φ
      unfold circ
      rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add, hm]
      congr 1
      push_cast; ring
    simp only [e]
    unfold arc
    rw [← intervalIntegral.integral_of_le (by positivity)]
    split_ifs with h
    · have m0 : m = 0 := by omega
      simp [m0]
    · have m0 : (m:ℂ) * I ≠ 0 := by
        refine mul_ne_zero ?_ I_ne_zero
        exact_mod_cast (show m ≠ 0 by omega)
      rw [integral_exp_mul_complex m0]
      have p : cexp ((m:ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
        rw [show (m:ℂ) * I * ((2 * π : ℝ) : ℂ) = (m:ℂ) * (2 * π * I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [p, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
  set F : ℕ → ℝ → ℂ := fun n φ => c ^ n / n.factorial * (circ φ ^ n * (circ φ)⁻¹ ^ a) with hF
  have nF : ∀ n φ, ‖F n φ‖ = ‖c‖ ^ n / n.factorial := by
    intro n φ
    simp only [hF, norm_mul, norm_div, norm_pow, norm_inv, norm_circ, Complex.norm_natCast,
      inv_one, one_pow, mul_one]
  have cF : ∀ n, Continuous (F n) := fun n =>
    continuous_const.mul ((continuous_circ.pow n).mul ((continuous_circ.inv₀ circ_ne_zero).pow a))
  have iF : ∀ n, Integrable (F n) arc := fun n =>
    Integrable.of_bound (cF n).aestronglyMeasurable _ (Eventually.of_forall fun φ => (nF n φ).le)
  have sF : Summable fun n => ∫ φ, ‖F n φ‖ ∂arc := by
    simp only [nF, integral_const, smul_eq_mul]
    exact (Real.summable_pow_div_factorial ‖c‖).mul_left _
  have hs := hasSum_integral_of_summable_integral_norm iF sF
  have tot : ∀ φ, ∑' n, F n φ = cexp (c * circ φ) * (circ φ)⁻¹ ^ a := by
    intro φ
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [← tsum_mul_right]
    exact tsum_congr fun n => by simp only [hF, mul_pow]; ring
  have val : ∀ n, ∫ φ, F n φ ∂arc = if n = a then 2 * π * (c ^ a / a.factorial) else 0 := by
    intro n
    simp only [hF]
    rw [integral_const_mul, mono n]
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  have key : ∫ φ, cexp (c * circ φ) * (circ φ)⁻¹ ^ a ∂arc = 2 * π * (c ^ a / a.factorial) := by
    rw [← integral_congr_ae (Eventually.of_forall tot)]
    refine hs.unique ?_
    simp only [val]
    exact hasSum_ite_eq a _
  have split : ∀ φ, cexp (c * (circ φ - 1)) * (circ φ)⁻¹ ^ a
      = cexp (-c) * (cexp (c * circ φ) * (circ φ)⁻¹ ^ a) := by
    intro φ
    rw [show c * (circ φ - 1) = -c + c * circ φ by ring, Complex.exp_add, mul_assoc]
  simp only [split]
  rw [integral_const_mul, key]
  ring

/-- `N_j(x) = ∫ (q + p z)^j z^{-a} e^{x ξ}`. -/
def Nj (j a : ℕ) (x : ℝ) : ℂ :=
  ∫ φ, denom (a / j) (circ φ) ^ j * (circ φ)⁻¹ ^ a * cexp (x * xi (a / j) j (circ φ)) ∂arc

/-- The limit of `N_j(x)`. -/
def Ninf (a : ℕ) (x : ℝ) : ℂ :=
  ∫ φ, cexp ((a + x * √a : ℝ) * (circ φ - 1)) * (circ φ)⁻¹ ^ a ∂arc

/-- `ξ(z) ≈ √a (z - 1)` on the unit circle. -/
lemma xi_close {j a : ℕ} (ha : 1 ≤ a) (hj : 4 * a ≤ j) {z : ℂ} (nz : ‖z‖ = 1) :
    ‖xi (a / j) j z - (√a : ℝ) * (z - 1)‖ ≤ 12 * a ^ 2 / j := by
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  set p : ℝ := a / j with hp
  have p0 : 0 ≤ p := by positivity
  have p4 : p ≤ 1 / 4 := by
    rw [hp, div_le_iff₀ j0]
    have : (4:ℝ) * a ≤ j := by exact_mod_cast hj
    linarith
  have z1 : ‖z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [nz, norm_one]; norm_num)
  set u : ℂ := p * (z - 1) with hu
  have nu : ‖u‖ ≤ 2 * p := by
    rw [hu, norm_mul, Complex.norm_of_nonneg p0, mul_comm]
    exact mul_le_mul_of_nonneg_right z1 p0
  have de : denom p z = 1 + u := by unfold denom; rw [hu]; push_cast; ring
  have dn : 1 / 2 ≤ ‖denom p z‖ := by
    have := norm_sub_norm_le (1:ℂ) (-u)
    rw [norm_neg, norm_one, sub_neg_eq_add, ← de] at this
    linarith
  have d0 : denom p z ≠ 0 := by
    intro c; rw [c, norm_zero] at dn; norm_num at dn
  set e2 : ℂ := xi p j z - (√a : ℝ) * (z - 1) with he2
  have sg : √(j * p * (1 - p)) = √a * √(1 - p) := by
    rw [show (j:ℝ) * p = a by rw [hp]; field_simp, Real.sqrt_mul (Nat.cast_nonneg _)]
  have id : e2 = (√a : ℝ) * (z - 1) * (((√(1 - p) : ℝ) - 1) - u) / denom p z := by
    rw [eq_div_iff d0, he2]
    unfold xi
    rw [sg, sub_mul, div_mul_cancel₀ _ d0, de]
    push_cast; ring
  have sq : |√(1 - p) - 1| ≤ p := by
    have h1 : √(1 - p) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have h2 : 1 - p ≤ √(1 - p) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    rw [abs_le]; constructor <;> linarith
  have nb : ‖(((√(1 - p) : ℝ) : ℂ) - 1) - u‖ ≤ 3 * p := by
    refine (norm_sub_le _ _).trans ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have sa : √(a:ℝ) ≤ a := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]; nlinarith
  rw [id, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (by linarith)]
  have h := mul_le_mul (mul_le_mul sa z1 (norm_nonneg _) (Nat.cast_nonneg _)) nb (norm_nonneg _)
    (by positivity)
  refine h.trans ?_
  have p1 : (0:ℝ) ≤ 12 * a ^ 2 / j := by positivity
  have e3 : (a:ℝ) * 2 * (3 * p) = 12 * a ^ 2 / j * (1 / 2) := by rw [hp]; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left dn p1

/-- The integrands are uniformly close. -/
lemma integrand_close {j a : ℕ} (ha : 1 ≤ a) {B : ℝ} (B0 : 0 ≤ B) (hj : 4 * a ≤ j)
    (hjB : B * (12 * a ^ 2) + 4 * a ^ 2 ≤ j) {x : ℝ} (hx : |x| ≤ B) (φ : ℝ) :
    ‖denom (a / j) (circ φ) ^ j * cexp (x * xi (a / j) j (circ φ))
        - cexp ((a + x * √a : ℝ) * (circ φ - 1))‖
      ≤ 2 * Real.exp (2 * (a + B * √a)) * (B * (12 * a ^ 2) + 4 * a ^ 2) / j := by
  have j0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  set p : ℝ := a / j with hp
  have p0 : 0 ≤ p := by positivity
  have p4 : p ≤ 1 / 4 := by
    rw [hp, div_le_iff₀ j0]
    have : (4:ℝ) * a ≤ j := by exact_mod_cast hj
    linarith
  set z := circ φ with hz
  have nz : ‖z‖ = 1 := norm_circ φ
  have z1 : ‖z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [nz, norm_one]; norm_num)
  set u : ℂ := p * (z - 1) with hu
  have nu : ‖u‖ ≤ 2 * p := by
    rw [hu, norm_mul, Complex.norm_of_nonneg p0, mul_comm]
    exact mul_le_mul_of_nonneg_right z1 p0
  have u2 : ‖u‖ ≤ 1 / 2 := by linarith
  have de : denom p z = 1 + u := by unfold denom; rw [hu]; push_cast; ring
  have dn : 1 / 2 ≤ ‖denom p z‖ := by
    have := norm_sub_norm_le (1:ℂ) (-u)
    rw [norm_neg, norm_one, sub_neg_eq_add, ← de] at this
    linarith
  have d0 : denom p z ≠ 0 := by
    intro c; rw [c, norm_zero] at dn; norm_num at dn
  -- the power
  have lg : ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
    refine (Complex.norm_log_one_add_sub_self_le (z := u) (by linarith)).trans ?_
    have : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg ‖u‖)
    linarith
  set e1 : ℂ := j * Complex.log (1 + u) - a * (z - 1) with he1
  have ne1 : ‖e1‖ ≤ 4 * a ^ 2 / j := by
    have au : (a:ℂ) * (z - 1) = j * u := by
      have : (j:ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      rw [hu, hp]; push_cast; field_simp
    have : e1 = j * (Complex.log (1 + u) - u) := by rw [he1, au]; ring
    rw [this, norm_mul, Complex.norm_natCast]
    have := pow_le_pow_left₀ (norm_nonneg _) nu 2
    refine (mul_le_mul_of_nonneg_left (lg.trans this) j0.le).trans (le_of_eq ?_)
    rw [hp]; field_simp; ring
  -- the variable
  set e2 : ℂ := xi p j z - (√a : ℝ) * (z - 1) with he2
  have ne2 : ‖e2‖ ≤ 12 * a ^ 2 / j := xi_close ha hj nz
  set A : ℂ := (a + x * √a : ℝ) * (z - 1) with hA
  set h : ℂ := e1 + x * e2 with hh
  have nh : ‖h‖ ≤ (B * (12 * a ^ 2) + 4 * a ^ 2) / j := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_div, mul_div_assoc, add_comm (B * _)]
    exact add_le_add ne1 (mul_le_mul hx ne2 (norm_nonneg _) B0)
  have h1 : ‖h‖ ≤ 1 := by
    refine nh.trans ?_
    rw [div_le_one j0]; exact hjB
  have pw : denom p z ^ j * cexp (x * xi p j z) = cexp A * cexp h := by
    have : denom p z ^ j = cexp (j * Complex.log (1 + u)) := by
      rw [Complex.exp_nat_mul, Complex.exp_log (by rw [← de]; exact d0), ← de]
    rw [this, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hh, he1, he2, hA]
    push_cast; ring
  have nA : ‖cexp A‖ ≤ Real.exp (2 * (a + B * √a)) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
    refine mul_le_mul ?_ z1 (norm_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _))
  rw [pw, ← mul_sub_one, norm_mul]
  have := mul_le_mul nA ((Complex.norm_exp_sub_one_le h1).trans (mul_le_mul_of_nonneg_left nh zero_le_two))
    (norm_nonneg _) (Real.exp_pos _).le
  refine this.trans (le_of_eq (by ring))

lemma continuous_F {j a : ℕ} (hj : 4 * a ≤ j) (j0 : 0 < j) (x : ℝ) :
    Continuous fun φ => denom (a / j) (circ φ) ^ j * (circ φ)⁻¹ ^ a * cexp (x * xi (a / j) j (circ φ)) := by
  have p2 : (a:ℝ) / j < 1 / 2 := by
    have j0' : (0:ℝ) < j := by exact_mod_cast j0
    have : (4:ℝ) * a ≤ j := by exact_mod_cast hj
    rw [div_lt_iff₀ j0']; linarith
  have cd : Continuous fun φ => denom (a / j) (circ φ) := by
    unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ)
  exact ((cd.pow j).mul ((continuous_circ.inv₀ circ_ne_zero).pow a)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (continuous_xi p2)))

lemma N_close (a : ℕ) (ha : 1 ≤ a) {B : ℝ} (B0 : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ j ≥ J, 4 * a ≤ j ∧ ∀ x : ℝ, |x| ≤ B → ‖Nj j a x - Ninf a x‖ ≤ C / j := by
  refine ⟨2 * π * (2 * Real.exp (2 * (a + B * √a)) * (B * (12 * a ^ 2) + 4 * a ^ 2)), by positivity,
    max (4 * a) ⌈B * (12 * a ^ 2) + 4 * a ^ 2⌉₊, fun j hj => ?_⟩
  have h4 : 4 * a ≤ j := le_trans (le_max_left _ _) hj
  have hB : B * (12 * a ^ 2) + 4 * a ^ 2 ≤ (j:ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (le_max_right _ _) hj
  have j0 : 0 < j := by omega
  refine ⟨h4, fun x hx => ?_⟩
  have i1 : Integrable (fun φ => denom (a / j) (circ φ) ^ j * (circ φ)⁻¹ ^ a
      * cexp (x * xi (a / j) j (circ φ))) arc := by
    unfold arc; exact (continuous_F h4 j0 x).integrableOn_Ioc
  have i2 : Integrable (fun φ => cexp ((a + x * √a : ℝ) * (circ φ - 1)) * (circ φ)⁻¹ ^ a) arc := by
    unfold arc
    refine Continuous.integrableOn_Ioc ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul (continuous_circ.sub continuous_const))).mul
      ((continuous_circ.inv₀ circ_ne_zero).pow a)
  unfold Nj Ninf
  rw [← integral_sub i1 i2]
  have m : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.exp (2 * (a + B * √a))
    * (B * (12 * a ^ 2) + 4 * a ^ 2) / j) (Eventually.of_forall fun φ => ?_)).trans (le_of_eq ?_)
  · have e : denom (a / j) (circ φ) ^ j * (circ φ)⁻¹ ^ a * cexp (x * xi (a / j) j (circ φ))
        - cexp ((a + x * √a : ℝ) * (circ φ - 1)) * (circ φ)⁻¹ ^ a
        = (denom (a / j) (circ φ) ^ j * cexp (x * xi (a / j) j (circ φ))
            - cexp ((a + x * √a : ℝ) * (circ φ - 1))) * (circ φ)⁻¹ ^ a := by ring
    rw [e, norm_mul, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one]
    exact integrand_close ha B0 h4 hB hx φ
  · rw [m]; ring

lemma Ninf_eq (a : ℕ) (x : ℝ) :
    Ninf a x = 2 * π * ((Real.exp (-(a + x * √a)) * (a + x * √a) ^ a / a.factorial : ℝ) : ℂ) := by
  unfold Ninf
  rw [int_exp_coeff]
  push_cast
  ring

/-- `|Q_∞(x)|` away from `0` and `-2√a`. -/
lemma Qinf_le (a : ℕ) (ha : 1 ≤ a) {c x : ℝ} (c0 : 0 ≤ c) (h1 : c ≤ |x|) (h2 : c ≤ |x + 2 * √a|) :
    Real.exp (-(x ^ 2 / 2)) * (Real.exp (-(x * √a)) * |1 + x / √a| ^ a) ≤ Real.exp (-(c ^ 2 / 2)) := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have s0 : 0 < √(a:ℝ) := Real.sqrt_pos.2 (by linarith)
  have ss : √(a:ℝ) ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg _)
  set w := |1 + x / √a| with hw
  have pw : w ^ a ≤ Real.exp (a * (w - 1)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    have := Real.add_one_le_exp (w - 1)
    linarith
  have h3 : Real.exp (-(x ^ 2 / 2)) * (Real.exp (-(x * √a)) * w ^ a)
      ≤ Real.exp (-(x ^ 2 / 2) + -(x * √a) + a * (w - 1)) := by
    rw [Real.exp_add, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pw (Real.exp_pos _).le) (Real.exp_pos _).le
  refine h3.trans (Real.exp_le_exp.2 ?_)
  have c2 : ∀ y : ℝ, c ≤ |y| → c ^ 2 ≤ y ^ 2 := fun y hy => by
    rw [← sq_abs y]; exact pow_le_pow_left₀ c0 hy 2
  have aw : (a:ℝ) * (x / √a) = x * √a := by
    rw [mul_div_assoc', div_eq_iff s0.ne']
    linear_combination (-x) * ss
  rcases le_or_gt 0 (1 + x / √a) with hc | hc
  · rw [hw, abs_of_nonneg hc, add_sub_cancel_left, aw]
    linarith [c2 x h1]
  · have e : (a:ℝ) * (w - 1) = -(x * √a) - 2 * a := by
      rw [hw, abs_of_neg hc, ← aw]; ring
    have := c2 _ h2
    rw [e]
    nlinarith

/-- **Lemma XVII.4**, homogeneous part. -/
lemma far_bound (Δ : ℕ) {c B : ℝ} (c0 : 0 < c) (B0 : 0 ≤ B) :
    ∃ κ > (0 : ℝ), ∃ J : ℕ, ∀ j ≥ J, ∀ a, 1 ≤ a → a ≤ Δ → ∀ x : ℝ, c ≤ |x| → c ≤ |x + 2 * √a| → |x| ≤ B →
      Real.exp (-(x ^ 2 / 2)) * ‖psi j a x‖ ≤ 1 - 3 * κ := by
  set κ : ℝ := (1 - Real.exp (-(c ^ 2 / 2))) / 6 with hκ
  have κ0 : 0 < κ := by
    have : Real.exp (-(c ^ 2 / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := pow_pos c0 2
      linarith
    rw [hκ]; linarith
  have one : ∀ a : ℕ, ∃ J : ℕ, ∀ j ≥ J, 1 ≤ a → ∀ x : ℝ, c ≤ |x| → c ≤ |x + 2 * √a| → |x| ≤ B →
      Real.exp (-(x ^ 2 / 2)) * ‖psi j a x‖ ≤ 1 - 3 * κ := by
    intro a
    rcases Nat.eq_zero_or_pos a with h0 | ha
    · exact ⟨0, fun _ _ h => by omega⟩
    obtain ⟨C, C0, J, hJ⟩ := N_close a ha B0
    have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    set t : ℝ := Real.exp (-(a:ℝ)) * (a:ℝ) ^ a / a.factorial with ht
    have t0 : 0 < t := by
      have : (0:ℝ) < a := by linarith
      positivity
    set Q : ℝ → ℝ := fun x => Real.exp (-(x * √a)) * (1 + x / √a) ^ a with hQ
    set M : ℝ := Real.exp (B * √a) * (1 + B) ^ a with hM
    have M0 : 0 ≤ M := by positivity
    have QM : ∀ x, |x| ≤ B → |Q x| ≤ M := by
      intro x hx
      simp only [hQ, hM]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      have s1 : 1 ≤ √(a:ℝ) := Real.one_le_sqrt.2 a1
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity)
        (Real.exp_pos _).le
      · have h1 : -x ≤ B := (neg_le_abs x).trans hx
        have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (a:ℝ))
        linarith
      · refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_le_add le_rfl ((div_le_self (abs_nonneg _) s1).trans hx)
    have NQ : ∀ x, Ninf a x = 2 * π * ((t * Q x : ℝ) : ℂ) := by
      intro x
      rw [Ninf_eq]
      congr 2
      have s0 : √(a:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have ss : √(a:ℝ) * √(a:ℝ) = a := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have e : (a:ℝ) + x * √a = a * (1 + x / √a) := by
        field_simp
        linear_combination x * ss
      rw [ht]
      simp only [hQ]
      rw [e, mul_pow, show -((a:ℝ) * (1 + x / √a)) = -(a:ℝ) + -(x * √a) by
        rw [← e]; ring, Real.exp_add]
      ring
    set E : ℝ := C * (1 + M) / (2 * π * ((1 / 2) ^ a * Real.exp (-(2 * a)))) with hE
    refine ⟨max J ⌈E / (3 * κ)⌉₊, fun j hj _ x x1 x2 x3 => ?_⟩
    obtain ⟨h4, close⟩ := hJ j (le_trans (le_max_left _ _) hj)
    have j0 : 0 < j := by omega
    have j0' : (0:ℝ) < j := by exact_mod_cast j0
    have th := theta_ge ha h4
    set θ : ℝ := theta (a / j) j a with hθ
    have T0 : (0:ℝ) < (1 / 2) ^ a * Real.exp (-(2 * a)) := by positivity
    have θ0 : 0 < θ := lt_of_lt_of_le T0 th
    have p2 : (a:ℝ) / j < 1 / 2 := by
      have : (4:ℝ) * a ≤ j := by exact_mod_cast h4
      rw [div_lt_iff₀ j0']; linarith
    have psiN : ∀ y : ℝ, psi j a y = Nj j a y / ((2 * π * θ : ℝ) : ℂ) := by
      intro y
      unfold psi Nj dens
      rw [← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
      simp only [hθ]
      ring
    have N0 : Nj j a 0 = ((2 * π * θ : ℝ) : ℂ) := by
      have m : psi j a ((0:ℝ):ℂ) = 1 := by
        have := mom_zero (j := j) (a := a) ha (by omega)
        unfold psi
        simpa [mom] using this
      rw [psiN 0, div_eq_one_iff_eq] at m
      · exact m
      · have : (0:ℝ) < 2 * π * θ := by positivity
        exact_mod_cast this.ne'
    have Q0 : Q 0 = 1 := by simp [hQ]
    have d1 := close x x3
    have d0 := close 0 (by rw [abs_zero]; exact B0)
    rw [N0, NQ 0, Q0, mul_one] at d0
    rw [NQ x] at d1
    have diff : ‖psi j a x - (Q x : ℂ)‖ ≤ E / j := by
      have d2π : (0:ℝ) < 2 * π * θ := by positivity
      have id : psi j a x - (Q x : ℂ)
          = ((Nj j a x - 2 * π * ((t * Q x : ℝ) : ℂ))
              - (Q x : ℂ) * (((2 * π * θ : ℝ) : ℂ) - 2 * π * (t : ℂ))) / ((2 * π * θ : ℝ) : ℂ) := by
        rw [psiN, eq_div_iff (by exact_mod_cast d2π.ne'), sub_mul,
          div_mul_cancel₀ _ (by exact_mod_cast d2π.ne')]
        push_cast; ring
      have num : ‖(Nj j a x - 2 * π * ((t * Q x : ℝ) : ℂ))
          - (Q x : ℂ) * (((2 * π * θ : ℝ) : ℂ) - 2 * π * (t : ℂ))‖ ≤ C * (1 + M) / j := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul (QM x x3) d0 (norm_nonneg _) M0
        refine (add_le_add d1 this).trans (le_of_eq (by ring))
      rw [id, norm_div, Complex.norm_real, Real.norm_of_nonneg d2π.le, div_le_iff₀ d2π]
      refine num.trans ?_
      have h1 : 2 * π * ((1 / 2) ^ a * Real.exp (-(2 * a))) ≤ 2 * π * θ :=
        mul_le_mul_of_nonneg_left th (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ E / j by
        rw [hE]; positivity)
      refine le_trans (le_of_eq ?_) h2
      have := T0.ne'
      have := Real.pi_ne_zero
      rw [hE]; field_simp
    have Ej : E / j ≤ 3 * κ := by
      rw [div_le_iff₀ j0', mul_comm, ← div_le_iff₀ (by positivity)]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hj)
    have np : ‖psi j a x‖ ≤ |Q x| + 3 * κ := by
      have := norm_sub_norm_le (psi j a x) (Q x : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have qi := Qinf_le a ha c0.le x1 x2
    have qa : |Q x| = Real.exp (-(x * √a)) * |1 + x / √a| ^ a := by
      simp only [hQ]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
    rw [← qa] at qi
    have e1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    have h1 := mul_le_mul_of_nonneg_left np (Real.exp_pos (-(x ^ 2 / 2))).le
    have h2 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 3 * κ by linarith)
    have e6 : Real.exp (-(c ^ 2 / 2)) = 1 - 6 * κ := by rw [hκ]; ring
    nlinarith
  choose J hJ using one
  refine ⟨κ, κ0, (range (Δ + 1)).sup J, fun j hj a ha1 haΔ x x1 x2 x3 => ?_⟩
  exact hJ a j (le_trans (le_sup (mem_range.2 (by omega))) hj) ha1 x x1 x2 x3

end

end BoundedDegree.Local.Zones
