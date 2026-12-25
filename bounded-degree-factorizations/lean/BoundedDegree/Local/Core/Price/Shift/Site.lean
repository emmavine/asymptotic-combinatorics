module

public import BoundedDegree.Local.Polymers.Theorem
public import Mathlib

@[expose] public section

/-!
# Abstract sites: a density `ρ` and a variable `ζ` on `arc × γ`
-/

namespace BoundedDegree.Local.Core.Shift

open BoundedDegree.Local BoundedDegree.Local.Polymers
open Finset Complex MeasureTheory Filter
open scoped Real Topology

noncomputable section

abbrev mu : Measure (ℝ × ℝ) := arc.prod γ

/-- `F_n(w) = ∫ ρ ζⁿ e^{ζ w}`. -/
def Fs (ρ ζ : ℝ × ℝ → ℂ) (n : ℕ) (w : ℂ) : ℂ := ∫ s, ρ s * (ζ s ^ n * cexp (ζ s * w)) ∂mu

structure Base (ρ ζ : ℝ × ℝ → ℂ) (κ M : ℝ) : Prop where
  cρ : Continuous ρ
  cζ : Continuous ζ
  int : Integrable (fun s => ‖ρ s‖ * Real.exp (κ * ‖ζ s‖ ^ 2)) mu
  le : ∫ s, ‖ρ s‖ * Real.exp (κ * ‖ζ s‖ ^ 2) ∂mu ≤ M
  one : ∫ s, ρ s ∂mu = 1
  κ0 : 0 < κ

structure Good (ρ ζ : ℝ × ℝ → ℂ) (κ M K u : ℝ) : Prop extends Base ρ ζ κ M where
  b : ∀ (n : ℕ) (w : ℂ), ‖Fs ρ ζ n w - (if n = 0 then 1 else 0)‖
    ≤ K * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2)

variable {ρ ζ : ℝ × ℝ → ℂ} {κ M : ℝ}

lemma Base.M0 (h : Base ρ ζ κ M) : 0 ≤ M :=
  le_trans (integral_nonneg fun _ => by positivity) h.le

lemma Base.cont (h : Base ρ ζ κ M) (n : ℕ) (w : ℂ) :
    Continuous fun s => ρ s * (ζ s ^ n * cexp (ζ s * w)) :=
  h.cρ.mul ((h.cζ.pow n).mul (Complex.continuous_exp.comp (h.cζ.mul continuous_const)))

/-- The pointwise domination. -/
lemma Base.pt (h : Base ρ ζ κ M) (n : ℕ) (w : ℂ) (s : ℝ × ℝ) :
    ‖ρ s * (ζ s ^ n * cexp (ζ s * w))‖
      ≤ n.factorial * Real.exp (1 / (2 * κ)) * Real.exp (‖w‖ ^ 2 / (2 * κ))
        * (‖ρ s‖ * Real.exp (κ * ‖ζ s‖ ^ 2)) := by
  have k0 := h.κ0
  set z := ‖ζ s‖ with hz
  have z0 : 0 ≤ z := norm_nonneg _
  have h1 : z ^ n ≤ n.factorial * Real.exp z := by
    have := Real.pow_div_factorial_le_exp z z0 n
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : ‖cexp (ζ s * w)‖ ≤ Real.exp (z * ‖w‖) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)
    rw [norm_mul]
  have q : z + z * ‖w‖ ≤ 1 / (2 * κ) + ‖w‖ ^ 2 / (2 * κ) + κ * z ^ 2 := by
    have a : 0 ≤ (κ * z - 1) ^ 2 / (2 * κ) := by positivity
    have b : 0 ≤ (κ * z - ‖w‖) ^ 2 / (2 * κ) := by positivity
    have e : (κ * z - 1) ^ 2 / (2 * κ) + (κ * z - ‖w‖) ^ 2 / (2 * κ)
        = 1 / (2 * κ) + ‖w‖ ^ 2 / (2 * κ) + κ * z ^ 2 - (z + z * ‖w‖) := by
      field_simp; ring
    linarith
  rw [norm_mul, norm_mul, norm_pow, ← hz]
  have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans ?_
  have e1 : ‖ρ s‖ * (n.factorial * Real.exp z * Real.exp (z * ‖w‖))
      = n.factorial * ‖ρ s‖ * Real.exp (z + z * ‖w‖) := by rw [Real.exp_add]; ring
  have e2 : n.factorial * Real.exp (1 / (2 * κ)) * Real.exp (‖w‖ ^ 2 / (2 * κ))
        * (‖ρ s‖ * Real.exp (κ * z ^ 2))
      = n.factorial * ‖ρ s‖ * Real.exp (1 / (2 * κ) + ‖w‖ ^ 2 / (2 * κ) + κ * z ^ 2) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 q) (by positivity)

lemma Base.integrable (h : Base ρ ζ κ M) (n : ℕ) (w : ℂ) :
    Integrable (fun s => ρ s * (ζ s ^ n * cexp (ζ s * w))) mu :=
  (h.int.const_mul _).mono' (h.cont n w).aestronglyMeasurable (Eventually.of_forall (h.pt n w))

lemma Base.int_norm_le (h : Base ρ ζ κ M) (n : ℕ) (w : ℂ) :
    ∫ s, ‖ρ s * (ζ s ^ n * cexp (ζ s * w))‖ ∂mu
      ≤ n.factorial * (M * Real.exp (1 / (2 * κ))) * Real.exp (‖w‖ ^ 2 / (2 * κ)) := by
  refine (integral_mono (h.integrable n w).norm (h.int.const_mul _) (h.pt n w)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.le (by positivity)).trans (le_of_eq (by ring))

lemma Base.norm_Fs_le (h : Base ρ ζ κ M) (n : ℕ) (w : ℂ) :
    ‖Fs ρ ζ n w‖ ≤ n.factorial * (M * Real.exp (1 / (2 * κ))) * Real.exp (‖w‖ ^ 2 / (2 * κ)) :=
  (norm_integral_le_integral_norm _).trans (h.int_norm_le n w)

lemma Base.hasDeriv (h : Base ρ ζ κ M) (n : ℕ) (w : ℂ) :
    HasDerivAt (Fs ρ ζ n) (Fs ρ ζ (n + 1) w) w := by
  have k0 := h.κ0
  set R := ‖w‖ + 1 with hR
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => ρ s * (ζ s ^ n * cexp (ζ s * z)))
    (F' := fun z s => ρ s * (ζ s ^ (n + 1) * cexp (ζ s * z)))
    (bound := fun s => (n + 1).factorial * Real.exp (1 / (2 * κ)) * Real.exp (R ^ 2 / (2 * κ))
      * (‖ρ s‖ * Real.exp (κ * ‖ζ s‖ ^ 2)))
    (s := Metric.ball w 1) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun z => (h.cont n z).aestronglyMeasurable) (h.integrable n w)
    (h.cont (n + 1) w).aestronglyMeasurable (Eventually.of_forall fun s z hz => ?_)
    (h.int.const_mul _) (Eventually.of_forall fun s z _ => ?_)).2
  · refine (h.pt (n + 1) z s).trans ?_
    have : ‖z‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_le_norm_add_norm_sub' z w
      linarith
    have := pow_le_pow_left₀ (norm_nonneg z) this 2
    gcongr
  · have := (((hasDerivAt_id z).const_mul (ζ s)).cexp.const_mul (ζ s ^ n)).const_mul (ρ s)
    simp only [id, mul_one] at this
    refine this.congr_deriv ?_
    rw [pow_succ]
    ring

lemma Base.differentiable (h : Base ρ ζ κ M) (n : ℕ) : Differentiable ℂ (Fs ρ ζ n) :=
  fun w => (h.hasDeriv n w).differentiableAt

lemma Base.iterated (h : Base ρ ζ κ M) (n : ℕ) : iteratedDeriv n (Fs ρ ζ 0) = Fs ρ ζ n := by
  induction n with
  | zero => exact iteratedDeriv_zero
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    exact (h.hasDeriv n w).deriv

lemma Base.F00 (h : Base ρ ζ κ M) : Fs ρ ζ 0 0 = 1 := by
  unfold Fs
  simpa using h.one

/-! ## Centred sites -/

/-- A step of the Taylor bound on a disc. -/
lemma step_bound {f g : ℂ → ℂ} (hf : ∀ z, HasDerivAt f (g z) z) (f0 : f 0 = 0) {r C : ℝ}
    (hg : ∀ z, ‖z‖ ≤ r → ‖g z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ C * r := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans hz
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hg 0 (by simpa using r0))
  have := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := C) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x hx => hg x (by simpa using hx)) (x := 0) (y := z) (by simpa using r0) (by simpa using hz)
  rw [f0, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left hz C0)

/-- The vertex bound of a site with vanishing first two moments. -/
lemma Base.centred (h : Base ρ ζ κ M) (m1 : Fs ρ ζ 1 0 = 0) (m2 : Fs ρ ζ 2 0 = 0)
    {u : ℝ} (u0 : 0 < u) (hu : 4 * u ^ 2 ≤ κ) (n : ℕ) (w : ℂ) :
    ‖Fs ρ ζ n w - (if n = 0 then 1 else 0)‖
      ≤ 36 * Real.exp 3 * (M * Real.exp (1 / (2 * κ))) * n.factorial * u ^ (3 - n)
        * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) := by
  have k0 := h.κ0
  set A := M * Real.exp (1 / (2 * κ)) with hA
  have A0 : 0 ≤ A := mul_nonneg h.M0 (Real.exp_pos _).le
  -- the cubic bound
  have cub : ∀ z : ℂ, ‖Fs ρ ζ 0 z - 1‖ ≤ 6 * A * Real.exp (‖z‖ ^ 2 / (2 * κ)) * ‖z‖ ^ 3 := by
    intro z
    set r := ‖z‖ with hr
    set C := 6 * A * Real.exp (r ^ 2 / (2 * κ)) with hC
    have h3 : ∀ y : ℂ, ‖y‖ ≤ r → ‖Fs ρ ζ 3 y‖ ≤ C := by
      intro y hy
      refine (h.norm_Fs_le 3 y).trans ?_
      have := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [hC, show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial], ← hA]
      gcongr
    have h2 : ∀ y : ℂ, ‖y‖ ≤ r → ‖Fs ρ ζ 2 y‖ ≤ C * r := fun y hy =>
      step_bound (h.hasDeriv 2) m2 h3 hy
    have h1 : ∀ y : ℂ, ‖y‖ ≤ r → ‖Fs ρ ζ 1 y‖ ≤ C * r * r := fun y hy =>
      step_bound (h.hasDeriv 1) m1 h2 hy
    have h0 := step_bound (f := fun y => Fs ρ ζ 0 y - 1) (g := Fs ρ ζ 1)
      (fun y => (h.hasDeriv 0 y).sub_const 1) (by simp [h.F00]) h1 (z := z) le_rfl
    refine h0.trans (le_of_eq (by ring))
  rcases lt_or_ge n 3 with l3 | l3
  swap
  · have n0 : n ≠ 0 := by omega
    rw [if_neg n0, sub_zero, Nat.sub_eq_zero_of_le l3, pow_zero, mul_one]
    refine (h.norm_Fs_le n w).trans ?_
    rw [← hA]
    have e3 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have c : A ≤ 36 * Real.exp 3 * A := le_mul_of_one_le_left A0 (by linarith)
    have ex : Real.exp (‖w‖ ^ 2 / (2 * κ)) ≤ Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) := by
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
      nlinarith [sq_nonneg u]
    refine mul_le_mul ?_ ex (Real.exp_pos _).le (by positivity)
    rw [mul_comm (36 * Real.exp 3 * A)]
    exact mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)
  replace l3 : n ≤ 3 := l3.le
  set y := ‖w‖ / u with hy
  have y0 : 0 ≤ y := div_nonneg (norm_nonneg _) u0.le
  have ew : ‖w‖ = u * y := by rw [hy]; field_simp
  set B := 36 * Real.exp 3 * A * u ^ 3 * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) with hB
  have sph : ∀ z ∈ Metric.sphere w u, ‖Fs ρ ζ 0 z - 1‖ ≤ B := by
    intro z hz
    have zb : ‖z‖ ≤ ‖w‖ + u := by
      rw [mem_sphere_iff_norm] at hz
      have := norm_le_norm_add_norm_sub' z w
      linarith
    refine (cub z).trans ?_
    have c3 : ‖z‖ ^ 3 ≤ u ^ 3 * (6 * Real.exp (1 + y)) := by
      have h1 : ‖z‖ ≤ u * (1 + y) := by rw [ew] at zb; linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 3).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := Real.pow_div_factorial_le_exp (1 + y) (by linarith) 3
      rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at this
      linarith
    have e2 : ‖z‖ ^ 2 / (2 * κ) ≤ 1 + y ^ 2 / 4 := by
      have s : ‖z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * u ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) zb 2
        nlinarith [sq_nonneg (‖w‖ - u)]
      have a : ‖w‖ ^ 2 / κ ≤ y ^ 2 / 4 := by
        rw [div_le_iff₀ k0, ew, mul_pow]
        have := mul_le_mul_of_nonneg_right hu (sq_nonneg y)
        nlinarith
      have b : u ^ 2 / κ ≤ 1 := by
        rw [div_le_one k0]; nlinarith [sq_nonneg u]
      have : ‖z‖ ^ 2 / (2 * κ) ≤ ‖w‖ ^ 2 / κ + u ^ 2 / κ := by
        rw [← add_div, div_le_div_iff₀ (by positivity) k0]
        nlinarith [mul_le_mul_of_nonneg_right s k0.le]
      linarith
    have q : y ^ 2 / 2 = ‖w‖ ^ 2 / (2 * u ^ 2) := by
      rw [ew]; field_simp
    have ex : Real.exp (‖z‖ ^ 2 / (2 * κ)) * Real.exp (1 + y)
        ≤ Real.exp 3 * Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← q]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg (y - 2)]
    have := mul_le_mul_of_nonneg_left c3
      (show 0 ≤ 6 * A * Real.exp (‖z‖ ^ 2 / (2 * κ)) by positivity)
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_left ex (show 0 ≤ 36 * A * u ^ 3 by positivity)
    rw [hB]
    nlinarith
  have d : Differentiable ℂ fun z => Fs ρ ζ 0 z - 1 := (h.differentiable 0).sub_const 1
  have c := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n u0 d.diffContOnCl sph
  have e : iteratedDeriv n (fun z => Fs ρ ζ 0 z - 1) w = Fs ρ ζ n w - (if n = 0 then 1 else 0) := by
    rcases n with _ | n
    · simp
    · have : iteratedDeriv (n+1) (fun z => Fs ρ ζ 0 z - 1) = iteratedDeriv (n+1) (Fs ρ ζ 0) := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1
        funext z
        rw [deriv_sub_const]
      rw [this, h.iterated]
      simp
  rw [e] at c
  refine c.trans ?_
  have pw : u ^ 3 / u ^ n = u ^ (3 - n) := by
    rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel l3]
  refine le_of_eq ?_
  rw [hB, ← pw]
  ring

/-! ## The tilted and the mixed sites -/

/-- The smallness of `u`. -/
structure Small_u (κ M u : ℝ) : Prop where
  u0 : 0 < u
  u1 : u ≤ 1
  uk : 4 * u ^ 2 ≤ κ
  um : 72 * Real.exp 4 * (M * Real.exp (1 / (2 * κ))) * u ≤ 1

def K1 (κ M : ℝ) : ℝ := 432 * Real.exp 3 * (M * Real.exp (1 / (2 * κ)))

def rhoT (ρ ζ : ℝ × ℝ → ℂ) (g : ℂ) (s : ℝ × ℝ) : ℂ := ρ s * cexp (ζ s * g) / Fs ρ ζ 0 g

def rhoM (ρ ζ : ℝ × ℝ → ℂ) (g l : ℂ) (s : ℝ × ℝ) : ℂ :=
  ρ s * (1 + l * cexp (ζ s * g)) / (1 + l * Fs ρ ζ 0 g)

lemma Fs_tilt (g : ℂ) (n : ℕ) (w : ℂ) :
    Fs (rhoT ρ ζ g) ζ n w = Fs ρ ζ n (w + g) / Fs ρ ζ 0 g := by
  unfold rhoT
  generalize Fs ρ ζ 0 g = c
  unfold Fs
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [mul_add, Complex.exp_add]
  ring

lemma Base.Fs_mix (h : Base ρ ζ κ M) (g l : ℂ) (n : ℕ) (w : ℂ) :
    Fs (rhoM ρ ζ g l) ζ n w = (Fs ρ ζ n w + l * Fs ρ ζ n (w + g)) / (1 + l * Fs ρ ζ 0 g) := by
  have e : Fs (rhoM ρ ζ g l) ζ n w
      = (∫ s, (ρ s * (ζ s ^ n * cexp (ζ s * w)) + l * (ρ s * (ζ s ^ n * cexp (ζ s * (w + g))))) ∂mu)
        / (1 + l * Fs ρ ζ 0 g) := by
    unfold rhoM
    generalize Fs ρ ζ 0 g = c
    unfold Fs
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [mul_add, Complex.exp_add]
    ring
  rw [e, integral_add (h.integrable n w) ((h.integrable n (w + g)).const_mul l), integral_const_mul]
  rfl

section Centred

variable {u : ℝ} (h : Base ρ ζ κ M) (m1 : Fs ρ ζ 1 0 = 0) (m2 : Fs ρ ζ 2 0 = 0) (hu : Small_u κ M u)
include h m1 m2 hu

/-- The one-site factor is close to `1`. -/
lemma F0_sub {g : ℂ} (hg : ‖g‖ ≤ u) :
    ‖Fs ρ ζ 0 g - 1‖ ≤ 36 * Real.exp 4 * (M * Real.exp (1 / (2 * κ))) * u ^ 3 ∧
    ‖Fs ρ ζ 0 g - 1‖ ≤ 1 / 2 := by
  set A := M * Real.exp (1 / (2 * κ)) with hA
  have A0 : 0 ≤ A := mul_nonneg h.M0 (Real.exp_pos _).le
  have u0 := hu.u0
  have c := h.centred m1 m2 u0 hu.uk 0 g
  simp only [if_true, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero, ← hA] at c
  have q : Real.exp (‖g‖ ^ 2 / (2 * u ^ 2)) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_one (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg _) hg 2
    nlinarith [sq_nonneg u]
  have c1 : ‖Fs ρ ζ 0 g - 1‖ ≤ 36 * Real.exp 4 * A * u ^ 3 := by
    refine c.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans (le_of_eq ?_))
    rw [show Real.exp 4 = Real.exp 3 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    ring
  refine ⟨c1, c1.trans ?_⟩
  have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le hu.u1 (by norm_num)
  have := mul_le_mul_of_nonneg_left u3 (show 0 ≤ 36 * Real.exp 4 * A by positivity)
  have := hu.um
  rw [← hA] at this
  linarith

lemma F0_norm {g : ℂ} (hg : ‖g‖ ≤ u) : 1 / 2 ≤ ‖Fs ρ ζ 0 g‖ ∧ ‖Fs ρ ζ 0 g‖ ≤ 2 ∧ Fs ρ ζ 0 g ≠ 0 := by
  have c := (F0_sub h m1 m2 hu hg).2
  have a := norm_sub_norm_le (1:ℂ) (Fs ρ ζ 0 g)
  rw [norm_one, norm_sub_rev] at a
  have b := norm_le_norm_add_norm_sub' (Fs ρ ζ 0 g) 1
  rw [norm_one] at b
  have l : 1 / 2 ≤ ‖Fs ρ ζ 0 g‖ := by linarith
  refine ⟨l, by linarith, fun z => ?_⟩
  rw [z, norm_zero] at l
  linarith

lemma good_tilt {g : ℂ} (hg : ‖g‖ ≤ u) : Good (rhoT ρ ζ g) ζ (κ / 2) (6 * M) (K1 κ M) u := by
  have k0 := h.κ0
  have u0 := hu.u0
  obtain ⟨F1, -, F0⟩ := F0_norm h m1 m2 hu hg
  set A := M * Real.exp (1 / (2 * κ)) with hA
  have A0 : 0 ≤ A := mul_nonneg h.M0 (Real.exp_pos _).le
  have cr : Continuous (rhoT ρ ζ g) :=
    (h.cρ.mul (Complex.continuous_exp.comp (h.cζ.mul continuous_const))).div_const _
  have pt : ∀ s, ‖rhoT ρ ζ g s‖ * Real.exp (κ / 2 * ‖ζ s‖ ^ 2)
      ≤ 6 * (‖ρ s‖ * Real.exp (κ * ‖ζ s‖ ^ 2)) := by
    intro s
    set z := ‖ζ s‖ with hz
    have z0 : 0 ≤ z := norm_nonneg _
    have b : ‖rhoT ρ ζ g s‖ ≤ 2 * ‖ρ s‖ * Real.exp (z * u) := by
      unfold rhoT
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
      have e : ‖cexp (ζ s * g)‖ ≤ Real.exp (z * u) := by
        refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hg z0
      refine (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans ?_
      have := mul_le_mul_of_nonneg_left F1 (show 0 ≤ 2 * ‖ρ s‖ * Real.exp (z * u) by positivity)
      linarith
    have q : z * u + κ / 2 * z ^ 2 ≤ 1 + κ * z ^ 2 := by
      have a : 0 ≤ (κ * z - u) ^ 2 / (2 * κ) := by positivity
      have e : (κ * z - u) ^ 2 / (2 * κ) = κ / 2 * z ^ 2 - z * u + u ^ 2 / (2 * κ) := by
        field_simp; ring
      have d : u ^ 2 / (2 * κ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [hu.uk, sq_nonneg u]
      linarith
    have e3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 q) (by positivity)).trans ?_
    rw [Real.exp_add]
    have := mul_le_mul_of_nonneg_right e3
      (show 0 ≤ 2 * ‖ρ s‖ * Real.exp (κ * z ^ 2) by positivity)
    linarith
  have it : Integrable (fun s => ‖rhoT ρ ζ g s‖ * Real.exp (κ / 2 * ‖ζ s‖ ^ 2)) mu := by
    refine (h.int.const_mul 6).mono' (cr.norm.mul (Real.continuous_exp.comp
      (continuous_const.mul (h.cζ.norm.pow 2)))).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pt s
  refine
    { cρ := cr, cζ := h.cζ, int := it, le := ?_, one := ?_, κ0 := half_pos k0, b := fun n w => ?_ }
  · refine (integral_mono it (h.int.const_mul 6) pt).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.le (by norm_num)
  · have e : ∫ s, rhoT ρ ζ g s ∂mu = Fs (rhoT ρ ζ g) ζ 0 0 := by
      unfold Fs; simp
    rw [e, Fs_tilt, zero_add, div_self F0]
  · rw [Fs_tilt]
    set d : ℂ := if n = 0 then 1 else 0 with hd
    set B := (n.factorial : ℝ) * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) with hB
    have B0 : 0 ≤ B := by positivity
    have c := h.centred m1 m2 u0 hu.uk n (w + g)
    rw [← hA, ← hd] at c
    have q : Real.exp (‖w + g‖ ^ 2 / (2 * u ^ 2)) ≤ Real.exp 1 * Real.exp (‖w‖ ^ 2 / u ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by positivity)]
      have t : ‖w + g‖ ≤ ‖w‖ + u := (norm_add_le _ _).trans (by linarith)
      have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
      have e : (1 + ‖w‖ ^ 2 / u ^ 2) * (2 * u ^ 2) = 2 * u ^ 2 + 2 * ‖w‖ ^ 2 := by
        field_simp
      nlinarith [sq_nonneg (‖w‖ - u)]
    have c1 : ‖Fs ρ ζ n (w + g) - d‖ ≤ 36 * Real.exp 4 * A * B := by
      refine c.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans (le_of_eq ?_))
      rw [hB, show Real.exp 4 = Real.exp 3 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      ring
    have c2 : ‖d * (Fs ρ ζ 0 g - 1)‖ ≤ 36 * Real.exp 4 * A * B := by
      rw [norm_mul, hd]
      split_ifs with n0
      · rw [norm_one, one_mul]
        refine (F0_sub h m1 m2 hu hg).1.trans ?_
        rw [← hA]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hB, n0, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
      · rw [norm_zero, zero_mul]; positivity
    have e : Fs ρ ζ n (w + g) / Fs ρ ζ 0 g - d
        = ((Fs ρ ζ n (w + g) - d) - d * (Fs ρ ζ 0 g - 1)) / Fs ρ ζ 0 g := by
      field_simp
      ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    refine (norm_sub_le _ _).trans ((add_le_add c1 c2).trans ?_)
    have e1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have goal : K1 κ M * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) = 432 * Real.exp 3 * A * B := by
      unfold K1; rw [← hA, hB]; ring
    rw [goal]
    have P : 0 ≤ Real.exp 3 * A * B := by positivity
    have f : Real.exp 4 * A * B ≤ 3 * (Real.exp 3 * A * B) := by
      rw [show Real.exp 4 = Real.exp 1 * Real.exp 3 by rw [← Real.exp_add]; norm_num]
      have := mul_le_mul_of_nonneg_right e1 P
      linarith
    have := mul_le_mul_of_nonneg_left F1 (show 0 ≤ 432 * Real.exp 3 * A * B by positivity)
    linarith

lemma mix_norm {g l : ℂ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ u ^ 3)
    (hl : ‖l‖ ≤ r * Real.exp (-(‖g‖ ^ 2 / κ))) :
    ‖l * Fs ρ ζ 0 g‖ ≤ r * (M * Real.exp (1 / (2 * κ))) ∧ ‖l * Fs ρ ζ 0 g‖ ≤ 1 / 2
      ∧ 1 / 2 ≤ ‖1 + l * Fs ρ ζ 0 g‖ ∧ ‖1 + l * Fs ρ ζ 0 g‖ ≤ 2 := by
  have k0 := h.κ0
  set A := M * Real.exp (1 / (2 * κ)) with hA
  have A0 : 0 ≤ A := mul_nonneg h.M0 (Real.exp_pos _).le
  have c := h.norm_Fs_le 0 g
  rw [Nat.factorial_zero, Nat.cast_one, one_mul, ← hA] at c
  have a1 : ‖l * Fs ρ ζ 0 g‖ ≤ r * A := by
    rw [norm_mul]
    refine (mul_le_mul hl c (norm_nonneg _) (by positivity)).trans ?_
    have e : Real.exp (-(‖g‖ ^ 2 / κ)) * Real.exp (‖g‖ ^ 2 / (2 * κ)) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.2 ?_
      have : ‖g‖ ^ 2 / (2 * κ) ≤ ‖g‖ ^ 2 / κ :=
        div_le_div_of_nonneg_left (sq_nonneg _) k0 (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left e (mul_nonneg r0 A0)
    rw [mul_one] at this
    exact le_trans (le_of_eq (by ring)) this
  have a2 : ‖l * Fs ρ ζ 0 g‖ ≤ 1 / 2 := by
    have u3 : u ^ 3 ≤ u := pow_le_of_le_one hu.u0.le hu.u1 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right (r1.trans u3) A0
    have h2 : (1:ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg A0 hu.u0.le)
    have h4 := hu.um
    rw [← hA] at h4
    have := mul_nonneg A0 hu.u0.le
    linarith
  refine ⟨a1, a2, ?_, ?_⟩
  · have := norm_sub_norm_le (1:ℂ) (-(l * Fs ρ ζ 0 g))
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith

lemma good_mix {g l : ℂ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ u ^ 3)
    (hl : ‖l‖ ≤ r * Real.exp (-(‖g‖ ^ 2 / κ))) :
    Good (rhoM ρ ζ g l) ζ (κ / 2) (6 * M) (K1 κ M) u := by
  have k0 := h.κ0
  have u0 := hu.u0
  have r11 : r ≤ 1 := r1.trans (pow_le_one₀ u0.le hu.u1)
  obtain ⟨F1, F2, F3, -⟩ := mix_norm h m1 m2 hu r0 r1 hl
  have F0 : (1:ℂ) + l * Fs ρ ζ 0 g ≠ 0 := by
    intro z; rw [z, norm_zero] at F3; linarith
  set A := M * Real.exp (1 / (2 * κ)) with hA
  have A0 : 0 ≤ A := mul_nonneg h.M0 (Real.exp_pos _).le
  have cr : Continuous (rhoM ρ ζ g l) :=
    (h.cρ.mul (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (h.cζ.mul continuous_const))))).div_const _
  have pt : ∀ s, ‖rhoM ρ ζ g l s‖ * Real.exp (κ / 2 * ‖ζ s‖ ^ 2)
      ≤ 4 * (‖ρ s‖ * Real.exp (κ * ‖ζ s‖ ^ 2)) := by
    intro s
    set z := ‖ζ s‖ with hz
    have z0 : 0 ≤ z := norm_nonneg _
    have ee : ‖l * cexp (ζ s * g)‖ ≤ Real.exp (κ / 4 * z ^ 2) := by
      have e : ‖cexp (ζ s * g)‖ ≤ Real.exp (z * ‖g‖) := by
        refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)
        rw [norm_mul]
      rw [norm_mul]
      refine (mul_le_mul hl e (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      have q : -(‖g‖ ^ 2 / κ) + z * ‖g‖ ≤ κ / 4 * z ^ 2 := by
        have a : 0 ≤ (‖g‖ - κ / 2 * z) ^ 2 / κ := by positivity
        have e : (‖g‖ - κ / 2 * z) ^ 2 / κ = ‖g‖ ^ 2 / κ - z * ‖g‖ + κ / 4 * z ^ 2 := by
          field_simp; ring
        linarith
      exact (mul_le_of_le_one_left (Real.exp_pos _).le r11).trans (Real.exp_le_exp.2 q)
    have b : ‖rhoM ρ ζ g l s‖ ≤ 4 * ‖ρ s‖ * Real.exp (κ / 4 * z ^ 2) := by
      unfold rhoM
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
      have e : ‖1 + l * cexp (ζ s * g)‖ ≤ 2 * Real.exp (κ / 4 * z ^ 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have : (1:ℝ) ≤ Real.exp (κ / 4 * z ^ 2) := Real.one_le_exp (by positivity)
        linarith
      refine (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans ?_
      have := mul_le_mul_of_nonneg_left F3
        (show 0 ≤ 4 * ‖ρ s‖ * Real.exp (κ / 4 * z ^ 2) by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have : Real.exp (κ / 4 * z ^ 2 + κ / 2 * z ^ 2) ≤ Real.exp (κ * z ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_nonneg k0.le (sq_nonneg z)
      linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * ‖ρ s‖ by positivity)
    linarith
  have it : Integrable (fun s => ‖rhoM ρ ζ g l s‖ * Real.exp (κ / 2 * ‖ζ s‖ ^ 2)) mu := by
    refine (h.int.const_mul 4).mono' (cr.norm.mul (Real.continuous_exp.comp
      (continuous_const.mul (h.cζ.norm.pow 2)))).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pt s
  refine
    { cρ := cr, cζ := h.cζ, int := it, le := ?_, one := ?_, κ0 := half_pos k0, b := fun n w => ?_ }
  · refine (integral_mono it (h.int.const_mul 4) pt).trans ?_
    rw [integral_const_mul]
    have := h.M0
    have := h.le
    linarith
  · have e : ∫ s, rhoM ρ ζ g l s ∂mu = Fs (rhoM ρ ζ g l) ζ 0 0 := by
      unfold Fs; simp
    rw [e, h.Fs_mix, zero_add, h.F00, div_self F0]
  · rw [h.Fs_mix]
    set d : ℂ := if n = 0 then 1 else 0 with hd
    set B := (n.factorial : ℝ) * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) with hB
    have B0 : 0 ≤ B := by positivity
    have c := h.centred m1 m2 u0 hu.uk n w
    rw [← hA, ← hd] at c
    have q : Real.exp (‖w‖ ^ 2 / (2 * u ^ 2)) ≤ Real.exp (‖w‖ ^ 2 / u ^ 2) := by
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
      nlinarith [sq_nonneg u]
    have c1 : ‖Fs ρ ζ n w - d‖ ≤ 36 * Real.exp 3 * A * B := by
      refine c.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans (le_of_eq ?_))
      rw [hB]; ring
    have r3 : r ≤ u ^ (3 - n) := r1.trans (pow_le_pow_of_le_one u0.le hu.u1 (Nat.sub_le _ _))
    have c2 : ‖l * Fs ρ ζ n (w + g)‖ ≤ A * B := by
      rw [norm_mul]
      refine (mul_le_mul hl (h.norm_Fs_le n (w + g)) (norm_nonneg _) (by positivity)).trans ?_
      rw [← hA]
      have e : Real.exp (-(‖g‖ ^ 2 / κ)) * Real.exp (‖w + g‖ ^ 2 / (2 * κ))
          ≤ Real.exp (‖w‖ ^ 2 / u ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have t := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le w g) 2
        have t2 : ‖w + g‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
          nlinarith [sq_nonneg (‖w‖ - ‖g‖)]
        have a : ‖w + g‖ ^ 2 / (2 * κ) ≤ ‖w‖ ^ 2 / κ + ‖g‖ ^ 2 / κ := by
          rw [← add_div, div_le_div_iff₀ (by positivity) k0]
          nlinarith [mul_le_mul_of_nonneg_right t2 k0.le]
        have b : ‖w‖ ^ 2 / κ ≤ ‖w‖ ^ 2 / u ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [hu.uk, sq_nonneg u])
        linarith
      have := mul_le_mul r3 e (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial) A0)
      rw [hB]
      refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    have c3 : ‖d * (l * Fs ρ ζ 0 g)‖ ≤ A * B := by
      rw [norm_mul, hd]
      split_ifs with n0
      · rw [norm_one, one_mul]
        refine F1.trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ A0
        rw [hB, n0, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
        exact r1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
      · rw [norm_zero, zero_mul]; positivity
    have e : (Fs ρ ζ n w + l * Fs ρ ζ n (w + g)) / (1 + l * Fs ρ ζ 0 g) - d
        = ((Fs ρ ζ n w - d) + l * Fs ρ ζ n (w + g) - d * (l * Fs ρ ζ 0 g))
          / (1 + l * Fs ρ ζ 0 g) := by
      field_simp
      ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add c1 c2)) c3).trans ?_
    have goal : K1 κ M * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) = 432 * Real.exp 3 * A * B := by
      unfold K1; rw [← hA, hB]; ring
    rw [goal]
    have e3 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have f := mul_le_mul_of_nonneg_right e3 (mul_nonneg A0 B0)
    have := mul_le_mul_of_nonneg_left F3 (show 0 ≤ 432 * Real.exp 3 * A * B by positivity)
    have := mul_nonneg A0 B0
    linarith

end Centred

end

end BoundedDegree.Local.Core.Shift
