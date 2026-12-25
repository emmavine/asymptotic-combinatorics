module

public import BoundedDegree.Local.Core.Defs

@[expose] public section

/-!
# Piece K, first part: the integrand of `J_C` away from the two zones (Proposition XVII.5)

Generalisation of `Local/Zones/Bulk.lean` to the graph `G[C]`, `C = Sᶜ`, with the per-site
measures `Λ_v` (`Core.dB`). The sites with `l v = 0` are treated as the common measure perturbed
by `o(1)`; the sites of `S` and those with `l v ≠ 0` (at most `(a + 1) |S|`) are bounded crudely.
-/

namespace BoundedDegree.Local.Core.KZones

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree BoundedDegree.Local
  BoundedDegree.Local.Boundary BoundedDegree.Local.Polymers BoundedDegree.Local.Zones
  BoundedDegree.Local.Core Filter
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

lemma arc_univ : arc.real Set.univ = 2 * π := by
  unfold arc
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
  ring

lemma norm_denom {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (φ : ℝ) : ‖denom p (circ φ)‖ ≤ 1 := by
  unfold denom
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circ, mul_one, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg hp]
  linarith

/-- `∫ (q + p z)^d z^{-h} = 2π θ(p, d, h)`. -/
lemma mass (p : ℝ) (d h : ℕ) :
    ∫ φ, denom p (circ φ) ^ d * (circ φ)⁻¹ ^ h ∂arc = 2 * π * (theta p d h : ℂ) := by
  have e : ∀ φ : ℝ, denom p (circ φ) ^ d * (circ φ)⁻¹ ^ h
      = ∑ k ∈ range (d + 1), ((p:ℂ) ^ k * ((1 - p : ℝ) : ℂ) ^ (d - k) * (d.choose k : ℂ))
          * (circ φ ^ k * (circ φ)⁻¹ ^ h) := by
    intro φ
    unfold denom
    rw [add_comm, add_pow, sum_mul]
    exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have i : ∀ k ∈ range (d + 1), Integrable (fun φ => ((p:ℂ) ^ k * ((1 - p : ℝ) : ℂ) ^ (d - k)
      * (d.choose k : ℂ)) * (circ φ ^ k * (circ φ)⁻¹ ^ h)) arc := by
    intro k _
    unfold arc
    exact (continuous_const.mul ((continuous_circ.pow k).mul
      ((continuous_circ.inv₀ circ_ne_zero).pow h))).integrableOn_Ioc
  simp only [e]
  rw [integral_finsetSum _ i]
  simp only [integral_const_mul, integral_character, mul_ite, mul_zero]
  rw [sum_ite_eq' (range (d + 1)) h]
  unfold theta
  split_ifs with m
  · push_cast; ring
  · rw [mem_range] at m
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The inverse of the uniform lower bound of `θ_v`. -/
def PS (Δ : ℕ) : ℝ := (4:ℝ) ^ Δ * Δ.factorial * Real.exp (2 * Δ)

lemma one_le_PS (Δ : ℕ) : 1 ≤ PS Δ := by
  unfold PS
  have h1 : (1:ℝ) ≤ 4 ^ Δ := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ Δ.factorial := by exact_mod_cast Δ.factorial_pos
  have h3 : (1:ℝ) ≤ Real.exp (2 * Δ) := Real.one_le_exp (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

lemma theta_lower {Δ j a d h : ℕ} (ha : 1 ≤ a) (haΔ : a ≤ Δ) (hj : 4 * a ≤ j) (hd : d ≤ j)
    (hd2 : j ≤ 2 * d) (hh : h ≤ a) : 1 ≤ PS Δ * theta (a / j) d h := by
  have j0 : 0 < j := by omega
  have j0' : (0:ℝ) < j := by exact_mod_cast j0
  have hp0 : (0:ℝ) ≤ a / j := by positivity
  have hp4 : (a:ℝ) / j ≤ 1 / 4 := by
    rw [div_le_iff₀ j0']
    have : (4:ℝ) * a ≤ j := by exact_mod_cast hj
    linarith
  have hhΔ : h ≤ Δ := hh.trans haΔ
  have c1 : (1 / 4 : ℝ) ^ Δ / Δ.factorial ≤ (d.choose h : ℝ) * ((a:ℝ) / j) ^ h := by
    have h1 := Nat.pow_le_choose (α := ℝ) h d
    have h2 : (j:ℝ) / 4 ≤ ((d + 1 - h : ℕ) : ℝ) := by
      have : j ≤ 4 * (d + 1 - h) := by omega
      have : (j:ℝ) ≤ 4 * ((d + 1 - h : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h3 : ((j:ℝ) / 4) ^ h / h.factorial ≤ (d.choose h : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)).trans h1
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hp0 h)
    refine le_trans ?_ h4
    have e : ((j:ℝ) / 4) ^ h / h.factorial * ((a:ℝ) / j) ^ h = ((a:ℝ) / 4) ^ h / h.factorial := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 2
      field_simp
    rw [e]
    refine div_le_div₀ (by positivity) ?_ (by exact_mod_cast h.factorial_pos)
      (by exact_mod_cast Nat.factorial_le hhΔ)
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hhΔ).trans
      (pow_le_pow_left₀ (by norm_num) ?_ _)
    have : (1:ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have c2 : Real.exp (-(2 * Δ)) ≤ (1 - (a:ℝ) / j) ^ (d - h) := by
    set p : ℝ := a / j with hp
    have q1 : Real.exp (-(2 * p)) ≤ 1 - p := by
      have h1 := Real.add_one_le_exp (2 * p)
      have h2 : 1 ≤ (1 - p) * Real.exp (2 * p) := by
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - p by linarith)
        have h4 : 0 ≤ p * (1 - 2 * p) := mul_nonneg hp0 (by linarith)
        nlinarith
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact h2
    refine le_trans ?_ (pow_le_pow_of_le_one (by linarith) (by linarith) (show d - h ≤ j by omega))
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le q1 _)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have e : (j:ℝ) * -(2 * p) = -(2 * a) := by rw [hp]; field_simp
    rw [e]
    have : (a:ℝ) ≤ Δ := by exact_mod_cast haΔ
    linarith
  have m := mul_le_mul c1 c2 (Real.exp_pos _).le (by positivity)
  have P0 : 0 ≤ PS Δ := le_trans zero_le_one (one_le_PS Δ)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m P0)
  unfold PS
  rw [Real.exp_neg, div_pow, one_pow]
  field_simp

lemma norm_dens_le {p P : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {d h : ℕ} (hθ : 1 ≤ P * theta p d h)
    (P0 : 0 ≤ P) (φ : ℝ) : ‖dens p d h φ‖ ≤ P / (2 * π) := by
  have t0 : 0 < theta p d h := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos P0 (not_lt.1 c)
    linarith
  unfold dens
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ‖denom p (circ φ)‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_denom hp hp1 φ)
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * π by positivity)
  have h3 := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 2 * π by positivity)
  refine h2.trans (le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq (by ring))))

lemma norm_dB_le {Δ j a : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (l : Fin N → ℕ)
    (ha : 1 ≤ a) (haΔ : a ≤ Δ) (hj : 4 * a ≤ j) (hr : ∀ v ∉ S, 2 * rdeg G S v ≤ j) (v : Fin N) (φ : ℝ) :
    ‖dB G S j a l v φ‖ ≤ PS Δ / (2 * π) := by
  have j0' : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hp0 : (0:ℝ) ≤ a / j := by positivity
  have hp1 : (a:ℝ) / j ≤ 1 := by
    rw [div_le_one j0']; exact_mod_cast (by omega : a ≤ j)
  have P0 : 0 ≤ PS Δ := le_trans zero_le_one (one_le_PS Δ)
  unfold dB
  split_ifs with h
  · refine norm_dens_le hp0 hp1 ?_ P0 φ
    have : theta ((a:ℝ) / j) 0 0 = 1 := by simp [theta]
    rw [this, mul_one]; exact one_le_PS Δ
  · have := hr v h
    exact norm_dens_le hp0 hp1 (theta_lower ha haΔ hj (by omega) (by omega) (by omega)) P0 φ

lemma continuous_dens' {p : ℝ} (d h : ℕ) : Continuous (dens p d h) := by
  unfold dens
  refine Continuous.div_const (Continuous.mul ?_ ((continuous_circ.inv₀ circ_ne_zero).pow _)) _
  exact (by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
    Continuous fun φ => denom p (circ φ)).pow _

lemma continuous_dB {j a : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (l : Fin N → ℕ)
    (_hp2 : (a : ℝ) / j < 1 / 2) (v : Fin N) : Continuous (dB G S j a l v) := by
  unfold dB
  split_ifs <;> exact continuous_dens' _ _

set_option maxHeartbeats 1000000 in
/-- Removing `r` neighbours changes `ψ` very little when `p r` is small. -/
lemma pert {Δ j a r : ℕ} (ha : 1 ≤ a) (haΔ : a ≤ Δ) (hj : 4 * a ≤ j) (hr : 2 * r ≤ j) (x : ℝ)
    (cX : Continuous (Xi j a)) {E : ℝ} (E0 : 0 ≤ E) (ex : ∀ φ, ‖cexp (x * Xi j a φ)‖ ≤ E) :
    ‖(∫ φ, dens (a / j) (j - r) a φ * cexp (x * Xi j a φ) ∂arc) - psi j a x‖
      ≤ 2 * ((a:ℝ) / j * r) * (E * PS Δ * (1 + PS Δ)) := by
  have j0' : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = a / j := ⟨_, rfl⟩
  have hp0 : (0:ℝ) ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one j0']; exact_mod_cast (by omega : a ≤ j)
  have P1' := one_le_PS Δ
  have P0 : 0 ≤ PS Δ := le_trans zero_le_one P1'
  have t1 := theta_lower (Δ := Δ) (j := j) (a := a) (d := j) (h := a) ha haΔ hj le_rfl (by omega) le_rfl
  have t2 := theta_lower (Δ := Δ) (j := j) (a := a) (d := j - r) (h := a) ha haΔ hj (by omega) (by omega)
    le_rfl
  rw [← hp] at t1 t2
  rw [← hp]
  set th : ℝ := theta p j a with hth
  set th' : ℝ := theta p (j - r) a with hth'
  have pos : ∀ t : ℝ, 1 ≤ PS Δ * t → 0 < t := fun t h => by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos P0 (not_lt.1 c)
    linarith
  have th0 := pos _ t1
  have th0' := pos _ t2
  set f : ℕ → ℝ → ℂ := fun d φ => denom p (circ φ) ^ d * (circ φ)⁻¹ ^ a with hf
  have cf : ∀ d, Continuous (f d) := fun d =>
    ((by unfold denom; exact continuous_const.add (continuous_const.mul continuous_circ) :
      Continuous fun φ => denom p (circ φ)).pow _).mul ((continuous_circ.inv₀ circ_ne_zero).pow _)
  have dist : ∀ φ, ‖f (j - r) φ - f j φ‖ ≤ 2 * (p * r) := by
    intro φ
    set y := denom p (circ φ) with hy
    have ny : ‖y‖ ≤ 1 := norm_denom hp0 hp1 φ
    have y1 : ‖1 - y‖ ≤ 2 * p := by
      have e : 1 - y = (p:ℂ) * (1 - circ φ) := by rw [hy]; unfold denom; push_cast; ring
      rw [e, norm_mul, Complex.norm_of_nonneg hp0, mul_comm 2]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hp0
      rw [norm_one, norm_circ]; norm_num
    have geo : ∀ n : ℕ, ‖1 - y ^ n‖ ≤ n * ‖1 - y‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : 1 - y ^ (n + 1) = (1 - y ^ n) + y ^ n * (1 - y) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        have := mul_le_of_le_one_left (norm_nonneg (1 - y)) (pow_le_one₀ (n := n) (norm_nonneg y) ny)
        push_cast
        linarith
    have e : f (j - r) φ - f j φ = y ^ (j - r) * (1 - y ^ r) * (circ φ)⁻¹ ^ a := by
      have : y ^ j = y ^ (j - r) * y ^ r := by rw [← pow_add]; congr 1; omega
      simp only [hf, ← hy, this]; ring
    rw [e, norm_mul, norm_mul, norm_pow (circ φ)⁻¹, norm_inv, norm_circ, inv_one, one_pow, mul_one,
      norm_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ny)).trans
      ((geo r).trans ?_)
    refine (mul_le_mul_of_nonneg_left y1 (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  have i : ∀ g : ℝ → ℂ, Continuous g → Integrable g arc := fun g cg => by
    unfold arc; exact cg.integrableOn_Ioc
  have ce : Continuous fun φ => cexp (x * Xi j a φ) :=
    Complex.continuous_exp.comp (continuous_const.mul cX)
  have dth : |th - th'| ≤ 2 * (p * r) := by
    have h1 : ‖(∫ φ, f (j - r) φ ∂arc) - ∫ φ, f j φ ∂arc‖ ≤ 2 * (p * r) * (2 * π) := by
      rw [← integral_sub (i _ (cf _)) (i _ (cf _)), ← arc_univ]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall dist)
    simp only [hf, mass] at h1
    rw [← hth, ← hth'] at h1
    have e : (2:ℂ) * π * (th' : ℂ) - 2 * π * (th : ℂ) = ((2 * π * (th' - th) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
      mul_comm (2 * (p * r))] at h1
    rw [abs_sub_comm]
    exact le_of_mul_le_mul_left h1 (by positivity)
  set I' := ∫ φ, f (j - r) φ * cexp (x * Xi j a φ) ∂arc with hI'
  set I := ∫ φ, f j φ * cexp (x * Xi j a φ) ∂arc with hI
  have dI : ‖I' - I‖ ≤ 2 * (p * r) * E * (2 * π) := by
    have ic : ∀ d, Integrable (fun φ => f d φ * cexp (x * Xi j a φ)) arc := fun d =>
      i (fun φ => f d φ * cexp (x * Xi j a φ)) ((cf d).mul ce)
    have es := integral_sub (ic (j - r)) (ic j)
    rw [hI', hI, ← es, ← arc_univ]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun φ => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul (dist φ) (ex φ) (norm_nonneg _) (by positivity)
  have nI : ‖I‖ ≤ E * (2 * π) := by
    rw [hI, ← arc_univ]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun φ => ?_)
    have h1 : ‖f j φ‖ ≤ 1 := by
      simp only [hf]
      rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_circ, inv_one, one_pow, mul_one]
      exact pow_le_one₀ (norm_nonneg _) (norm_denom hp0 hp1 φ)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (ex φ)
  have eq : ∀ d, ∫ φ, dens p d a φ * cexp (x * Xi j a φ) ∂arc
      = (∫ φ, f d φ * cexp (x * Xi j a φ) ∂arc) / ((2 * π * theta p d a : ℝ) : ℂ) := by
    intro d
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    unfold dens
    simp only [hf]
    ring
  have epsi : psi j a x = I / ((2 * π * th : ℝ) : ℂ) := by
    have e1 : psi j a x = ∫ φ, dens p j a φ * cexp (x * Xi j a φ) ∂arc := by rw [hp]; rfl
    rw [e1]
    exact eq j
  rw [eq (j - r), epsi, ← hth', ← hI']
  have π0 := Real.pi_pos
  have c1 : ((2 * π * th : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0:ℝ) < 2 * π * th by positivity).ne'
  have c2 : ((2 * π * th' : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0:ℝ) < 2 * π * th' by positivity).ne'
  have id : I' / ((2 * π * th' : ℝ) : ℂ) - I / ((2 * π * th : ℝ) : ℂ)
      = (I' - I) / ((2 * π * th' : ℝ) : ℂ)
        + I / ((2 * π * th : ℝ) : ℂ) * (((th - th') / th' : ℝ) : ℂ) := by
    have c3 : (th' : ℂ) ≠ 0 := by exact_mod_cast th0'.ne'
    have c4 : (th : ℂ) ≠ 0 := by exact_mod_cast th0.ne'
    have c5 : (π : ℂ) ≠ 0 := by exact_mod_cast π0.ne'
    push_cast
    field_simp
    ring
  have inv' : 1 / th' ≤ PS Δ := by rw [div_le_iff₀ th0']; exact t2
  have inv : 1 / th ≤ PS Δ := by rw [div_le_iff₀ th0]; exact t1
  have pr0 : 0 ≤ p * r := mul_nonneg hp0 (Nat.cast_nonneg _)
  have a1 : ‖(I' - I) / ((2 * π * th' : ℝ) : ℂ)‖ ≤ 2 * (p * r) * E * PS Δ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 2 * (p * r) * E * (2 * π) by positivity)
    rw [mul_one] at h1
    exact dI.trans (h1.trans (le_of_eq (by ring)))
  have a2 : ‖I / ((2 * π * th : ℝ) : ℂ)‖ ≤ E * PS Δ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ E * (2 * π) by positivity)
    rw [mul_one] at h1
    exact nI.trans (h1.trans (le_of_eq (by ring)))
  have a3 : ‖(((th - th') / th' : ℝ) : ℂ)‖ ≤ 2 * (p * r) * PS Δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos th0', div_eq_mul_one_div]
    exact mul_le_mul dth inv' (by positivity) (by positivity)
  rw [id]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add a1 (mul_le_mul a2 a3 (norm_nonneg _) (by positivity))).trans (le_of_eq (by ring))

/-- The integrand of `J_C`, with shifted variables and a bounded factor `g` at the site `w`. -/
def IbS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (l : Fin N → ℕ) (x s : ℝ) (w : Fin N)
    (g : ℝ → ℂ) (φ : Fin N → ℝ) : ℂ :=
  (∏ v, dB G S j a l v (φ v))
    * cexp (x * (∑ v, if v ∈ S then 0 else zs j a s (φ v))
        - (∑ v, if v ∈ S then 0 else zs j a s (φ v)) ^ 2 / (2 * N))
    * (∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (xiS S j a φ) e / j)) * g (φ w)

/-- The kernel `A/j - 11ᵀ/N` restricted to `C`. -/
def QS (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (u v : Fin N) : ℝ :=
  if u ∈ S ∨ v ∈ S then 0 else Polymers.Bm G j u v

lemma QS_op (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) {j : ℕ} (h : SmallNorm j rho0 G Sᶜ)
    (x : Fin N → ℂ) : ∑ u, ‖∑ v, (QS G S j u v : ℂ) * x v‖ ^ 2
      ≤ ((j:ℝ) ^ (-rho0)) ^ 2 * ∑ v, ‖x v‖ ^ 2 := by
  set δ : ℝ := (j:ℝ) ^ (-rho0) with hδ
  have δ0 : 0 ≤ δ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have real : ∀ y : Fin N → ℝ, ∑ u, (∑ v, QS G S j u v * y v) ^ 2 ≤ δ ^ 2 * ∑ v, y v ^ 2 := by
    intro y
    set r : Fin N → ℝ := fun u => ∑ v, QS G S j u v * y v with hr
    have e : ∑ u, r u ^ 2
        = ∑ u ∈ Sᶜ, ∑ v ∈ Sᶜ, r u * (G.adjMatrix ℝ u v / j - 1 / N) * y v := by
      have e1 : ∀ u, r u ^ 2 = if u ∈ Sᶜ
          then ∑ v ∈ Sᶜ, r u * (G.adjMatrix ℝ u v / j - 1 / N) * y v else 0 := by
        intro u
        split_ifs with hu
        · rw [mem_compl] at hu
          have e2 : r u = ∑ v ∈ Sᶜ, (G.adjMatrix ℝ u v / j - 1 / N) * y v := by
            simp only [hr]
            rw [← sum_subset (subset_univ Sᶜ)]
            · refine sum_congr rfl fun v hv => ?_
              rw [mem_compl] at hv
              simp only [QS, Polymers.Bm, Matrix.of_apply, hu, hv, or_self, if_false, SimpleGraph.adjMatrix_apply]
            · intro v _ hv
              rw [mem_compl, not_not] at hv
              simp only [QS, hv, or_true, if_true, zero_mul]
          rw [sq]
          conv_lhs => arg 2; rw [e2]
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by ring
        · rw [mem_compl, not_not] at hu
          have : r u = 0 := by
            simp only [hr]
            exact sum_eq_zero fun v _ => by simp only [QS, hu, true_or, if_true, zero_mul]
          rw [this]; ring
      rw [sum_congr rfl fun u _ => e1 u, sum_ite_mem, univ_inter]
    have b := (le_abs_self _).trans (h r y)
    rw [← e, ← hδ] at b
    have s1 : Real.sqrt (∑ u ∈ Sᶜ, r u ^ 2) ≤ Real.sqrt (∑ u, r u ^ 2) :=
      Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    have s2 : Real.sqrt (∑ u ∈ Sᶜ, y u ^ 2) ≤ Real.sqrt (∑ u, y u ^ 2) :=
      Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    have R0 : 0 ≤ ∑ u, r u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have Y0 : 0 ≤ ∑ u, y u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have b' := b.trans (mul_le_mul (mul_le_mul_of_nonneg_left s1 δ0) s2 (Real.sqrt_nonneg _)
      (mul_nonneg δ0 (Real.sqrt_nonneg _)))
    set R := Real.sqrt (∑ u, r u ^ 2) with hR
    set Y := Real.sqrt (∑ u, y u ^ 2) with hY
    have R2 : R ^ 2 = ∑ u, r u ^ 2 := Real.sq_sqrt R0
    have Y2 : Y ^ 2 = ∑ u, y u ^ 2 := Real.sq_sqrt Y0
    have Rn : 0 ≤ R := Real.sqrt_nonneg _
    have Yn : 0 ≤ Y := Real.sqrt_nonneg _
    rw [← R2] at b'
    have : R ≤ δ * Y := by
      rcases eq_or_lt_of_le Rn with h0 | h0
      · rw [← h0]; exact mul_nonneg δ0 Yn
      · refine le_of_mul_le_mul_left ?_ h0
        rw [← sq]
        exact b'.trans (le_of_eq (by ring))
    have := pow_le_pow_left₀ Rn this 2
    rw [mul_pow, R2, Y2] at this
    exact this
  have sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have re : ∀ u, (∑ v, (QS G S j u v : ℂ) * x v).re = ∑ v, QS G S j u v * (x v).re := fun u => by
    rw [Complex.re_sum]; exact sum_congr rfl fun v _ => Complex.re_ofReal_mul _ _
  have im : ∀ u, (∑ v, (QS G S j u v : ℂ) * x v).im = ∑ v, QS G S j u v * (x v).im := fun u => by
    rw [Complex.im_sum]; exact sum_congr rfl fun v _ => Complex.im_ofReal_mul _ _
  simp only [sq, re, im]
  rw [sum_add_distrib, sum_add_distrib, mul_add]
  exact add_le_add (real _) (real _)

lemma QS_symm (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j : ℕ) (u v : Fin N) :
    (QS G S j u v : ℂ) = (QS G S j v u : ℂ) := by
  have h := (Polymers.Bm_herm G j).apply u v
  rw [star_trivial] at h
  unfold QS
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, h]

/-- The Gaussian identity for the integrand. -/
lemma IbS_eq (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) (j a : ℕ) (l : Fin N → ℕ) (x s : ℝ)
    (w : Fin N) (g : ℝ → ℂ) {δ : ℝ} (δ0 : 0 < δ) (φ : Fin N → ℝ) :
    IbS G S j a l x s w g φ = ∑ E' ∈ (GC G S).edgeFinset.powerset, ∫ y,
      (∏ v, dB G S j a l v (φ v) * cexp (x * (if v ∈ S then 0 else zs j a s (φ v))
          + (if v ∈ S then 0 else zs j a s (φ v)) * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v)
          * (if v = w then g (φ v) else 1))
        * ∏ e ∈ E', gam (GC G S) j a s e φ ∂(πy N) := by
  set z : Fin N → ℂ := fun v => if v ∈ S then 0 else zs j a s (φ v) with hz
  have zz : ∀ v, (if v ∈ S then 0 else zs j a s (φ v)) = z v := fun v => rfl
  simp only [zz]
  set c : ℂ := (∏ v, dB G S j a l v (φ v)) * cexp (x * ∑ v, z v) * g (φ w) with hc
  have e1 : ∀ E' y, (∏ v, dB G S j a l v (φ v) * cexp (x * z v + z v
        * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v) * (if v = w then g (φ v) else 1))
        * (∏ e ∈ E', gam (GC G S) j a s e φ)
      = c * (∏ e ∈ E', gam (GC G S) j a s e φ)
        * cexp (∑ v, z v * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v) := by
    intro E' y
    have p1 : ∏ v, (if v = w then g (φ v) else 1) = g (φ w) := by
      rw [prod_ite_eq' univ w (fun v => g (φ v)), if_pos (mem_univ _)]
    rw [prod_mul_distrib, prod_mul_distrib, p1]
    have p2 : ∏ v, cexp (x * z v + z v * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v)
        = cexp (x * ∑ v, z v) * cexp (∑ v, z v * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v) := by
      rw [← Complex.exp_sum, sum_add_distrib, ← mul_sum, Complex.exp_add]
    rw [p2, hc]
    ring
  have e2 : ∀ E' : Finset (Sym2 (Fin N)), (fun y => (∏ v, dB G S j a l v (φ v) * cexp (x * z v + z v
        * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v) * (if v = w then g (φ v) else 1))
        * (∏ e ∈ E', gam (GC G S) j a s e φ))
      = fun y => c * (∏ e ∈ E', gam (GC G S) j a s e φ)
        * cexp (∑ v, z v * wr univ δ (fun u v => (QS G S j u v : ℂ)) y v) := fun E' => funext (e1 E')
  simp only [e2, integral_const_mul, realise univ δ0 (QS_symm G S j) z]
  have qe : ∑ u, ∑ v, (QS G S j u v : ℂ) * z u * z v
      = 2 * (∑ e ∈ (GC G S).edgeFinset, edgeW z e) / j - (∑ v, z v) ^ 2 / N := by
    rw [← quad_Bm (GC G S) j z]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ S
    · have : z u = 0 := by simp only [hz, if_pos hu]
      rw [this]; ring
    by_cases hv : v ∈ S
    · have : z v = 0 := by simp only [hz, if_pos hv]
      rw [this]; ring
    have e : QS G S j u v = Polymers.Bm (GC G S) j u v := by
      simp only [QS, hu, hv, or_self, if_false, Polymers.Bm, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
      have : (GC G S).Adj u v ↔ G.Adj u v := ⟨fun h => h.1, fun h => ⟨h, hu, hv⟩⟩
      simp only [this]
    rw [e]
  rw [← sum_mul, ← mul_sum, ← prod_one_add, qe]
  have edge : ∀ e ∈ (GC G S).edgeFinset, edgeW (xiS S j a φ) e = edgeW (fun v => Xi j a (φ v)) e
      ∧ edgeW z e = edgeW (fun v => zs j a s (φ v)) e := by
    intro e he
    have out : ∀ v ∈ e, v ∉ S := by
      intro v hv
      induction e using Sym2.ind with
      | _ p q =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact he.2.1
        · exact he.2.2
    refine ⟨prod_congr rfl fun v _ => ?_, prod_congr rfl fun v _ => ?_⟩
    · split_ifs with m
      · simp only [xiS, if_neg (out v m), Xi]
      · rfl
    · split_ifs with m
      · simp only [hz, if_neg (out v m)]
      · rfl
  have p3 : ∏ e ∈ (GC G S).edgeFinset, (1 + gam (GC G S) j a s e φ)
      = (∏ e ∈ (GC G S).edgeFinset, (1 + edgeW (xiS S j a φ) e / j))
        * cexp (-((∑ e ∈ (GC G S).edgeFinset, edgeW z e) / j)) := by
    have : ∀ e ∈ (GC G S).edgeFinset, 1 + gam (GC G S) j a s e φ
        = (1 + edgeW (xiS S j a φ) e / j) * cexp (-(edgeW z e / j)) := by
      intro e he
      unfold gam
      rw [if_pos he, add_sub_cancel, (edge e he).1, (edge e he).2]
    rw [prod_congr rfl this, prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib, ← sum_div]
  have p4 : cexp (x * (∑ v, z v) - (∑ v, z v) ^ 2 / (2 * N))
      = cexp (x * ∑ v, z v) * cexp (-((∑ e ∈ (GC G S).edgeFinset, edgeW z e) / j))
        * cexp ((1 / 2) * (2 * (∑ e ∈ (GC G S).edgeFinset, edgeW z e) / j - (∑ v, z v) ^ 2 / N)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  unfold IbS
  simp only [zz]
  rw [p3, p4, hc]
  ring

set_option maxHeartbeats 2000000 in
/-- **Proposition XVII.5**, on `G[C]` with the modified demands. -/
lemma bulkS (Δ : ℕ) {c B : ℝ} (c0 : 0 < c) (B0 : 0 ≤ B) :
    ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a → ∀ G ∈ regs N j,
      ∀ S : Finset (Fin N), Clean j rho0 G S → ∀ l : Fin N → ℕ, Adm S a l →
      ∀ x : ℝ, c ≤ |x| → c ≤ |x + 2 * √a| → |x| ≤ B → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∀ (w : Fin N) (g : ℝ → ℂ), Continuous g → (∀ φ, ‖g φ‖ ≤ 1) →
      Real.exp (-(N * x ^ 2 / 2)) * ‖∫ φ, IbS G S j a l x s w g φ ∂(Measure.pi fun _ => arc)‖
        ≤ Real.exp (-(κ * N)) := by
  obtain ⟨κ0', κ0p, J1, hfar⟩ := far_bound Δ c0 B0
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (κ0' / 2) (1 / 6) := ⟨_, rfl⟩
  have κp : 0 < κ := by rw [hκ]; exact lt_min (by linarith) (by norm_num)
  have κ6 : κ ≤ 1 / 6 := by rw [hκ]; exact min_le_right _ _
  have κle : κ ≤ κ0' / 2 := by rw [hκ]; exact min_le_left _ _
  obtain ⟨R0', hR0'⟩ : ∃ R : ℝ, R = Polymers.R0 Δ := ⟨_, rfl⟩
  have R00 : 0 ≤ R0' := by rw [hR0']; exact R0_nonneg Δ
  obtain ⟨R1, hR1⟩ : ∃ R : ℝ, R = R0' + 1 := ⟨_, rfl⟩
  have R10 : 0 ≤ R1 := by linarith
  obtain ⟨Cc, hCc⟩ : ∃ C : ℝ, C = 24 * (Δ:ℝ) ^ 2 := ⟨_, rfl⟩
  have Cc0 : 0 ≤ Cc := by rw [hCc]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = PS Δ := ⟨_, rfl⟩
  have P1' : 1 ≤ P := by rw [hP]; exact one_le_PS Δ
  have P0 : 0 ≤ P := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (B * R1) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (5 * P * E + 1) * R1 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; have := mul_nonneg P0 E0.le; positivity
  have CR1 : R1 ≤ C := by
    rw [hC]
    exact le_mul_of_one_le_left R10 (by have := mul_nonneg P0 E0.le; linarith)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 / 2 * (P * E + 1) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; have := mul_nonneg P0 E0.le; linarith
  obtain ⟨Cg, hCg⟩ : ∃ C : ℝ, C = 3 * R0' ^ 4 + 16 * R1 * Cc := ⟨_, rfl⟩
  have Cg0 : 0 ≤ Cg := by rw [hCg]; positivity
  have r0 : (0:ℝ) < rho0 / 2 := by norm_num [rho0]
  have r6 : (0:ℝ) < 6 * rho0 := by norm_num [rho0]
  have r60 : (0:ℝ) < 60 * rho0 := by norm_num [rho0]
  have ev : ∀ᶠ j : ℕ in atTop, J1 ≤ j ∧ 4 * Δ + 1 ≤ j ∧ Cc ≤ (j:ℝ) ∧ B * Cc ≤ (j:ℝ)
      ∧ R0' ^ 2 ≤ (j:ℝ) ∧ 2 * R1 * Cc ≤ (j:ℝ) ∧ 2 * (B * Cc) * P * E / κ ≤ (j:ℝ)
      ∧ A ^ 2 * Cg * 4 / κ ≤ (j:ℝ) ∧ (9 * C ^ 2 / 4 + 2) * (j:ℝ) ^ (-(rho0 / 2)) ≤ κ / 4
      ∧ (1:ℝ) * (j:ℝ) ^ (-(6 * rho0)) ≤ 1 / 2
      ∧ (2 * Δ * E * P * (1 + P)) * (j:ℝ) ^ (-(6 * rho0)) ≤ κ0'
      ∧ ((Δ + 1) * Real.log A) * (j:ℝ) ^ (-(60 * rho0)) ≤ κ / 4 := by
    have t : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop J1, eventually_ge_atTop (4 * Δ + 1), t.eventually_ge_atTop Cc,
      t.eventually_ge_atTop (B * Cc), t.eventually_ge_atTop (R0' ^ 2), t.eventually_ge_atTop (2 * R1 * Cc),
      t.eventually_ge_atTop (2 * (B * Cc) * P * E / κ), t.eventually_ge_atTop (A ^ 2 * Cg * 4 / κ),
      ev_le (9 * C ^ 2 / 4 + 2) (c := rho0 / 2) (ε := κ / 4) r0 (by positivity),
      ev_le 1 (c := 6 * rho0) (ε := 1 / 2) r6 (by norm_num),
      ev_le (2 * Δ * E * P * (1 + P)) (c := 6 * rho0) (ε := κ0') r6 κ0p,
      ev_le ((Δ + 1) * Real.log A) (c := 60 * rho0) (ε := κ / 4) r60 (by positivity)]
      with j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 ev
  obtain ⟨N1, hN1⟩ := bN_large J0
  refine ⟨κ, κp, max N1 ⌈4 * A / κ⌉₊, fun N hN j a hR G hG S hS l hl x x1 x2 x3 s s0 s1 w g cg g1 => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  have hj := hJ0 j (by exact_mod_cast hN1 N (le_trans (le_max_left _ _) hN) j hbj)
  obtain ⟨hJ1, h4Δ, hjCc, hjBCc, hjR, hjRC, hjsmall, hjg, hjrho, hj6, hjpert, hjbad⟩ := hj
  obtain ⟨hlS, hla, hlsum, -⟩ := hl
  have hreg : IsRegular G j := (mem_filter.1 hG).2
  have j0 : 0 < j := by omega
  have j0' : (0:ℝ) < j := by exact_mod_cast j0
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast j0
  have h4a : 4 * a ≤ j := by omega
  have p2 : (a:ℝ) / j < 1 / 2 := by
    have : (4:ℝ) * a ≤ j := by exact_mod_cast h4a
    have : (1:ℝ) ≤ a := by exact_mod_cast ha1
    rw [div_lt_iff₀ j0']; linarith
  have h0 : Loc0 Δ j a 0 :=
    { a1 := ha1
      aΔ := haΔ
      aj := h4a
      x1 := by norm_num
      ψ := by
        have : psi j a ((0:ℝ):ℂ) = 1 := by
          have := mom_zero (j := j) (a := a) ha1 (by omega)
          unfold psi
          simpa [mom] using this
        rw [this, sub_self, norm_zero]; norm_num }
  have hX : ∀ φ, ‖Xi j a φ‖ ≤ R0' := fun φ => by rw [hR0']; exact Xi_le h0 φ
  have hp0 : (0:ℝ) ≤ a / j := by positivity
  have hp1 : (a:ℝ) / j ≤ 1 := by linarith
  have rd : ∀ v ∉ S, (rdeg G S v : ℝ) ≤ (j:ℝ) * (j:ℝ) ^ (-(6 * rho0)) := by
    intro v hv
    refine (hS.deg v hv).trans (le_of_eq ?_)
    rw [sub_eq_add_neg, Real.rpow_add j0', Real.rpow_one]
  have rd2 : ∀ v ∉ S, 2 * rdeg G S v ≤ j := by
    intro v hv
    have h1 := mul_le_mul_of_nonneg_left hj6 j0'.le
    rw [one_mul] at h1
    have h2 := (rd v hv).trans h1
    have : (2:ℝ) * rdeg G S v ≤ j := by linarith
    exact_mod_cast this
  have dle : ∀ v φ, ‖dB G S j a l v φ‖ ≤ P / (2 * π) := by
    intro v φ
    rw [hP]
    exact norm_dB_le G S l ha1 haΔ h4a (fun v hv => rd2 v hv) v φ
  have cd : ∀ v, Continuous (dB G S j a l v) := continuous_dB G S l p2
  have dS : ∀ v ∈ S, ∫ φ, ‖dB G S j a l v φ‖ ∂arc ≤ 1 := by
    intro v hv
    have e : (fun φ => ‖dB G S j a l v φ‖) = fun _ => 1 / (2 * π) := by
      funext φ
      unfold dB dens theta
      rw [if_pos hv]
      simp [Real.norm_of_nonneg Real.pi_pos.le]
    rw [e, integral_const, arc_univ, smul_eq_mul]
    exact le_of_eq (by have := Real.pi_ne_zero; field_simp)
  have chl : ∀ φ, ‖chi j a φ‖ ≤ Cc / j := by
    intro φ
    refine (chi_le ha1 h4a φ).trans (div_le_div_of_nonneg_right ?_ j0'.le)
    rw [hCc]
    have : (a:ℝ) ≤ Δ := by exact_mod_cast haΔ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2) (by norm_num)
  have Xz : ∀ φ, ‖Xi j a φ - zs j a s φ‖ ≤ Cc / j := by
    intro φ
    unfold zs
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0]
    exact (mul_le_of_le_one_left (norm_nonneg _) s1).trans (chl φ)
  have hz : ∀ φ, ‖zs j a s φ‖ ≤ R1 := by
    intro φ
    have h1 : Cc / j ≤ 1 := by rw [div_le_one j0']; exact hjCc
    have h2 := norm_le_norm_add_norm_sub' (zs j a s φ) (Xi j a φ)
    rw [norm_sub_rev] at h2
    linarith [hX φ, Xz φ]
  have cX : Continuous (Xi j a) := continuous_xi p2
  have cz : Continuous (zs j a s) := continuous_zs p2 s
  have cch : Continuous (chi j a) := continuous_chi p2
  -- the Gaussian representation
  set δ : ℝ := (j:ℝ) ^ (-rho0) with hδ
  have δ0 : 0 < δ := Real.rpow_pos_of_pos j0' _
  set sq : ℝ := (j:ℝ) ^ (-(rho0 / 2)) with hsq
  have sq0 : 0 < sq := Real.rpow_pos_of_pos j0' _
  have sq2 : sq ^ 2 = δ := by
    rw [hsq, hδ, ← Real.rpow_natCast, ← Real.rpow_mul j0'.le]; congr 1; push_cast; ring
  have sq1 : sq ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos j1 (by norm_num [rho0])
  set Q : Fin N → Fin N → ℂ := fun u v => (QS G S j u v : ℂ) with hQd
  have hQ : ∀ y : Fin N → ℂ, ∑ u, ‖∑ v, Q u v * y v‖ ^ 2 ≤ δ ^ 2 * ∑ v, ‖y v‖ ^ 2 :=
    fun y => by rw [hδ]; exact QS_op G S hS.norm y
  set lam : ℝ := 1 / (9 * sq) with hlam
  have lam0 : 0 < lam := by positivity
  set ε : ℝ := sq / 4 with hε
  have wsum : ∀ (K : ℝ), ∀ y : Fin N × Fin 2 → ℝ,
      ∑ v, K * ‖wr univ δ Q y v‖
        ≤ N * (K ^ 2 / (4 * lam)) + ε * ∑ u, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := by
    intro K y
    have pt : ∀ v, K * ‖wr univ δ Q y v‖ ≤ K ^ 2 / (4 * lam) + lam * ‖wr univ δ Q y v‖ ^ 2 := by
      intro v
      have h : 0 ≤ (K - 2 * lam * ‖wr univ δ Q y v‖) ^ 2 / (4 * lam) := by positivity
      have e : (K - 2 * lam * ‖wr univ δ Q y v‖) ^ 2 / (4 * lam)
          = K ^ 2 / (4 * lam) + lam * ‖wr univ δ Q y v‖ ^ 2 - K * ‖wr univ δ Q y v‖ := by
        field_simp; ring
      linarith
    refine (sum_le_sum fun v _ => pt v).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (norm_wr_sq univ δ0 hQ y) lam0.le).trans (le_of_eq ?_)
    rw [hlam, hε, ← sq2]
    field_simp
  have ε0 : 0 ≤ ε := by positivity
  have ε4 : ε ≤ 1 / 4 := by rw [hε]; linarith
  obtain ⟨ig, bg⟩ := int_exp_small (V := Fin N) ε0 ε4
  rw [Fintype.card_fin] at bg
  have expw : ∀ (K : ℝ) (y : Fin N × Fin 2 → ℝ), ∏ v, Real.exp (K * ‖wr univ δ Q y v‖)
      ≤ Real.exp (N * (K ^ 2 / (4 * lam)))
        * Real.exp (ε * ∑ u, (y (u, 0) ^ 2 + y (u, 1) ^ 2)) := by
    intro K y
    rw [← Real.exp_sum, ← Real.exp_add]
    exact Real.exp_le_exp.2 (wsum K y)
  -- the integrands
  set zz : Fin N → ℝ → ℂ := fun v φ => if v ∈ S then 0 else zs j a s φ with hzz
  have hzz1 : ∀ v φ, ‖zz v φ‖ ≤ R1 := by
    intro v φ
    simp only [hzz]
    split_ifs
    · rw [norm_zero]; exact R10
    · exact hz φ
  have czz : ∀ v, Continuous (zz v) := by
    intro v
    simp only [hzz]
    split_ifs
    · exact continuous_const
    · exact cz
  set h : (Fin N × Fin 2 → ℝ) → Fin N → ℝ → ℂ := fun y v φ =>
    dB G S j a l v φ * cexp (x * zz v φ + zz v φ * wr univ δ Q y v) * (if v = w then g φ else 1) with hh
  have g1' : ∀ v φ, ‖(if v = w then g φ else 1 : ℂ)‖ ≤ 1 := by
    intro v φ
    split_ifs
    · exact g1 φ
    · rw [norm_one]
  have nh : ∀ y v φ, ‖h y v φ‖ ≤ P / (2 * π) * E * Real.exp (R1 * ‖wr univ δ Q y v‖) := by
    intro y v φ
    have ex : ‖cexp (x * zz v φ + zz v φ * wr univ δ Q y v)‖
        ≤ E * Real.exp (R1 * ‖wr univ δ Q y v‖) := by
      rw [hE, ← Real.exp_add]
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_add_le _ _).trans ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul x3 (hzz1 v φ) (norm_nonneg _) B0)
        (mul_le_mul_of_nonneg_right (hzz1 v φ) (norm_nonneg _))
    simp only [hh]
    rw [norm_mul, norm_mul, mul_assoc (P / (2 * π))]
    exact (mul_le_of_le_one_right (by positivity) (g1' v φ)).trans
      (mul_le_mul (dle v φ) ex (norm_nonneg _) (div_nonneg P0 (by positivity)))
  have ch : ∀ y v, Continuous (h y v) := by
    intro y v
    simp only [hh]
    refine ((cd v).mul (Complex.continuous_exp.comp ((continuous_const.mul (czz v)).add
      ((czz v).mul continuous_const)))).mul ?_
    split_ifs
    · exact cg
    · exact continuous_const
  have ih : ∀ y v, Integrable (h y v) arc := fun y v => by
    unfold arc; exact (ch y v).integrableOn_Ioc
  set γm : ℝ := Cg / (j:ℝ) ^ 2 with hγm
  have γ0 : 0 ≤ γm := by positivity
  have gl : ∀ e φ, ‖gam (GC G S) j a s e φ‖ ≤ γm := by
    intro e φ
    have s2 : 2 * R1 * Cc ≤ (j:ℝ) ^ 2 := hjRC.trans (le_self_pow₀ j1 two_ne_zero)
    rw [hγm, hCg]
    exact gam_le (GC G S) j0 hX hz (by linarith) hjR Xz s2 e φ
  have Ml : ∀ (E' : Finset (Sym2 (Fin N))) φ, ‖∏ e ∈ E', gam (GC G S) j a s e φ‖ ≤ γm ^ E'.card := by
    intro E' φ
    rw [norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => gl e φ
  set F : Finset (Sym2 (Fin N)) → (Fin N → ℝ) → (Fin N × Fin 2 → ℝ) → ℂ := fun E' φ y =>
    (∏ v, h y v (φ v)) * ∏ e ∈ E', gam (GC G S) j a s e φ with hF
  have iF : ∀ E', Integrable (Function.uncurry (F E'))
      ((Measure.pi fun _ : Fin N => arc).prod (πy N)) := by
    intro E'
    set K0c : ℝ := (P / (2 * π) * E) ^ N * Real.exp (N * (R1 ^ 2 / (4 * lam))) * γm ^ E'.card with hK0c
    have dom := (integrable_const (K0c) (μ := Measure.pi fun _ : Fin N => arc)).mul_prod ig
    refine dom.mono' ?_ (Eventually.of_forall ?_)
    · refine Measurable.aestronglyMeasurable ?_
      have m1 : ∀ v, Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => h p.2 v (p.1 v) := by
        intro v
        have mv : Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => p.1 v :=
          (measurable_pi_apply v).comp measurable_fst
        have mw : Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => wr univ δ Q p.2 v :=
          (continuous_wr univ δ Q v).measurable.comp measurable_snd
        have m2 : Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => zz v (p.1 v) :=
          (czz v).measurable.comp mv
        have m3 : Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => dB G S j a l v (p.1 v) :=
          (cd v).measurable.comp mv
        simp only [hh]
        refine (m3.mul (((m2.const_mul (x:ℂ)).add (m2.mul mw)).cexp)).mul ?_
        split_ifs
        · exact cg.measurable.comp mv
        · exact measurable_const
      have m4 : ∀ e, Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => gam (GC G S) j a s e p.1 := fun e =>
        (continuous_gam (GC G S) p2 s e).measurable.comp measurable_fst
      simp only [hF, Function.uncurry]
      exact (Finset.measurable_prod _ fun v _ => m1 v).mul (Finset.measurable_prod _ fun e _ => m4 e)
    · rintro ⟨φ, y⟩
      simp only [hF, Function.uncurry]
      rw [norm_mul, norm_prod]
      have b1 : ∏ v, ‖h y v (φ v)‖ ≤ (P / (2 * π) * E) ^ N * ∏ v, Real.exp (R1 * ‖wr univ δ Q y v‖) := by
        refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => nh y v (φ v)).trans (le_of_eq ?_)
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      have b2 := b1.trans (mul_le_mul_of_nonneg_left (expw R1 y)
        (pow_nonneg (mul_nonneg (div_nonneg P0 (by positivity)) E0.le) _))
      refine (mul_le_mul b2 (Ml E' φ) (norm_nonneg _) (mul_nonneg
        (pow_nonneg (mul_nonneg (div_nonneg P0 (by positivity)) E0.le) _) (by positivity))).trans
        (le_of_eq ?_)
      rw [hK0c]; ring
  have rep : ∫ φ, IbS G S j a l x s w g φ ∂(Measure.pi fun _ => arc)
      = ∑ E' ∈ (GC G S).edgeFinset.powerset, ∫ y, (∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)) ∂(πy N) := by
    have pt : ∀ φ, IbS G S j a l x s w g φ = ∑ E' ∈ (GC G S).edgeFinset.powerset, ∫ y, F E' φ y ∂(πy N) :=
      fun φ => IbS_eq G S j a l x s w g δ0 φ
    have iy : ∀ E', Integrable (fun φ => ∫ y, F E' φ y ∂(πy N)) (Measure.pi fun _ => arc) :=
      fun E' => (iF E').integral_prod_left
    rw [integral_congr_ae (Eventually.of_forall pt), integral_finsetSum _ fun E' _ => iy E']
    exact sum_congr rfl fun E' _ => integral_integral_swap (iF E')
  -- one term
  have term : ∀ E' ∈ (GC G S).edgeFinset.powerset, ∀ y,
      Real.exp (-(N * x ^ 2 / 2)) * ‖∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)‖
        ≤ A * (A ^ 2 * γm) ^ E'.card * A ^ ((Δ + 1) * S.card) * (1 - 2 * κ) ^ N
          * ∏ v, Real.exp (C * ‖wr univ δ Q y v‖) := by
    intro E' hE' y
    rw [mem_powerset] at hE'
    set W : Finset (Fin N) := insert w (univ.filter fun v => ∃ e ∈ E', v ∈ e) with hW
    have Wc : W.card ≤ 2 * E'.card + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      have sub : (univ.filter fun v => ∃ e ∈ E', v ∈ e) ⊆ E'.biUnion fun e => univ.filter fun v => v ∈ e := by
        intro v hv'
        obtain ⟨e, he, m⟩ := (mem_filter.1 hv').2
        exact mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨mem_univ _, m⟩⟩
      have two : ∀ e : Sym2 (Fin N), (univ.filter fun v => v ∈ e).card ≤ 2 := by
        intro e
        induction e using Sym2.ind with
        | _ p q =>
          refine (card_le_card (t := {p, q}) fun v hv' => ?_).trans card_le_two
          have := Sym2.mem_iff.1 (mem_filter.1 hv').2
          simpa using this
      refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun e _ => two e).trans ?_))
      rw [sum_const, smul_eq_mul, mul_comm]
    have dep : ∀ φ φ' : Fin N → ℝ, (∀ v ∈ W, φ v = φ' v) →
        ∏ e ∈ E', gam (GC G S) j a s e φ = ∏ e ∈ E', gam (GC G S) j a s e φ' := by
      intro φ φ' hφ
      refine prod_congr rfl fun e he => gam_dep (GC G S) j a s e _ _ fun v m => hφ v ?_
      exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, e, he, m⟩)
    have sp := norm_split arc (0:ℝ) (h y) W (fun φ => ∏ e ∈ E', gam (GC G S) j a s e φ) dep (Ml E') (ih y)
    set q : ℝ := 1 - 2 * κ with hq
    have q0 : 0 ≤ q := by rw [hq]; linarith
    have q23 : 2 / 3 ≤ q := by rw [hq]; linarith
    set ee : ℝ := Real.exp (-(x ^ 2 / 2)) with hee
    have ee0 : 0 ≤ ee := (Real.exp_pos _).le
    have ee1 : ee ≤ 1 := by
      rw [hee, Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    set bad : Finset (Fin N) := W ∪ S ∪ univ.filter (fun v => l v ≠ 0) with hbad
    set β : Fin N → ℝ := fun v => q * Real.exp (C * ‖wr univ δ Q y v‖) * (if v ∈ bad then A else 1) with hβ
    have β0 : ∀ v, 0 ≤ β v := fun v => by
      simp only [hβ]
      refine mul_nonneg (mul_nonneg q0 (Real.exp_pos _).le) ?_
      split_ifs <;> linarith
    have full : ∀ v, ee * ∫ φ, ‖h y v φ‖ ∂arc ≤ A * (q * Real.exp (C * ‖wr univ δ Q y v‖)) := by
      intro v
      have b : ∫ φ, ‖h y v φ‖ ∂arc ≤ P * E * Real.exp (R1 * ‖wr univ δ Q y v‖) := by
        refine (integral_mono (ih y v).norm (integrable_const _) (nh y v)).trans (le_of_eq ?_)
        rw [integral_const, arc_univ, smul_eq_mul]
        have := Real.pi_ne_zero
        field_simp
      have e1 : Real.exp (R1 * ‖wr univ δ Q y v‖) ≤ Real.exp (C * ‖wr univ δ Q y v‖) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right CR1 (norm_nonneg _))
      have h1 := mul_le_mul ee1 b (integral_nonneg fun _ => norm_nonneg _) zero_le_one
      rw [one_mul] at h1
      refine h1.trans ?_
      have h2 : P * E ≤ A * q := by
        have PE := mul_nonneg P0 E0.le
        have := mul_le_mul_of_nonneg_left q23 (show 0 ≤ A by linarith)
        rw [hA] at this ⊢
        linarith
      rw [← mul_assoc]
      exact mul_le_mul h2 e1 (Real.exp_pos _).le (mul_nonneg (by linarith) q0)
    have inW : ∀ v ∈ W, ee * ∫ φ, ‖h y v φ‖ ∂arc ≤ β v := by
      intro v hv
      have : v ∈ bad := mem_union_left _ (mem_union_left _ hv)
      simp only [hβ, if_pos this]
      exact (full v).trans (le_of_eq (mul_comm _ _))
    have out : ∀ v ∈ univ \ W, ee * ‖∫ φ, h y v φ ∂arc‖ ≤ β v := by
      intro v hv
      by_cases hb : v ∈ bad
      · simp only [hβ, if_pos hb]
        exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ee0).trans
          ((full v).trans (le_of_eq (mul_comm _ _)))
      simp only [hβ, if_neg hb, mul_one]
      have vS : v ∉ S := fun c => hb (mem_union_left _ (mem_union_right _ c))
      have lv : l v = 0 := by
        by_contra c
        exact hb (mem_union_right _ (mem_filter.2 ⟨mem_univ _, c⟩))
      have vw : v ≠ w := fun c => (mem_sdiff.1 hv).2 (c ▸ mem_insert_self _ _)
      have ed : dB G S j a l v = dens (a / j) (j - rdeg G S v) a := by
        unfold dB; rw [if_neg vS, lv, Nat.sub_zero]
      have e : (fun φ => h y v φ) = fun φ => dens (a / j) (j - rdeg G S v) a φ
          * cexp (x * zs j a s φ + zs j a s φ * wr univ δ Q y v) := by
        funext φ
        simp only [hh, hzz, if_neg vw, if_neg vS, mul_one, ed]
      rw [e, hC, hee, hq]
      have t10 : 0 ≤ B * Cc / j := div_nonneg (mul_nonneg B0 Cc0) j0'.le
      have cdv : Continuous (dens (a / j) (j - rdeg G S v) a) := ed ▸ cd v
      refine site_le (j := j) (a := a) (zs j a s) (Xi j a) (chi j a) (dens (a / j) (j - rdeg G S v) a) _
        cX cz cdv (s := s) (fun φ => rfl) hX hz (fun φ => ed ▸ dle v φ) (t1 := B * Cc / j) ?_ t10 ?_ ?_
        κp.le κ6 ?_ ?_ P0
      · intro φ
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg s0, mul_div_assoc]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) s1).trans x3) (chl φ) (norm_nonneg _) B0
      · rw [div_le_one j0']; exact hjBCc
      · rw [hE]
        refine Real.exp_le_exp.2 (mul_le_mul x3 (by linarith) R00 B0)
      · have pr : ‖(∫ φ, dens (a / j) (j - rdeg G S v) a φ * cexp (x * Xi j a φ) ∂arc) - psi j a x‖
            ≤ κ0' := by
          have ex : ∀ φ, ‖cexp (x * Xi j a φ)‖ ≤ E := by
            intro φ
            rw [hE]
            refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul x3 ((hX φ).trans (by linarith)) (norm_nonneg _) B0
          have h2r := rd2 v vS
          refine (pert (Δ := Δ) ha1 haΔ h4a h2r x cX E0.le ex).trans ?_
          rw [← hP]
          refine le_trans ?_ hjpert
          have h3 : (a:ℝ) / j * rdeg G S v ≤ Δ * (j:ℝ) ^ (-(6 * rho0)) := by
            have h4 := mul_le_mul_of_nonneg_left (rd v vS) hp0
            have e4 : (a:ℝ) / j * (j * (j:ℝ) ^ (-(6 * rho0))) = a * (j:ℝ) ^ (-(6 * rho0)) := by
              field_simp
            rw [e4] at h4
            exact h4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast haΔ)
              (Real.rpow_nonneg j0'.le _))
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (zero_le_two (α := ℝ)))
            (show 0 ≤ E * P * (1 + P) from mul_nonneg (mul_nonneg E0.le P0) (by linarith))
          refine le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq (by ring)))
        have hf := hfar j hJ1 a ha1 haΔ x x1 x2 x3
        have nn := norm_le_norm_add_norm_sub' (∫ φ, dens (a / j) (j - rdeg G S v) a φ
          * cexp (x * Xi j a φ) ∂arc) (psi j a x)
        have h1 := mul_le_mul_of_nonneg_left (nn.trans (add_le_add le_rfl pr))
          (Real.exp_pos (-(x ^ 2 / 2))).le
        have h2 : Real.exp (-(x ^ 2 / 2)) * κ0' ≤ κ0' :=
          mul_le_of_le_one_left κ0p.le (by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x])
        rw [mul_add] at h1
        linarith
      · have h1 := hjsmall
        rw [div_le_iff₀ κp] at h1
        have e : 2 * (B * Cc / j) * P * E = 2 * (B * Cc) * P * E / j := by ring
        rw [e, div_le_iff₀ j0', mul_comm κ]
        exact h1
    have split : Real.exp (-(N * x ^ 2 / 2)) = (∏ v ∈ W, ee) * ∏ v ∈ univ \ W, ee := by
      rw [mul_comm (∏ v ∈ W, ee), prod_sdiff (f := fun _ => ee) (subset_univ W), prod_const, card_univ,
        Fintype.card_fin, hee,
        ← Real.exp_nat_mul]
      congr 1; ring
    have p1 : ∏ v ∈ W, (ee * ∫ φ, ‖h y v φ‖ ∂arc) ≤ ∏ v ∈ W, β v :=
      prod_le_prod₀ (fun _ _ => mul_nonneg ee0 (integral_nonneg fun _ => norm_nonneg _)) inW
    have p2' : ∏ v ∈ univ \ W, (ee * ‖∫ φ, h y v φ ∂arc‖) ≤ ∏ v ∈ univ \ W, β v :=
      prod_le_prod₀ (fun _ _ => mul_nonneg ee0 (norm_nonneg _)) out
    have cbad : bad.card ≤ (2 * E'.card + 1) + (Δ + 1) * S.card := by
      have h1 : (univ.filter fun v => l v ≠ 0).card ≤ Δ * S.card := by
        have h2 : (univ.filter fun v => l v ≠ 0).card ≤ ∑ v, l v := by
          rw [card_filter]
          refine sum_le_sum fun v _ => ?_
          split_ifs with c
          · omega
          · exact Nat.zero_le _
        exact h2.trans (hlsum.trans (Nat.mul_le_mul_right _ haΔ))
      have h3 := card_union_le (W ∪ S) (univ.filter fun v => l v ≠ 0)
      have h4 := card_union_le W S
      rw [← hbad] at h3
      rw [add_mul, one_mul]
      omega
    have pb : ∏ v, β v = q ^ N * (∏ v, Real.exp (C * ‖wr univ δ Q y v‖)) * A ^ bad.card := by
      simp only [hβ]
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem,
        univ_inter, prod_const]
    have Aw : A ^ bad.card * γm ^ E'.card ≤ A * (A ^ 2 * γm) ^ E'.card * A ^ ((Δ + 1) * S.card) := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A1 cbad) (pow_nonneg γ0 _)).trans (le_of_eq ?_)
      rw [pow_add, pow_succ, pow_mul, mul_pow]; ring
    refine (mul_le_mul_of_nonneg_left sp (Real.exp_pos _).le).trans ?_
    have e : Real.exp (-(N * x ^ 2 / 2)) * (γm ^ E'.card * (∏ v ∈ W, ∫ φ, ‖h y v φ‖ ∂arc)
          * ∏ v ∈ univ \ W, ‖∫ φ, h y v φ ∂arc‖)
        = γm ^ E'.card * ((∏ v ∈ W, (ee * ∫ φ, ‖h y v φ‖ ∂arc))
          * ∏ v ∈ univ \ W, (ee * ‖∫ φ, h y v φ ∂arc‖)) := by
      rw [split, prod_mul_distrib, prod_mul_distrib]; ring
    rw [e]
    have m := mul_le_mul p1 p2' (prod_nonneg fun _ _ => mul_nonneg ee0 (norm_nonneg _))
      (prod_nonneg fun v (_ : v ∈ W) => β0 v)
    refine (mul_le_mul_of_nonneg_left m (pow_nonneg γ0 _)).trans ?_
    rw [mul_comm (∏ v ∈ W, β v), prod_sdiff (subset_univ W), pb]
    have h0 : 0 ≤ q ^ N * ∏ v, Real.exp (C * ‖wr univ δ Q y v‖) :=
      mul_nonneg (pow_nonneg q0 _) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right Aw h0).trans (le_of_eq (by ring)))
    ring
  -- the Gaussian average
  set Z : ℝ := Real.exp (N * (C ^ 2 / (4 * lam))) * Real.exp (8 * ε * N) with hZ
  have term2 : ∀ E' ∈ (GC G S).edgeFinset.powerset,
      Real.exp (-(N * x ^ 2 / 2)) * ‖∫ y, (∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)) ∂(πy N)‖
        ≤ A * (A ^ 2 * γm) ^ E'.card * A ^ ((Δ + 1) * S.card) * (1 - 2 * κ) ^ N * Z := by
    intro E' hE'
    set K1 : ℝ := A * (A ^ 2 * γm) ^ E'.card * A ^ ((Δ + 1) * S.card) * (1 - 2 * κ) ^ N with hK1
    have K10 : 0 ≤ K1 := by
      have : (0:ℝ) ≤ 1 - 2 * κ := by linarith
      have : 0 ≤ A := by linarith
      positivity
    set K2 : ℝ := K1 * Real.exp (N * (C ^ 2 / (4 * lam))) with hK2
    have pt : ∀ y, ‖(Real.exp (-(N * x ^ 2 / 2)) : ℂ) * ∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)‖
        ≤ K2 * Real.exp (ε * ∑ u, (y (u, 0) ^ 2 + y (u, 1) ^ 2)) := by
      intro y
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hK2, mul_assoc]
      exact (term E' hE' y).trans (mul_le_mul_of_nonneg_left (expw C y) K10)
    have h1 := norm_integral_le_of_norm_le (ig.const_mul K2) (Eventually.of_forall pt)
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      integral_const_mul] at h1
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_left bg (mul_nonneg K10 (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [hZ]; ring
  rw [rep]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum term2).trans ?_
  have su : ∑ E' ∈ (GC G S).edgeFinset.powerset, (A ^ 2 * γm) ^ E'.card
      = (1 + A ^ 2 * γm) ^ (GC G S).edgeFinset.card := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow (A ^ 2 * γm) 1 (GC G S).edgeFinset]
    exact sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
  have e : ∑ E' ∈ (GC G S).edgeFinset.powerset,
        A * (A ^ 2 * γm) ^ E'.card * A ^ ((Δ + 1) * S.card) * (1 - 2 * κ) ^ N * Z
      = A * (1 + A ^ 2 * γm) ^ (GC G S).edgeFinset.card * A ^ ((Δ + 1) * S.card) * (1 - 2 * κ) ^ N * Z := by
    rw [← su, mul_sum, sum_mul, sum_mul, sum_mul]
  rw [e]
  have cardE : (GC G S).edgeFinset.card ≤ N * j := by
    refine (card_le_card (SimpleGraph.edgeFinset_mono (show GC G S ≤ G from fun _ _ h => h.1))).trans ?_
    have s := G.sum_degrees_eq_twice_card_edges
    have d : ∀ v, G.degree v = j := by
      intro v
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg v
    simp only [d, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s
    omega
  have Aγ : 0 ≤ A ^ 2 * γm := by positivity
  have f1 : (1 + A ^ 2 * γm) ^ (GC G S).edgeFinset.card ≤ Real.exp (N * (κ / 4)) := by
    have h1 : 1 + A ^ 2 * γm ≤ Real.exp (A ^ 2 * γm) := by rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have c1 : ((GC G S).edgeFinset.card : ℝ) ≤ N * j := by exact_mod_cast cardE
    refine (mul_le_mul_of_nonneg_right c1 Aγ).trans ?_
    have e : (N:ℝ) * j * (A ^ 2 * γm) = N * (A ^ 2 * Cg / j) := by
      rw [hγm]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 := hjg
    rw [div_le_iff₀ κp] at h2
    rw [div_le_iff₀ j0']
    linarith
  have f2 : (1 - 2 * κ) ^ N ≤ Real.exp (-(2 * κ) * N) := by
    have h1 : 1 - 2 * κ ≤ Real.exp (-(2 * κ)) := by
      have := Real.add_one_le_exp (-(2 * κ)); linarith
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  have f3 : Z ≤ Real.exp (N * (κ / 4)) := by
    rw [hZ, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : (N:ℝ) * (C ^ 2 / (4 * lam)) + 8 * ε * N = N * ((9 * C ^ 2 / 4 + 2) * sq) := by
      rw [hlam, hε]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hjrho (Nat.cast_nonneg _)
  have f4 : A ≤ Real.exp (N * (κ / 4)) := by
    have h1 : 4 * A / κ ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
    rw [div_le_iff₀ κp] at h1
    have := Real.add_one_le_exp ((N:ℝ) * (κ / 4))
    linarith
  have f5 : A ^ ((Δ + 1) * S.card) ≤ Real.exp (N * (κ / 4)) := by
    have A0 : 0 < A := by linarith
    have lA : 0 ≤ Real.log A := Real.log_nonneg A1
    conv_lhs => rw [← Real.exp_log A0]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hS.card (show 0 ≤ (Δ + 1) * Real.log A by positivity)
    have h2 := mul_le_mul_of_nonneg_left hjbad (Nat.cast_nonneg (α := ℝ) N)
    push_cast
    refine le_trans (le_of_eq (by ring)) (h1.trans (le_trans (le_of_eq (by ring)) h2))
  have q0 : (0:ℝ) ≤ 1 - 2 * κ := by linarith
  have Z0 : 0 ≤ Z := by positivity
  have A0 : (0:ℝ) ≤ A := by linarith
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul f4 f1 (pow_nonneg (by linarith) _)
    (Real.exp_pos _).le) f5 (pow_nonneg A0 _) (by positivity)) f2 (pow_nonneg q0 _) (by positivity))
    f3 Z0 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end

end BoundedDegree.Local.Core.KZones
