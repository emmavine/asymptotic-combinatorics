module

public import BoundedDegree.Local.Core.Polymers.Matrix
public import BoundedDegree.Local.Core.Polymers.Small

@[expose] public section

/-!
# The system at `t` with a shift `h_v` of the Gaussian variable at each site

The site density is `ρ_v = ρ e^{h_v ζ} / f(h_v)`, `f(w) = E ρ e^{ζ w}`.
-/

namespace BoundedDegree.Local.Core.Poly

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local BoundedDegree.Local.Polymers
  Filter Matrix
open BoundedDegree.Local.Polymers hiding Sys Loc Bounds
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ} {G : SimpleGraph (Fin N)} {j a Δ : ℕ} {x : ℝ}

def C3s (Δ : ℕ) : ℝ := 12 * C3 Δ

lemma C3s_pos (Δ : ℕ) : 0 < C3s Δ := by have := C3_pos Δ; unfold C3s; positivity

/-- The shifts are small compared with `u`. -/
structure SmallShift {N : ℕ} (Δ : ℕ) (u : ℝ) (hh : Fin N → ℂ) : Prop where
  le : ∀ v, ‖hh v‖ ≤ u
  c2 : 4 * C2 Δ * u ^ 2 ≤ 1
  c3 : 4 * C3 Δ * u ≤ 1

/-- The normalised site density, against `zet`. -/
def rhoS (j a : ℕ) (x : ℝ) (hh : Fin N → ℂ) (v : Fin N) (s : ℝ × ℝ) : ℂ :=
  hv j a x 0 (hh v) s / ff j a x 0 (hh v)

def hvs (j a : ℕ) (x : ℝ) (c : ℂ) (n : ℕ) (w : ℂ) (s : ℝ × ℝ) : ℂ :=
  hv j a x n (w + c) s * (ff j a x 0 c)⁻¹

def fs (j a : ℕ) (x : ℝ) (c : ℂ) (n : ℕ) (w : ℂ) : ℂ := ff j a x n (w + c) * (ff j a x 0 c)⁻¹

lemma hvs_eq (hh : Fin N → ℂ) (v : Fin N) (n : ℕ) (w : ℂ) (s : ℝ × ℝ) :
    hvs j a x (hh v) n w s
      = rhoS (j := j) (a := a) (x := x) hh v s * (zet j a x s.1 s.2 ^ n * cexp (zet j a x s.1 s.2 * w)) := by
  unfold hvs rhoS hv
  rw [mul_add, Complex.exp_add, pow_zero, one_mul, div_eq_mul_inv]
  ring

lemma hvs_int (h : Loc0 Δ j a x) (c : ℂ) (n : ℕ) (w : ℂ) :
    Integrable (hvs j a x c n w) (arc.prod γ) ∧ (∫ s, hvs j a x c n w s ∂(arc.prod γ)) = fs j a x c n w := by
  obtain ⟨i, e, -⟩ := hv_int j a h n (w + c)
  refine ⟨i.mul_const _, ?_⟩
  unfold hvs fs
  rw [integral_mul_const, e]

section Shift
variable (h : Loc0 Δ j a x) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) {hh : Fin N → ℂ} (hS : SmallShift Δ u hh)
include h u0 u1 hS

lemma Bv_shift (v : Fin N) (n : ℕ) (w : ℂ) :
    Bv Δ n (w + hh v) u ≤ 3 * C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) := by
  have C30 := (C3_pos Δ).le
  have e : Real.exp (‖w + hh v‖ ^ 2 / (2 * u ^ 2)) ≤ 3 * Real.exp (‖w‖ ^ 2 / u ^ 2) := by
    have h1 : ‖w + hh v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * u ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le w (hh v)).trans
        (add_le_add_right (hS.le v) _)) 2
      nlinarith [sq_nonneg (‖w‖ - u)]
    have h2 : ‖w + hh v‖ ^ 2 / (2 * u ^ 2) ≤ 1 + ‖w‖ ^ 2 / u ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 + ‖w‖ ^ 2 / u ^ 2) * (2 * u ^ 2) = 2 * ‖w‖ ^ 2 + 2 * u ^ 2 := by
        field_simp
        ring
      rw [this]; exact h1
    refine (Real.exp_le_exp.2 h2).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  unfold Bv
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (le_of_eq (by ring))

lemma norm_f0_sub (v : Fin N) : ‖ff j a x 0 (hh v) - 1‖ ≤ 3 * C3 Δ * u ^ 3 := by
  have h1 := norm_ff_le j a h 0 (0 + hh v) u0 u1 hS.c2
  rw [if_pos rfl, zero_add] at h1
  have h2 := Bv_shift h u0 u1 hS v 0 0
  rw [zero_add] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  simp

lemma norm_f0_inv (v : Fin N) : ‖(ff j a x 0 (hh v))⁻¹‖ ≤ 2 ∧ ff j a x 0 (hh v) ≠ 0 := by
  have h1 := norm_f0_sub h u0 u1 hS v
  have h2 : 3 * C3 Δ * u ^ 3 ≤ 3 / 4 * 1 := by
    have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    have := mul_le_mul_of_nonneg_left u3 (C3_pos Δ).le
    have := hS.c3
    nlinarith
  have h3 : 3 * C3 Δ * u ^ 3 ≤ 1 / 2 := by
    have u2 : u ^ 2 ≤ 1 := pow_le_one₀ u0.le u1
    have u3 : u ^ 3 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
    -- `C3 u ≤ 1/4` is not enough for `3/4 ≤ 1/2`, use `C3 u ≤ 1/4` twice
    have C31 : 72 ≤ C3 Δ := by
      unfold C3
      have e1 := Real.one_le_exp (zero_le_one' ℝ)
      have e2 := Real.one_le_exp (C2_nonneg Δ)
      have p : 1 ≤ P1 Δ := by
        unfold P1
        rw [le_div_iff₀ (Tt_pos Δ)]
        have t1 : Tt Δ ≤ 1 := by
          unfold Tt
          exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (Real.exp_pos _).le
            (Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) Δ; linarith))
        have r := Real.one_le_exp (R0_nonneg Δ)
        linarith
      have := mul_le_mul (mul_le_mul e1 e2 zero_le_one (by positivity)) p zero_le_one (by positivity)
      nlinarith
    have uu : u ≤ 1 / 288 := by
      have := mul_le_mul_of_nonneg_right C31 u0.le
      have := hS.c3
      linarith
    have : u ^ 3 ≤ u * (1 / 288) := by
      have : u ^ 3 = u * u ^ 2 := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ u0.le
      have : u ^ 2 ≤ u := pow_le_of_le_one u0.le u1 (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left this (C3_pos Δ).le
    have := hS.c3
    nlinarith
  have n1 : 1 / 2 ≤ ‖ff j a x 0 (hh v)‖ := by
    have := norm_sub_norm_le (1:ℂ) (ff j a x 0 (hh v))
    rw [norm_one, norm_sub_rev] at this
    linarith
  refine ⟨?_, fun c => by rw [c, norm_zero] at n1; norm_num at n1⟩
  rw [norm_inv]
  have := inv_anti₀ (by norm_num : (0:ℝ) < 1 / 2) n1
  simpa using this

lemma fs_zero (v : Fin N) : fs j a x (hh v) 0 0 = 1 := by
  unfold fs
  rw [zero_add]
  exact mul_inv_cancel₀ (norm_f0_inv h u0 u1 hS v).2

lemma rhoS_int (v : Fin N) : ∫ s, rhoS (j := j) (a := a) (x := x) hh v s ∂(arc.prod γ) = 1 := by
  have e : ∀ s, rhoS (j := j) (a := a) (x := x) hh v s = hvs j a x (hh v) 0 0 s := by
    intro s; rw [hvs_eq]; simp
  simp only [e]
  rw [(hvs_int h _ _ _).2, fs_zero h u0 u1 hS]

lemma norm_fs_sub (v : Fin N) (n : ℕ) (w : ℂ) :
    ‖fs j a x (hh v) n w - (if n = 0 then 1 else 0)‖
      ≤ C3s Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) := by
  obtain ⟨i2, f0⟩ := norm_f0_inv h u0 u1 hS v
  have C30 := (C3_pos Δ).le
  have h1 := (norm_ff_le j a h n (w + hh v) u0 u1 hS.c2).trans (Bv_shift h u0 u1 hS v n w)
  set E := Real.exp (‖w‖ ^ 2 / u ^ 2) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set B := C3 Δ * n.factorial * u ^ (3 - n) * E with hB
  have B0 : 0 ≤ B := by positivity
  have goal : C3s Δ * n.factorial * u ^ (3 - n) * E = 12 * B := by rw [hB]; unfold C3s; ring
  have h1' : ‖ff j a x n (w + hh v) - (if n = 0 then 1 else 0)‖ ≤ 3 * B :=
    h1.trans (le_of_eq (by rw [hB]; ring))
  rw [goal]
  have key : fs j a x (hh v) n w - (if n = 0 then 1 else 0)
      = ((ff j a x n (w + hh v) - (if n = 0 then 1 else 0))
          - (if n = 0 then 1 else 0) * (ff j a x 0 (hh v) - 1)) * (ff j a x 0 (hh v))⁻¹ := by
    unfold fs
    split_ifs
    · field_simp; ring
    · ring
  have h2 : ‖(if n = 0 then (1:ℂ) else 0) * (ff j a x 0 (hh v) - 1)‖ ≤ 3 * B := by
    split_ifs with n0
    · rw [one_mul]
      refine (norm_f0_sub h u0 u1 hS v).trans ?_
      have : u ^ 3 * 1 ≤ u ^ 3 * E := mul_le_mul_of_nonneg_left E1 (by positivity)
      have := mul_le_mul_of_nonneg_left this C30
      rw [hB, n0]
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at this ⊢
      linarith
    · rw [zero_mul, norm_zero]; linarith
  rw [key, norm_mul]
  refine (mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1' h2)) i2 (norm_nonneg _)
    (by linarith)).trans (le_of_eq (by ring))

lemma norm_hvs_le (v : Fin N) (n : ℕ) (w : ℂ) :
    ∫ s, ‖hvs j a x (hh v) n w s‖ ∂(arc.prod γ)
      ≤ C3s Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) * (u ^ 3)⁻¹ := by
  obtain ⟨i2, -⟩ := norm_f0_inv h u0 u1 hS v
  have C30 := (C3_pos Δ).le
  have e : ∫ s, ‖hvs j a x (hh v) n w s‖ ∂(arc.prod γ)
      = (∫ s, ‖hv j a x n (w + hh v) s‖ ∂(arc.prod γ)) * ‖(ff j a x 0 (hh v))⁻¹‖ := by
    unfold hvs
    simp only [norm_mul]
    exact integral_mul_const _ _
  have h1 := (norm_hv_le j a h n (w + hh v) u0 u1 hS.c2).trans
    (mul_le_mul_of_nonneg_right (Bv_shift h u0 u1 hS v n w) (by positivity))
  rw [e]
  refine (mul_le_mul h1 i2 (norm_nonneg _) (by positivity)).trans ?_
  have : 0 ≤ C3 Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) * (u ^ 3)⁻¹ := by positivity
  unfold C3s
  nlinarith

end Shift

/-! ## The system -/

/-- The data of the cluster expansion at `t`, with the shifts `hh`. -/
def DtC (h : Loc0 Δ j a x) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j) {hh : Fin N → ℂ}
    (hS : ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u hh) : Sys (Fin N) (ℝ × ℝ) where
  μ := arc.prod γ
  ρ := rhoS (j := j) (a := a) (x := x) hh
  s0 := (0, 0)
  ζ s := zet j a x s.1 s.2
  R e y := Rf G j a t e fun v => (y v).1
  G := G
  α := 3 * (T * R0 Δ ^ 2 / j) ^ 2
  κ := kap Δ / 2
  mρ v := by
    have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
      have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
      unfold zet
      exact this.add (by fun_prop)
    have : Continuous (hv j a x 0 (hh v)) :=
      ((cont_rho h).comp continuous_fst).mul ((cz.pow 0).mul (Complex.continuous_exp.comp
        (cz.mul continuous_const)))
    exact (this.div_const _).measurable
  mζ := (Dt G j a h t T ht hT).mζ
  mR := (Dt G j a h t T ht hT).mR
  hR := (Dt G j a h t T ht hT).hR
  hα := by positivity
  hκ := half_pos (kap_pos Δ)
  int v := by
    obtain ⟨u, u0, u1, hS⟩ := hS
    have i := (Dt G j a h t T ht hT).int
    have kp := kap_pos Δ
    have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
      have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
      unfold zet
      exact this.add (by fun_prop)
    have cr : Continuous (rhoS (j := j) (a := a) (x := x) hh v) := by
      have : Continuous (hv j a x 0 (hh v)) :=
        ((cont_rho h).comp continuous_fst).mul ((cz.pow 0).mul (Complex.continuous_exp.comp
          (cz.mul continuous_const)))
      exact this.div_const _
    refine (i.const_mul (2 * Real.exp (1 / kap Δ))).mono'
      (Continuous.aestronglyMeasurable (cr.norm.mul
        (Real.continuous_exp.comp (continuous_const.mul (cz.norm.pow 2)))))
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖rhoS (j := j) (a := a) (x := x) hh v s‖ * Real.exp (kap Δ / 2 * ‖zet j a x s.1 s.2‖ ^ 2)
      ≤ 2 * Real.exp (1 / kap Δ) * (‖rho j a x s.1‖ * Real.exp (kap Δ * ‖zet j a x s.1 s.2‖ ^ 2))
    set z := zet j a x s.1 s.2 with hz
    have b : ‖rhoS (j := j) (a := a) (x := x) hh v s‖ ≤ 2 * (‖rho j a x s.1‖ * Real.exp ‖z‖) := by
      have e : rhoS (j := j) (a := a) (x := x) hh v s
          = rho j a x s.1 * cexp (z * hh v) * (ff j a x 0 (hh v))⁻¹ := by
        unfold rhoS hv
        rw [pow_zero, one_mul, div_eq_mul_inv, hz]
      rw [e, norm_mul, norm_mul, mul_comm 2]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_f0_inv h u0 u1 hS v).1
        (norm_nonneg _) (by positivity)
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hS.le v).trans u1)
    have q : ‖z‖ + kap Δ / 2 * ‖z‖ ^ 2 ≤ 1 / kap Δ + kap Δ * ‖z‖ ^ 2 := by
      have : 0 ≤ (kap Δ * ‖z‖ - 1) ^ 2 / (2 * kap Δ) := by positivity
      have e : (kap Δ * ‖z‖ - 1) ^ 2 / (2 * kap Δ)
          = kap Δ / 2 * ‖z‖ ^ 2 - ‖z‖ + 1 / (2 * kap Δ) := by field_simp; ring
      have : 1 / (2 * kap Δ) ≤ 1 / kap Δ :=
        one_div_le_one_div_of_le kp (by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 q)
      (show 0 ≤ 2 * ‖rho j a x s.1‖ by positivity)
    rw [Real.exp_add, Real.exp_add] at this
    linarith
  one v := by
    obtain ⟨u, u0, u1, hS⟩ := hS
    exact rhoS_int h u0 u1 hS v

/-! ## The Gaussian representation -/

def FFs (h : Loc0 Δ j a x) (hh : Fin N → ℂ) (X : Finset (Fin N)) (n : Fin N → ℕ) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) : ℂ :=
  (∏ v, hvs j a x (hh v) (n v) (wr X δ Q y v) (s v)) * M s

lemma FFs_eq (h : Loc0 Δ j a x) (hh : Fin N → ℂ) (X : Finset (Fin N)) (n : Fin N → ℕ)
    (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ) (Q : Fin N → Fin N → ℂ)
    (M : (Fin N → ℝ × ℝ) → ℂ) (y : Fin N × Fin 2 → ℝ) (s : Fin N → ℝ × ℝ) :
    FFs h hh X n δ Q M y s
      = (∏ v, rhoS (j := j) (a := a) (x := x) hh v (s v)) * (∏ v ∈ X, zet j a x (s v).1 (s v).2 ^ n v)
        * cexp (∑ v, zet j a x (s v).1 (s v).2 * wr X δ Q y v) * M s := by
  have e : ∏ v ∈ X, zet j a x (s v).1 (s v).2 ^ n v = ∏ v, zet j a x (s v).1 (s v).2 ^ n v :=
    prod_subset (subset_univ X) fun v _ hv' => by rw [n0 v hv', pow_zero]
  rw [e, Complex.exp_sum]
  simp only [FFs, hvs_eq, prod_mul_distrib]
  ring

/-- `Σ_X (‖w‖²/u²)` is dominated by the Gaussian weight. -/
lemma prod_Bs_le (X : Finset (Fin N)) (n : Fin N → ℕ) {δ : ℝ} (δ0 : 0 < δ) {Q : Fin N → Fin N → ℂ}
    (hQ : Op δ Q) {u : ℝ} (u0 : 0 < u) (δu : 9 * δ ≤ u ^ 2) (y : Fin N × Fin 2 → ℝ) :
    ∏ v ∈ X, (C3s Δ * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2))
      ≤ (∏ v ∈ X, C3s Δ * (n v).factorial * u ^ (3 - n v))
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
  rw [prod_mul_distrib]
  have C30 := (C3s_pos Δ).le
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [← sum_div, ← sum_div, div_le_iff₀ (by positivity)]
  have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _).trans
    (norm_wr_sq X δ0 hQ y)
  have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
  have := mul_le_mul_of_nonneg_right δu s0
  nlinarith

lemma Bs_nonneg (Δ n : ℕ) (w : ℂ) {u : ℝ} (u0 : 0 ≤ u) :
    0 ≤ C3s Δ * n.factorial * u ^ (3 - n) * Real.exp (‖w‖ ^ 2 / u ^ 2) := by
  have := C3s_pos Δ
  positivity

lemma FFs_int (h : Loc0 Δ j a x) {hh : Fin N → ℂ} (X : Finset (Fin N)) (n : Fin N → ℕ)
    (n0 : ∀ v ∉ X, n v = 0) {δ u : ℝ} (δ0 : 0 < δ) (δu : 9 * δ ≤ u ^ 2) {Q : Fin N → Fin N → ℂ}
    (hQ : Op δ Q) (M : (Fin N → ℝ × ℝ) → ℂ) (mM : Measurable M) {C : ℝ} (hC : ∀ s, ‖M s‖ ≤ C)
    (u0 : 0 < u) (u1 : u ≤ 1) (hS : SmallShift Δ u hh) :
    Integrable (Function.uncurry fun s y => FFs h hh X n δ Q M y s)
      ((Measure.pi fun _ : Fin N => arc.prod γ).prod (πy N)) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
    have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold zet
    exact this.add (by fun_prop)
  have meas : Measurable (Function.uncurry fun s y => FFs h hh X n δ Q M y s) := by
    have mz : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        zet j a x (p.1 v).1 (p.1 v).2 := fun v =>
      cz.measurable.comp ((measurable_pi_apply v).comp measurable_fst)
    have mr : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        rho j a x (p.1 v).1 := fun v =>
      (cont_rho h).measurable.comp (measurable_fst.comp ((measurable_pi_apply v).comp measurable_fst))
    have mw : ∀ v : Fin N, Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) =>
        wr X δ Q p.2 v := fun v => (continuous_wr X δ Q v).measurable.comp measurable_snd
    have mM' : Measurable fun p : (Fin N → ℝ × ℝ) × (Fin N × Fin 2 → ℝ) => M p.1 := mM.comp measurable_fst
    unfold Function.uncurry FFs hvs hv
    fun_prop
  refine (integrable_prod_iff' meas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · have i := Integrable.fintype_prod (μ := fun _ : Fin N => arc.prod γ)
      (f := fun v s => hvs j a x (hh v) (n v) (wr X δ Q y v) s) fun v => (hvs_int h _ _ _).1
    refine (i.norm.mul_const C).mono' (meas.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    simp only [Function.uncurry, FFs, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)
  · set Cn : ℝ := ∏ v : Fin N, (C3s Δ * (n v).factorial * u ^ (3 - n v)) * (u ^ 3)⁻¹ with hCn
    have C30 := (C3s_pos Δ).le
    refine ((int_exp_sq_pi X).1.const_mul (C * Cn)).mono'
      (meas.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry]
    have i := Integrable.fintype_prod (μ := fun _ : Fin N => arc.prod γ)
      (f := fun v s => ‖hvs j a x (hh v) (n v) (wr X δ Q y v) s‖) fun v => (hvs_int h _ _ _).1.norm
    have le : ∫ s, ‖FFs h hh X n δ Q M y s‖ ∂(Measure.pi fun _ => arc.prod γ)
        ≤ ∫ s, C * ∏ v, ‖hvs j a x (hh v) (n v) (wr X δ Q y v) (s v)‖ ∂(Measure.pi fun _ => arc.prod γ) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i.const_mul C)
        (Eventually.of_forall fun s => ?_)
      simp only [FFs, norm_mul, norm_prod]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC s) (prod_nonneg fun _ _ => norm_nonneg _)
    refine le.trans ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun v s => ‖hvs j a x (hh v) (n v) (wr X δ Q y v) s‖) (μ := fun _ => arc.prod γ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C0
    refine (prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      fun v _ => norm_hvs_le h u0 u1 hS v (n v) (wr X δ Q y v)).trans ?_
    have e : ∏ v, (C3s Δ * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2)
          * (u ^ 3)⁻¹)
        = Cn * ∏ v ∈ X, Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2) := by
      have o : ∏ v ∈ X, Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2)
          = ∏ v, Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2) :=
        prod_subset (subset_univ X) fun v _ hv' => by rw [wr_out X δ Q y hv']; simp
      rw [o, hCn, ← prod_mul_distrib]
      exact prod_congr rfl fun _ _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => by positivity)
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    rw [← sum_div, ← sum_div, div_le_iff₀ (by positivity)]
    have h1 := (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ => sq_nonneg _).trans
      (norm_wr_sq X δ0 hQ y)
    have s0 : 0 ≤ ∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) := sum_nonneg fun _ _ => by positivity
    have := mul_le_mul_of_nonneg_right δu s0
    nlinarith

/-- The bound on `∫ FF ds`. -/
lemma norm_FFs_le (h : Loc0 Δ j a x) (hh : Fin N → ℂ) (X : Finset (Fin N)) (n : Fin N → ℕ)
    (n0 : ∀ v ∉ X, n v = 0) (δ : ℝ)
    (Q : Fin N → Fin N → ℂ) (W : Finset (Fin N)) (WX : W ⊆ X) (M : (Fin N → ℝ × ℝ) → ℂ)
    (hM : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → M s = M s') {C : ℝ} (hC : ∀ s, ‖M s‖ ≤ C)
    (hi : ∀ v ∈ X, v ∉ W → 1 ≤ n v) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1) (hS : SmallShift Δ u hh)
    (y : Fin N × Fin 2 → ℝ) :
    ‖∫ s, FFs h hh X n δ Q M y s ∂(Measure.pi fun _ => arc.prod γ)‖
      ≤ C * ((u ^ 3)⁻¹) ^ W.card
        * ∏ v ∈ X, (C3s Δ * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2)) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => (0, 0))
  have b := norm_split (arc.prod γ) (0, 0) (fun v => hvs j a x (hh v) (n v) (wr X δ Q y v)) W M hM hC
    fun v => (hvs_int h _ _ _).1
  refine b.trans ?_
  set B : Fin N → ℝ := fun v =>
    C3s Δ * (n v).factorial * u ^ (3 - n v) * Real.exp (‖wr X δ Q y v‖ ^ 2 / u ^ 2) with hB
  have B0 : ∀ v, 0 ≤ B v := fun v => Bs_nonneg _ _ _ u0.le
  have p1 : ∏ v ∈ W, ∫ s, ‖hvs j a x (hh v) (n v) (wr X δ Q y v) s‖ ∂(arc.prod γ)
      ≤ ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ W, B v := by
    rw [mul_comm, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      fun v _ => norm_hvs_le h u0 u1 hS v _ _
  have p2 : ∏ v ∈ univ \ W, ‖∫ s, hvs j a x (hh v) (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖
      ≤ ∏ v ∈ X \ W, B v := by
    have e : ∏ v ∈ X \ W, ‖∫ s, hvs j a x (hh v) (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖
        = ∏ v ∈ univ \ W, ‖∫ s, hvs j a x (hh v) (n v) (wr X δ Q y v) s ∂(arc.prod γ)‖ := by
      refine prod_subset (sdiff_subset_sdiff (subset_univ _) Subset.rfl) fun v hv1 hv2 => ?_
      have vX : v ∉ X := fun c => hv2 (mem_sdiff.2 ⟨c, (mem_sdiff.1 hv1).2⟩)
      rw [(hvs_int h _ _ _).2, n0 v vX, wr_out X δ Q y vX, fs_zero h u0 u1 hS, norm_one]
    rw [← e]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv' => ?_
    obtain ⟨vX, vW⟩ := mem_sdiff.1 hv'
    have n1 : n v ≠ 0 := by have := hi v vX vW; omega
    rw [(hvs_int h _ _ _).2]
    have := norm_fs_sub h u0 u1 hS v (n v) (wr X δ Q y v)
    rwa [if_neg n1, sub_zero] at this
  have q0 : ∀ T : Finset (Fin N), 0 ≤ ∏ v ∈ T, B v := fun T => prod_nonneg fun v _ => B0 v
  refine (mul_le_mul (mul_le_mul_of_nonneg_left p1 C0) p2 (prod_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg C0 (mul_nonneg (by positivity) (q0 _)))).trans (le_of_eq ?_)
  change _ = C * ((u ^ 3)⁻¹) ^ W.card * ∏ v ∈ X, B v
  rw [← prod_sdiff WX]
  ring

lemma mem_E' {S : Type*} [MeasurableSpace S] (D : Sys (Fin N) S) (A : Finset (Fin N)) (e : Sym2 (Fin N)) :
    e ∈ D.E A ↔ e ∈ D.G.edgeFinset ∧ ∀ w ∈ e, w ∈ A := by
  simp [Sys.E]

section
variable (h : Loc0 Δ j a x) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j) {hh : Fin N → ℂ}
  (hh' : ∃ u, 0 < u ∧ u ≤ 1 ∧ SmallShift Δ u hh)
include h ht hT hh'

/-- `T` after the Gaussian representation. -/
lemma representC {δ u : ℝ} (δ0 : 0 < δ) (δk : δ ≤ kap Δ / 8) (δu : 9 * δ ≤ u ^ 2) (u0 : 0 < u) (u1 : u ≤ 1)
    (hS : SmallShift Δ u hh) (X : Finset (Fin N)) (n : Fin N → ℕ)
    (n0 : ∀ v ∉ X, n v = 0) (Q : Fin N → Fin N → ℂ) (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q)
    (θ : Sym2 (Fin N) → ℝ) (H : Finset (Sym2 (Fin N))) :
    (DtC (G := G) h t T ht hT hh').T X n Q θ H
      = ∑ H' ∈ ((DtC (G := G) h t T ht hT hh').E X).powerset,
          ∫ y, (∫ s, FFs h hh X n δ Q (Mf G j a t θ H H') y s
            ∂(Measure.pi fun _ => arc.prod γ)) ∂(πy N) := by
  set D := DtC (G := G) h t T ht hT hh' with hD
  have bM : ∀ H' s, ‖Mf G j a t θ H H' s‖ ≤ (∑ e ∈ H, ‖(1:ℂ)‖ * 0) + ‖(1:ℂ)‖ *
      ((3 * (T * R0 Δ ^ 2 / j) ^ 2) ^ H.card
        * (∏ e ∈ H', (|θ e| * (3 * (T * R0 Δ ^ 2 / j) ^ 2)))) := by
    intro H' s
    simp only [mul_zero, sum_const_zero, zero_add, norm_one, one_mul]
    unfold Mf
    rw [norm_mul, norm_prod, norm_prod, ← prod_const]
    refine mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => Rf_le G j a h ht hT e _)
      (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_) (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_nonneg fun _ _ => by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Rf_le G j a h ht hT e _) (abs_nonneg _)
  have iF : ∀ H', Integrable (Function.uncurry fun s y => FFs h hh X n δ Q (Mf G j a t θ H H') y s)
      ((Measure.pi fun _ : Fin N => arc.prod γ).prod (πy N)) := fun H' =>
    FFs_int h X n n0 δ0 δu hQ _ (Mf_meas h θ H H') (bM H') u0 u1 hS
  have pt : ∀ s : Fin N → ℝ × ℝ, D.f X n Q θ H s
      = ∑ H' ∈ (D.E X).powerset, ∫ y, FFs h hh X n δ Q (Mf G j a t θ H H') y s ∂(πy N) := by
    intro s
    set z : Fin N → ℂ := fun v => zet j a x (s v).1 (s v).2 with hz
    set c : ℂ := (∏ v, rhoS (j := j) (a := a) (x := x) hh v (s v)) * ∏ v ∈ X, z v ^ n v with hc
    have e1 : ∀ H' y, FFs h hh X n δ Q (Mf G j a t θ H H') y s
        = c * Mf G j a t θ H H' s * cexp (∑ v, z v * wr X δ Q y v) := by
      intro H' y
      rw [FFs_eq h hh X n n0]
      simp only [hc, hz]
      ring
    simp only [e1, integral_const_mul, realise X δ0 sym z]
    have e2 : D.f X n Q θ H s = c * cexp ((1 / 2) * ∑ u ∈ X, ∑ v ∈ X, Q u v * z u * z v)
        * (∏ e ∈ H, Rf G j a t e fun v => (s v).1)
        * ∏ e ∈ D.E X, (1 + (θ e : ℂ) * Rf G j a t e fun v => (s v).1) := by
      rfl
    rw [e2, prod_one_add, mul_sum]
    refine sum_congr rfl fun H' _ => ?_
    unfold Mf
    ring
  have iy : ∀ H', Integrable (fun s => ∫ y, FFs h hh X n δ Q (Mf G j a t θ H H') y s ∂(πy N))
      (Measure.pi fun _ => arc.prod γ) := fun H' => (iF H').integral_prod_left
  unfold Sys.T
  show ∫ s, D.f X n Q θ H s ∂(Measure.pi fun _ => arc.prod γ) = _
  rw [integral_congr_ae (Eventually.of_forall pt), integral_finsetSum _ fun H' _ => iy H']
  exact sum_congr rfl fun H' _ => integral_integral_swap (iF H')

/-- The base bound of the majorant. -/
lemma baseC_le {δ u : ℝ} (δ0 : 0 < δ) (δk : δ ≤ kap Δ / 8) (u0 : 0 < u) (u1 : u ≤ 1)
    (δu : 9 * δ ≤ u ^ 2) (hS : SmallShift Δ u hh) (hdeg : ∀ v, G.degree v ≤ j)
    (hβ : j * (3 * (T * R0 Δ ^ 2 / j) ^ 2 * (u ^ 6)⁻¹) ≤ 1)
    (X : Finset (Fin N)) (n : Fin N → ℕ) (n0 : ∀ v ∉ X, n v = 0) (Q : Fin N → Fin N → ℂ)
    (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q) (θ : Sym2 (Fin N) → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (H : Finset (Sym2 (Fin N))) (hH : ∀ e ∈ H, ∀ w ∈ e, w ∈ X) (hi : Inv X n H) :
    ‖(DtC (G := G) h t T ht hT hh').T X n Q θ H‖
      ≤ (3 * (T * R0 Δ ^ 2 / j) ^ 2 * (u ^ 6)⁻¹) ^ H.card
        * ∏ v ∈ X, (4 * Real.exp 1 * C3s Δ) * (n v).factorial * u ^ (3 - n v) := by
  set α := 3 * (T * R0 Δ ^ 2 / j) ^ 2 with hα
  set β := α * (u ^ 6)⁻¹ with hβdef
  have α0 : 0 ≤ α := by positivity
  have β0 : 0 ≤ β := by positivity
  have C30 := (C3s_pos Δ).le
  set P := ∏ v ∈ X, C3s Δ * (n v).factorial * u ^ (3 - n v) with hP
  have P0 : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  rw [representC h ht hT hh' δ0 δk δu u0 u1 hS X n n0 Q sym hQ θ H]
  set D := DtC (G := G) h t T ht hT hh' with hD
  have term : ∀ H' ∈ (D.E X).powerset,
      ‖∫ y, (∫ s, FFs h hh X n δ Q (Mf G j a t θ H H') y s
          ∂(Measure.pi fun _ => arc.prod γ)) ∂(πy N)‖
        ≤ β ^ H.card * β ^ H'.card * (P * 4 ^ X.card) := by
    intro H' hH'
    rw [mem_powerset] at hH'
    set W : Finset (Fin N) := univ.filter fun v => ∃ e ∈ H ∪ H', v ∈ e with hW
    have inX : ∀ e ∈ H ∪ H', ∀ w ∈ e, w ∈ X := by
      intro e he w hw
      rcases mem_union.1 he with he | he
      · exact hH e he w hw
      · exact ((mem_E' D X e).1 (hH' he)).2 w hw
    have WX : W ⊆ X := by
      intro v hv'
      obtain ⟨e, he, m⟩ := (mem_filter.1 hv').2
      exact inX e he v m
    have Wc : W.card ≤ 2 * (H.card + H'.card) := by
      have sub : W ⊆ (H ∪ H').biUnion fun e => univ.filter fun v => v ∈ e := by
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
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_sum fun e _ => two e).trans ?_
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_union_le _ _)
    have dep : ∀ s s' : Fin N → ℝ × ℝ, (∀ v ∈ W, s v = s' v) → Mf G j a t θ H H' s = Mf G j a t θ H H' s' := by
      intro s s' hs
      have r : ∀ e ∈ H ∪ H', Rf G j a t e (fun v => (s v).1) = Rf G j a t e (fun v => (s' v).1) := by
        intro e he
        refine Rf_dep G j a t e _ _ fun v m => ?_
        rw [hs v (mem_filter.2 ⟨mem_univ _, e, he, m⟩)]
      have p1 : ∏ e ∈ H, Rf G j a t e (fun v => (s v).1) = ∏ e ∈ H, Rf G j a t e (fun v => (s' v).1) :=
        prod_congr rfl fun e he => r e (mem_union_left _ he)
      have p2 : ∏ e ∈ H', (θ e : ℂ) * Rf G j a t e (fun v => (s v).1)
          = ∏ e ∈ H', (θ e : ℂ) * Rf G j a t e (fun v => (s' v).1) :=
        prod_congr rfl fun e he => by rw [r e (mem_union_right _ he)]
      unfold Mf
      rw [p1, p2]
    have hi' : ∀ v ∈ X, v ∉ W → 1 ≤ n v := by
      intro v vX vW
      rcases hi v vX with c | ⟨e, he, m⟩
      · exact c
      · exact absurd (mem_filter.2 ⟨mem_univ _, e, mem_union_left _ he, m⟩) vW
    have uW : α ^ (H.card + H'.card) * ((u ^ 3)⁻¹) ^ W.card ≤ β ^ H.card * β ^ H'.card := by
      have h1 : (1:ℝ) ≤ (u ^ 3)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ u0.le u1)
      have h2 : ((u ^ 3)⁻¹) ^ W.card ≤ ((u ^ 6)⁻¹) ^ (H.card + H'.card) := by
        refine (pow_le_pow_right₀ h1 Wc).trans (le_of_eq ?_)
        rw [pow_mul]
        congr 1
        rw [inv_pow, ← pow_mul]
      refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg α0 _)).trans (le_of_eq ?_)
      rw [← mul_pow, ← hβdef, pow_add]
    have inner : ∀ y, ‖∫ s, FFs h hh X n δ Q (Mf G j a t θ H H') y s ∂(Measure.pi fun _ => arc.prod γ)‖
        ≤ β ^ H.card * β ^ H'.card * P
          * Real.exp (∑ u ∈ X, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
      intro y
      refine (norm_FFs_le h hh X n n0 δ Q W WX _ dep
        (Mf_le h ht hT hθ H H') hi' u0 u1 hS y).trans ?_
      have q := prod_Bs_le (Δ := Δ) X n δ0 hQ u0 δu y
      refine (mul_le_mul uW q (prod_nonneg fun _ _ => Bs_nonneg _ _ _ u0.le)
        (by positivity)).trans (le_of_eq ?_)
      rw [hP]; ring
    obtain ⟨ie, be⟩ := int_exp_sq_pi X
    refine (norm_integral_le_of_norm_le (ie.const_mul (β ^ H.card * β ^ H'.card * P))
      (Eventually.of_forall inner)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left be (by positivity)).trans (le_of_eq (by ring))
  refine (norm_sum_le _ _).trans ((sum_le_sum term).trans ?_)
  have su : ∑ H' ∈ (D.E X).powerset, β ^ H'.card = (1 + β) ^ (D.E X).card := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow β 1 (D.E X)]
    exact sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
  have cardE : (D.E X).card ≤ j * X.card := by
    have sub : D.E X ⊆ X.biUnion fun v => G.incidenceFinset v := by
      intro e he
      obtain ⟨he1, he2⟩ := (mem_E' D X e).1 he
      induction e using Sym2.ind with
      | _ p q =>
        refine mem_biUnion.2 ⟨p, he2 p (Sym2.mem_mk_left _ _), ?_⟩
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.1 he1, Sym2.mem_mk_left _ _⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simp only [SimpleGraph.card_incidenceFinset_eq_degree]
    refine (sum_le_sum fun v _ => hdeg v).trans (le_of_eq ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have ex : (1 + β) ^ (D.E X).card ≤ Real.exp 1 ^ X.card := by
    have h1 : 1 + β ≤ Real.exp β := by rw [add_comm]; exact Real.add_one_le_exp β
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have c : ((D.E X).card : ℝ) ≤ j * X.card := by exact_mod_cast cardE
    have := mul_le_mul_of_nonneg_right c β0
    have := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg (α := ℝ) X.card)
    nlinarith
  have e1 : ∑ H' ∈ (D.E X).powerset, β ^ H.card * β ^ H'.card * (P * 4 ^ X.card)
      = β ^ H.card * (P * 4 ^ X.card) * (1 + β) ^ (D.E X).card := by
    rw [← su, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have e2 : ∏ v ∈ X, (4 * Real.exp 1 * C3s Δ) * (n v).factorial * u ^ (3 - n v)
      = P * 4 ^ X.card * Real.exp 1 ^ X.card := by
    rw [hP, ← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [e1, e2]
  refine (mul_le_mul_of_nonneg_left ex (mul_nonneg (pow_nonneg β0 _) (by positivity))).trans
    (le_of_eq (by ring))

/-- The one-point cluster. -/
lemma singleC_le {δ u : ℝ} (δ0 : 0 < δ) (δk : δ ≤ kap Δ / 8) (u0 : 0 < u) (u1 : u ≤ 1)
    (δu : 9 * δ ≤ u ^ 2) (hS : SmallShift Δ u hh) (Q : Fin N → Fin N → ℂ)
    (sym : ∀ u v, Q u v = Q v u) (hQ : Op δ Q) (x0 : Fin N) :
    ‖(DtC (G := G) h t T ht hT hh').T {x0} 0 Q 1 ∅ - 1‖ ≤ 4 * C3s Δ * u ^ 3 := by
  rw [representC h ht hT hh' δ0 δk δu u0 u1 hS {x0} 0 (fun _ _ => rfl) Q sym hQ 1 ∅]
  set D := DtC (G := G) h t T ht hT hh' with hD
  have E0 : D.E {x0} = ∅ := by
    refine eq_empty_of_forall_notMem fun e he' => ?_
    obtain ⟨he, c⟩ := (mem_E' D {x0} e).1 he'
    induction e using Sym2.ind with
    | _ p q =>
      have h1 := mem_singleton.1 (c p (Sym2.mem_mk_left _ _))
      have h2 := mem_singleton.1 (c q (Sym2.mem_mk_right _ _))
      rw [SimpleGraph.mem_edgeFinset] at he
      exact he.ne (h1.trans h2.symm)
  rw [E0, powerset_empty, sum_singleton]
  have M1 : Mf G j a t 1 ∅ ∅ = fun _ => 1 := by
    funext s; simp [Mf]
  have inner : ∀ y, ∫ s, FFs h hh {x0} 0 δ Q (Mf G j a t 1 ∅ ∅) y s
        ∂(Measure.pi fun _ => arc.prod γ)
      = fs j a x (hh x0) 0 (wr {x0} δ Q y x0) := by
    intro y
    simp only [FFs, M1, mul_one, Pi.zero_apply]
    rw [integral_fintype_prod_eq_prod (fun v => hvs j a x (hh v) 0 (wr {x0} δ Q y v))
      (μ := fun _ => arc.prod γ)]
    simp only [(hvs_int h _ _ _).2]
    refine prod_eq_single x0 (fun v _ hv' => ?_) (fun c => absurd (mem_univ _) c)
    rw [wr_out {x0} δ Q y (by simpa using hv'), fs_zero h u0 u1 hS]
  simp only [inner]
  have bd : ∀ y, ‖fs j a x (hh x0) 0 (wr {x0} δ Q y x0) - 1‖
      ≤ C3s Δ * u ^ 3 * Real.exp (∑ u ∈ {x0}, (y (u, 0) ^ 2 + y (u, 1) ^ 2) / 4) := by
    intro y
    have h1 := norm_fs_sub h u0 u1 hS x0 0 (wr {x0} δ Q y x0)
    simp only [if_true, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at h1
    have h2 := prod_Bs_le (Δ := Δ) {x0} 0 δ0 hQ u0 δu y
    simp only [prod_singleton, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at h2
    exact h1.trans h2
  obtain ⟨ie, be⟩ := int_exp_sq_pi ({x0} : Finset (Fin N))
  have iff : Integrable (fun y => fs j a x (hh x0) 0 (wr {x0} δ Q y x0)) (πy N) := by
    have m : AEStronglyMeasurable (fun y => fs j a x (hh x0) 0 (wr {x0} δ Q y x0) - 1) (πy N) := by
      have cw := continuous_wr {x0} δ Q x0
      have : StronglyMeasurable fun w => ff j a x 0 w := by
        refine StronglyMeasurable.integral_prod_right (f := fun w φ => rho j a x φ * kk j a x 0 w φ) ?_
        have c1 : StronglyMeasurable fun p : ℂ × ℝ => kk j a x 0 p.1 p.2 := by
          refine StronglyMeasurable.integral_prod_right (f := fun (p : ℂ × ℝ) z =>
            zet j a x p.2 z ^ 0 * cexp (zet j a x p.2 z * p.1)) (Continuous.stronglyMeasurable ?_)
          have := cont_eta h
          unfold zet Function.uncurry
          fun_prop
        exact (((cont_rho h).comp continuous_snd).stronglyMeasurable.mul c1)
      exact (((this.comp_measurable (cw.measurable.add_const (hh x0))).mul_const _).sub
        stronglyMeasurable_const).aestronglyMeasurable
    have i1 := (ie.const_mul (C3s Δ * u ^ 3)).mono' m (Eventually.of_forall bd)
    have := i1.add (integrable_const (1:ℂ))
    exact this.congr (Eventually.of_forall fun y => by simp)
  have e : (∫ y, fs j a x (hh x0) 0 (wr {x0} δ Q y x0) ∂(πy N)) - 1
      = ∫ y, (fs j a x (hh x0) 0 (wr {x0} δ Q y x0) - 1) ∂(πy N) := by
    rw [integral_sub iff (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e]
  refine (norm_integral_le_of_norm_le (ie.const_mul _) (Eventually.of_forall bd)).trans ?_
  rw [integral_const_mul]
  rw [card_singleton, pow_one] at be
  have C30 := (C3s_pos Δ).le
  refine (mul_le_mul_of_nonneg_left be (by positivity)).trans (le_of_eq (by ring))

end

end

end BoundedDegree.Local.Core.Poly
