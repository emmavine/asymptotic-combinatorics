module

public import DenseHost.Templates.PartIIMain
public import DenseHost.Templates.MainOfPartII

@[expose] public section

/-!
# Part (ii) of the theorem, and the theorem of the article
-/

namespace DenseHost.Templates

open Finset Filter Matrix Polynomial OneFactorizations OneFactorizations.Common DenseHost.Blocks
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N g n : ℕ} {G : SimpleGraph (Fin N)} {c₀ β : ℝ}

/-- `log (1 + u) = u + O(u²)`. -/
lemma log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 1
  rw [sum_range_one, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have e : Real.log (1 + u) - u = -u + Real.log (1 + u) := by ring
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith [abs_nonneg u])]
  nlinarith [sq_nonneg u, sq_abs u, abs_nonneg u]

/-- The two first moments of `F = D Ξ` in `z d/dz`, from a bound near `1`. -/
lemma theta_close (n : ℕ) (cc : ℕ → ℂ) (q η : ℝ)
    (h : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖∑ j ∈ range (n + 1), cc j * z ^ j - Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4)‖ ≤ η) :
    ‖∑ j ∈ range (n + 1), cc j * (j : ℂ) ^ 2 -
      Complex.exp (1 / 2 + (q : ℂ) / 4) * (((q : ℂ) ^ 2 + 6 * q + 3) / 4)‖ ≤ 3 * η := by
  set D0 : ℂ → ℂ := fun z => Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4) with hD0
  set D1 : ℂ → ℂ := fun z => D0 z * (1 / 2 + z * q / 2) with hD1
  set D2 : ℂ → ℂ := fun z => D0 z * ((1 / 2 + z * q / 2) ^ 2 + q / 2) with hD2
  set P0 : ℂ → ℂ := fun z => ∑ j ∈ range (n + 1), cc j * z ^ j with hP0
  set P1 : ℂ → ℂ := fun z => ∑ j ∈ range (n + 1), cc j * ((j : ℂ) * z ^ (j - 1)) with hP1
  set P2 : ℂ → ℂ := fun z => ∑ j ∈ range (n + 1), cc j * ((j : ℂ) * (((j - 1 : ℕ) : ℂ) * z ^ (j - 1 - 1)))
    with hP2
  have d0 : ∀ z, HasDerivAt D0 (D1 z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ => z / 2 + z ^ 2 * (q : ℂ) / 4) (1 / 2 + z * q / 2) z := by
      have := ((hasDerivAt_id z).div_const 2).add (((hasDerivAt_pow 2 z).mul_const (q : ℂ)).div_const 4)
      refine this.congr_deriv ?_
      push_cast; ring
    exact h1.cexp
  have d1 : ∀ z, HasDerivAt D1 (D2 z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ => 1 / 2 + z * (q : ℂ) / 2) (q / 2) z := by
      have := (((hasDerivAt_id z).mul_const (q : ℂ)).div_const 2).const_add (1 / 2 : ℂ)
      refine this.congr_deriv ?_
      ring
    refine ((d0 z).mul h1).congr_deriv ?_
    simp only [hD1, hD2]; ring
  have p0 : ∀ z, HasDerivAt P0 (P1 z) z := fun z =>
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j z).const_mul (cc j)
  have p1 : ∀ z, HasDerivAt P1 (P2 z) z := fun z =>
    HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pow (j - 1) z).const_mul (j : ℂ)).const_mul (cc j)
  set F : ℂ → ℂ := fun z => P0 z - D0 z with hF
  have f0 : ∀ z, HasDerivAt F (P1 z - D1 z) z := fun z => (p0 z).sub (d0 z)
  have df : deriv F = fun z => P1 z - D1 z := funext fun z => (f0 z).deriv
  have ddf : deriv (deriv F) 1 = P2 1 - D2 1 := by
    rw [df]; exact ((p1 1).sub (d1 1)).deriv
  have hd : Differentiable ℂ F := fun z => (f0 z).differentiableAt
  have sph : ∀ z ∈ Metric.sphere (1 : ℂ) 1, ‖F z‖ ≤ η := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    refine h z ?_
    have := norm_le_norm_add_norm_sub' z 1
    rw [norm_one, hz] at this
    linarith
  have b1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl sph
  have b2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 one_pos hd.diffContOnCl sph
  rw [iteratedDeriv_succ, iteratedDeriv_one, ddf] at b2
  rw [df] at b1
  simp only [Nat.factorial, Nat.succ_eq_add_one, one_pow, div_one] at b1 b2
  norm_num at b2
  have eS : ∑ j ∈ range (n + 1), cc j * (j : ℂ) ^ 2 = P2 1 + P1 1 := by
    simp only [hP1, hP2, one_pow, mul_one, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases j with _ | j
    · simp
    · rw [Nat.add_sub_cancel]; push_cast; ring
  have eD : Complex.exp (1 / 2 + (q : ℂ) / 4) * (((q : ℂ) ^ 2 + 6 * q + 3) / 4) = D2 1 + D1 1 := by
    simp only [hD1, hD2, hD0, one_pow, one_mul]
    ring
  rw [eS, eD, show P2 1 + P1 1 - (D2 1 + D1 1) = (P2 1 - D2 1) + (P1 1 - D1 1) by ring]
  refine (norm_add_le _ _).trans ?_
  linarith

set_option maxHeartbeats 4000000 in
/-- **Part (ii)**. -/
theorem partII : DenseHost.PartII := by
  intro c₀ hc δ hδ hδ1 ε hε
  set c := c₀⁻¹ with hcd
  have c0 : 0 < c := inv_pos.2 hc
  set κ := 8 * Real.sqrt (Real.exp 1 * (136 / c₀)) with hκ
  have κ0 : 0 < κ := mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos (Real.exp_pos 1) (div_pos (by norm_num) hc)))
  set K := 2 * Real.exp 1 * κ ^ 2 with hK
  have K0 : 0 < K := by positivity
  set Kx := K * 56 with hKx
  have Kx0 : 0 < Kx := by positivity
  set T0 : ℕ := ⌈4 / δ⌉₊ + 1 with hT0
  have hT : 4 ≤ δ * T0 := by
    have h1 : 4 / δ ≤ (T0 : ℝ) := by
      rw [hT0]; push_cast
      exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    rw [div_le_iff₀ hδ] at h1; linarith
  set B := K * κ * Real.sqrt T0 with hB
  set C1 := 2 * κ ^ 5 + 2048 * κ ^ 7 + T0 * B ^ 3 with hC1
  set E1 := C1 + 2 * Kx ^ T0 with hE1
  have E10 : 0 ≤ E1 := by positivity
  set CM := (136 / c₀) ^ 2 + (136 / c₀) ^ 3 with hCM
  have CM0 : 0 ≤ CM := by positivity
  set CX := CM + E1 with hCX
  have CX0 : 0 ≤ CX := by positivity
  set CD := Real.exp (5 + 16 * c) with hCD
  set Cη := Real.exp (1 + c) * (8 * c) + CD * CX with hCη
  have Cη0 : 0 ≤ Cη := by positivity
  have S40 := S4_nonneg
  set M2 := 12 * (136 / c₀) ^ 2 * (1 + c) ^ 2 with hM2
  set M3 := (136 / c₀) ^ 2 * (1 + c) + 1 with hM3
  set M4 := 8 * c * ((c ^ 2 + 6 * c + 3) / 4) with hM4
  set Cf := E1 + M2 + M3 + M4 + 9 * Cη + 6 * CD * S4 + 1 with hCf
  have M20 : 0 ≤ M2 := by positivity
  have M30 : 0 ≤ M3 := by positivity
  have M40 : 0 ≤ M4 := by positivity
  have CDS : 0 ≤ CD * S4 := mul_nonneg (Real.exp_nonneg _) S40
  have Cf0 : 0 < Cf := by rw [hCf]; linarith
  set amax := (c ^ 2 + 2 * c) / 6 with hamax
  have amax0 : 0 ≤ amax := by positivity
  set β1 := min (min (1 / 100000) (1 / (512 * (1 + c)))) (1 / (2 * Kx) ^ 2) with hβ1d
  have β10 : 0 < β1 := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  set τ := min (ε / 4) (1 / 2) with hτd
  have τ0 : 0 < τ := lt_min (by linarith) (by norm_num)
  have ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 * ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ β1 ∧
      B * ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 ∧ CX / ((2 * n : ℕ) : ℝ) ≤ 1 ∧
      Cf * ((2 * n : ℕ) : ℝ) ^ (-δ) ≤ τ ∧ Cf * ((2 * n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ ∧
      2 * (amax + 1) ^ 2 / ((2 * n : ℕ) : ℝ) ≤ ε / 2 ∧ (amax + 1) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 1, ev_rpow_le hδ 1 β10,
      ev_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num) B one_pos, ev_div_le CX one_pos, ev_rpow_le hδ Cf τ0,
      ev_rpow_le (show (0 : ℝ) < 1 / 2 by norm_num) Cf τ0,
      ev_div_le (2 * (amax + 1) ^ 2) (show 0 < ε / 2 by linarith),
      ev_div_le (amax + 1) (show (0 : ℝ) < 1 / 2 by norm_num)] with n a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨n₀, fun n hn g G hG => ?_⟩
  obtain ⟨n1, e1, e2, e3, e4, e5, e6, e7⟩ := hn₀ n hn
  let N : ℕ := 2 * n
  have hN : N = 2 * n := rfl
  replace e1 : 1 * (N : ℝ) ^ (-δ) ≤ β1 := e1
  replace e2 : B * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := e2
  replace e3 : CX / (N : ℝ) ≤ 1 := e3
  replace e4 : Cf * (N : ℝ) ^ (-δ) ≤ τ := e4
  replace e5 : Cf * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ τ := e5
  replace e6 : 2 * (amax + 1) ^ 2 / (N : ℝ) ≤ ε / 2 := e6
  replace e7 : (amax + 1) / (N : ℝ) ≤ 1 / 2 := e7
  have N0 : 0 < N := by omega
  have NR : (0 : ℝ) < N := by exact_mod_cast N0
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  set β := (N : ℝ) ^ (-δ) with hβ
  have β0 : 0 < β := Real.rpow_pos_of_pos NR _
  rw [one_mul] at e1
  have βa : β ≤ 1 / 100000 := e1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have βb : β ≤ 1 / (512 * (1 + c)) := e1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have βc : β ≤ 1 / (2 * Kx) ^ 2 := e1.trans (min_le_right _ _)
  have βc' : 512 * (β * c) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at βb
    have := β0.le
    nlinarith
  have H : Hyp G g c₀ β := ⟨hc, hG.regular, hG.dense, hG.norm_le, N0, β0, βa⟩
  set q := qq N g with hq
  have q0 : 0 ≤ q := H.q0
  have qc : q ≤ c := H.qc
  have βq : β * q ≤ β * c := mul_le_mul_of_nonneg_left qc β0.le
  set sh := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hsh
  have sh0 : 0 < sh := Real.rpow_pos_of_pos NR _
  have sh1 : sh ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos N1 (by norm_num)
  have shs : sh = 1 / Real.sqrt N := by
    rw [hsh, Real.rpow_neg NR.le, ← Real.sqrt_eq_rpow, one_div]
  have invsh : 1 / (N : ℝ) ≤ sh := by
    rw [hsh, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le N1 (by norm_num)
  -- the size of `Q`
  have sqβ : Real.sqrt β = (N : ℝ) ^ (-δ / 2) := by
    rw [hβ, Real.sqrt_eq_rpow, ← Real.rpow_mul NR.le]; congr 1; ring
  have hQ : K * (56 * Real.sqrt β) ≤ 1 / 2 := by
    have h1 : Real.sqrt β ≤ 1 / (2 * Kx) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, one_pow]; exact βc
    have h2 := mul_le_mul_of_nonneg_left h1 Kx0.le
    rw [show Kx * (1 / (2 * Kx)) = 1 / 2 by field_simp] at h2
    rw [show K * (56 * Real.sqrt β) = Kx * Real.sqrt β by rw [hKx]; ring]
    exact h2
  have hQT : (K * (56 * Real.sqrt β)) ^ T0 ≤ Kx ^ T0 / (N : ℝ) ^ 2 := by
    rw [show K * (56 * Real.sqrt β) = Kx * Real.sqrt β by rw [hKx]; ring, mul_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : Real.sqrt β ^ T0 = (N : ℝ) ^ (-δ / 2 * T0) := by
      rw [sqβ, Real.rpow_mul NR.le, Real.rpow_natCast]
    have e' : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg NR.le, Real.rpow_two]
    rw [e, e']
    exact Real.rpow_le_rpow_of_exponent_le N1 (by nlinarith)
  have hBs : K * κ * Real.sqrt T0 / Real.sqrt N ≤ 1 := by
    rw [← hB, div_eq_mul_one_div, ← shs]; exact e2
  -- `Ξ`
  have xi : ∀ z : ℂ, ‖z‖ ≤ 8 → ‖Xi G g z - 1 - Mx (fun a b => Xm G g z a b)‖ ≤ E1 * sh / N := by
    intro z hz
    refine (H.Xi_rest T0 κ hκ K hK hQ hBs z hz).trans ?_
    rw [← hB, ← hC1]
    have h1 : C1 / ((N : ℝ) * Real.sqrt N) = C1 * sh / N := by rw [shs]; field_simp
    have h2 : 2 * (K * (56 * Real.sqrt β)) ^ T0 ≤ 2 * Kx ^ T0 * sh / N := by
      refine (mul_le_mul_of_nonneg_left hQT zero_le_two).trans ?_
      have e : 2 * (Kx ^ T0 / (N : ℝ) ^ 2) = 2 * Kx ^ T0 * (1 / N) / N := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left invsh (by positivity)) NR.le
    rw [h1, show E1 * sh / N = C1 * sh / N + 2 * Kx ^ T0 * sh / N by rw [hE1]; ring]
    exact add_le_add le_rfl h2
  have xi1 : ∀ z : ℂ, ‖z‖ ≤ 8 → ‖Xi G g z - 1‖ ≤ CX / N := by
    intro z hz
    have h1 := (xi z hz).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right E10 sh1) NR.le)
    have h2 := H.Mx_le z hz
    rw [← hCM] at h2
    have e : Xi G g z - 1 = (Xi G g z - 1 - Mx (fun a b => Xm G g z a b)) + Mx (fun a b => Xm G g z a b) := by
      ring
    rw [e, show CX / (N : ℝ) = E1 / N + CM / N by rw [hCX]; ring]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- `D`
  obtain ⟨h, hD, hh, h1v⟩ := H.Dz_exp
  rw [← hq] at hh h1v
  have qn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg q0]
  have quad : ∀ z : ℂ, ‖z / 2 + z ^ 2 * (q : ℂ) / 4‖ ≤ ‖z‖ / 2 + ‖z‖ ^ 2 * c / 4 := by
    intro z
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_div, Complex.norm_two]
    · rw [norm_div, norm_mul, norm_pow, qn, show ‖(4 : ℂ)‖ = 4 by norm_num]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qc (sq_nonneg _)) (by norm_num)
  have rb : ∀ (z : ℂ) (R : ℝ), ‖z‖ ≤ R → R ≤ 8 → ‖h z - z / 2 - z ^ 2 * (q : ℂ) / 4‖ ≤ R ^ 3 * (β * c) / 2 := by
    intro z R hz hR
    refine (hh z (hz.trans hR)).trans (div_le_div_of_nonneg_right ?_ zero_le_two)
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 3) βq (mul_nonneg β0.le q0)
      (pow_nonneg ((norm_nonneg _).trans hz) 3)
  have Dn : ∀ z : ℂ, ‖z‖ ≤ 8 → ‖Dz G g z‖ ≤ CD := by
    intro z hz
    rw [hD z hz, Complex.norm_exp, hCD]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    have e : h z = (h z - z / 2 - z ^ 2 * (q : ℂ) / 4) + (z / 2 + z ^ 2 * (q : ℂ) / 4) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a1 := rb z 8 hz le_rfl
    have a2 := quad z
    have a3 : ‖z‖ ^ 2 * c ≤ 64 * c :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)) c0.le
    linarith
  set cc : ℕ → ℂ := fun j => cj (Rc G g) 1 j with hcc
  have key : ∀ z : ℂ, ‖z‖ ≤ 8 → ∑ j ∈ range (n + 1), cc j * z ^ j = Dz G g z * Xi G g z :=
    fun z hz => H.series hN z hz
  have coef : ∀ j ∈ range (n + 1), ‖cc j‖ ≤ 2 * CD / 8 ^ j := by
    intro j hj
    set P : ℂ[X] := ∑ i ∈ range (n + 1), monomial i (cc i) with hP
    have hev : ∀ z : ℂ, P.eval z = ∑ i ∈ range (n + 1), cc i * z ^ i := by
      intro z
      rw [hP, eval_finsetSum]
      exact sum_congr rfl fun i _ => by rw [eval_monomial]
    have hco : P.coeff j = cc j := by
      rw [hP, finsetSum_coeff]
      simp only [coeff_monomial, Finsupp.single_apply]
      rw [sum_ite_eq' (range (n + 1)) j, if_pos hj]
    have h1 := OneFactorizations.norm_coeff_le P j 8 (2 * CD) (by norm_num) fun z hz => by
      have hz8 : ‖z‖ ≤ 8 := (mem_sphere_zero_iff_norm.1 hz).le
      rw [hev, key z hz8, norm_mul, mul_comm (2 : ℝ) CD]
      refine mul_le_mul (Dn z hz8) ?_ (norm_nonneg _) (Real.exp_nonneg _)
      have h3 := norm_le_norm_add_norm_sub' (Xi G g z) 1
      rw [norm_one] at h3
      have := (xi1 z hz8).trans e3
      linarith
    rwa [hco] at h1
  -- near `1`
  set η := Cη * (β + sh) with hη
  have near : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖∑ j ∈ range (n + 1), cc j * z ^ j -
      Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4)‖ ≤ η := by
    intro z hz
    have hz8 : ‖z‖ ≤ 8 := hz.trans (by norm_num)
    set r := h z - z / 2 - z ^ 2 * (q : ℂ) / 4 with hr
    have r1 : ‖r‖ ≤ 4 * (β * c) := (rb z 2 hz (by norm_num)).trans (le_of_eq (by ring))
    have r2 : ‖r‖ ≤ 1 := by
      have := mul_nonneg β0.le c0.le
      linarith
    have ed : Dz G g z = Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4) * Complex.exp r := by
      rw [hD z hz8, ← Complex.exp_add, hr]; congr 1; ring
    have e : ∑ j ∈ range (n + 1), cc j * z ^ j - Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4) =
        Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4) * (Complex.exp r - 1) + Dz G g z * (Xi G g z - 1) := by
      rw [key z hz8, ed]; ring
    rw [e]
    have a1 : ‖Complex.exp (z / 2 + z ^ 2 * (q : ℂ) / 4)‖ ≤ Real.exp (1 + c) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((quad z).trans ?_))
      have : ‖z‖ ^ 2 * c ≤ 4 * c :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)) c0.le
      linarith
    have a2 : ‖Complex.exp r - 1‖ ≤ 8 * c * β := by
      refine (Complex.norm_exp_sub_one_le r2).trans ?_
      linarith
    have a3 : ‖Xi G g z - 1‖ ≤ CX * sh := by
      refine (xi1 z hz8).trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left invsh CX0
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul a1 a2 (norm_nonneg _) (Real.exp_nonneg _))
      (mul_le_mul (Dn z hz8) a3 (norm_nonneg _) (Real.exp_nonneg _))).trans ?_
    have p1 : 0 ≤ Real.exp (1 + c) * (8 * c) * sh := mul_nonneg (by positivity) sh0.le
    have p2 : 0 ≤ CD * CX * β := mul_nonneg (mul_nonneg (Real.exp_nonneg _) CX0) β0.le
    have ex : η = Real.exp (1 + c) * (8 * c * β) + CD * (CX * sh) +
        (Real.exp (1 + c) * (8 * c) * sh + CD * CX * β) := by rw [hη, hCη]; ring
    rw [ex]
    exact le_add_of_nonneg_right (add_nonneg p1 p2)
  have th := theta_close n cc q η near
  -- the weights
  set bj : ℕ → ℝ := fun j => (N : ℝ) ^ j * (2 * n - 2 * j - 1).doubleFactorial / (2 * n - 1).doubleFactorial with hbj
  set S := ∑ j ∈ range (n + 1), cc j * (bj j : ℂ) with hS
  set θ := ∑ j ∈ range (n + 1), cc j * (j : ℂ) ^ 2 with hθ
  set P1 := ∑ j ∈ range (n + 1), cc j with hP1
  have Sb : ‖S - P1 - θ / N‖ ≤ 2 * CD * S4 / (N : ℝ) ^ 2 := by
    have e : S - P1 - θ / N = ∑ j ∈ range (n + 1), cc j * ((bj j - 1 - (j : ℝ) ^ 2 / N : ℝ) : ℂ) := by
      rw [hS, hP1, hθ, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [e]
    have t : ∀ j ∈ range (n + 1), ‖cc j * ((bj j - 1 - (j : ℝ) ^ 2 / N : ℝ) : ℂ)‖ ≤
        2 * CD / (N : ℝ) ^ 2 * ((j : ℝ) ^ 4 * (3 / 4) ^ j) := by
      intro j hj
      have h2 : |bj j - 1 - (j : ℝ) ^ 2 / N| ≤ (j : ℝ) ^ 4 * 6 ^ j / (N : ℝ) ^ 2 :=
        bj_second n j n1 (Nat.lt_succ_iff.1 (mem_range.1 hj))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (coef j hj) h2 (abs_nonneg _) (div_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))
        (by positivity))).trans_eq ?_
      rw [show (3 / 4 : ℝ) = 6 / 8 by norm_num, div_pow]
      ring
    refine (norm_sum_le _ _).trans ((sum_le_sum t).trans ?_)
    rw [← mul_sum, show 2 * CD * S4 / (N : ℝ) ^ 2 = 2 * CD / (N : ℝ) ^ 2 * S4 by ring]
    exact mul_le_mul_of_nonneg_left (S4_summable.sum_le_tsum _ fun _ _ => by positivity)
      (div_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _)) (sq_nonneg _))
  -- the number of matchings
  have gR := H.gR
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast gR.ne'
  have df0 : ((2 * n - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  set pref := ((2 * n - 1).doubleFactorial : ℝ) * ((g : ℝ) / (N : ℝ)) ^ n with hpref
  have pref0 : 0 < pref := by
    refine mul_pos ?_ (pow_pos (div_pos gR NR) _)
    exact_mod_cast Nat.doubleFactorial_pos _
  have count : ((numPM G : ℝ) : ℂ) = (pref : ℂ) * S := by
    have hser := card_pms_series (N := N) (k := 1) G N0.ne' (Rc G g) Hyp.Rcsym (g : ℂ) (fun a b => by
      rw [Rc, Matrix.map_apply, centred_apply]
      push_cast [apply_ite Complex.ofReal]
      field_simp
      ring) (by rw [mul_one, hN]; exact even_two_mul n)
    have e2n : N * 1 / 2 = n := by omega
    rw [e2n, card_pms_one] at hser
    rw [Complex.ofReal_natCast, hser, hS, hpref]
    push_cast
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have dfC : ((2 * n - 1).doubleFactorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have e3 : N * 1 - 2 * j - 1 = 2 * n - 2 * j - 1 := by omega
    rw [e3, hbj]
    push_cast
    simp only [hcc]
    field_simp
  -- the main term
  set hr := 1 / 2 + q / 4 +
    ∑' l : ℕ, (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) with hhr
  have D1 : Dz G g 1 = Complex.exp (hr : ℂ) := by rw [hD 1 (by norm_num), h1v]
  set a := (q ^ 2 + 2 * q) / 6 with ha
  have a0 : 0 ≤ a := by positivity
  have aa : a ≤ amax := by
    have := pow_le_pow_left₀ q0 qc 2
    rw [ha, hamax]; linarith
  set r1 := h 1 - 1 / 2 - (q : ℂ) / 4 with hr1
  have r1b : ‖r1‖ ≤ 4 * (β * c) := by
    have := rb 1 1 (by rw [norm_one]) (by norm_num)
    simp only [one_pow, one_mul] at this
    refine this.trans ?_
    have := mul_nonneg β0.le c0.le
    linarith
  have r1c : ‖r1‖ ≤ 1 := by
    have := mul_nonneg β0.le c0.le
    linarith
  set D0 := Complex.exp (1 / 2 + (q : ℂ) / 4) with hD0
  have eD : Complex.exp (hr : ℂ) = D0 * Complex.exp r1 := by
    rw [hD0, ← Complex.exp_add, hr1, h1v]; congr 1; ring
  have invD : ‖(Complex.exp (hr : ℂ))⁻¹‖ ≤ 3 := by
    rw [← Complex.exp_neg]
    have e : -(hr : ℂ) = -(1 / 2 + (q : ℂ) / 4) + -r1 := by rw [hr1, h1v]; ring
    rw [e, Complex.exp_add, norm_mul]
    have b1 : ‖Complex.exp (-(1 / 2 + (q : ℂ) / 4))‖ ≤ 1 := by
      have e' : -(1 / 2 + (q : ℂ) / 4) = ((-(1 / 2 + q / 4) : ℝ) : ℂ) := by push_cast; ring
      rw [e', Complex.norm_exp_ofReal, Real.exp_le_one_iff]
      linarith
    have b2 : ‖Complex.exp (-r1)‖ ≤ 3 := by
      rw [Complex.norm_exp]
      have h2 : (-r1).re ≤ 1 := (Complex.re_le_norm _).trans (by rw [norm_neg]; exact r1c)
      exact (Real.exp_le_exp.2 h2).trans (by linarith [Real.exp_one_lt_d9])
    exact (mul_le_mul b1 b2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  set sr := (numPM G : ℝ) / (pref * Real.exp hr) with hsr
  set Mv : ℝ := -(3 / 4) * (1 + q) ^ 2 / N + q * (q - 1) / (3 * N) with hMv
  have esr : (sr : ℂ) = S / Complex.exp (hr : ℂ) := by
    have pc : (pref : ℂ) ≠ 0 := by exact_mod_cast pref0.ne'
    rw [hsr, Complex.ofReal_div, count, Complex.ofReal_mul pref, Complex.ofReal_exp]
    exact mul_div_mul_left _ _ pc
  have main : |sr - (1 - a / N)| ≤ Cf * (β + sh) / N := by
    set Ξ := Xi G g 1 with hΞ
    set M := Mx (fun a b => Xm G g 1 a b) with hM
    set R1 := S - Complex.exp (hr : ℂ) * Ξ - D0 * (((q : ℂ) ^ 2 + 6 * q + 3) / 4) / N with hR1
    have P1e : P1 = Complex.exp (hr : ℂ) * Ξ := by
      have := key 1 (by norm_num)
      simp only [one_pow, mul_one] at this
      rw [hP1, this, D1]
    have R1b : ‖R1‖ ≤ 3 * η / N + 2 * CD * S4 / (N : ℝ) ^ 2 := by
      have e : R1 = (θ - D0 * (((q : ℂ) ^ 2 + 6 * q + 3) / 4)) / N + (S - P1 - θ / N) := by
        rw [hR1, P1e]; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ Sb)
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right th NR.le
    have eS : S / Complex.exp (hr : ℂ) - ((1 - a / N : ℝ) : ℂ) = (Ξ - 1 - M) + (M - (Mv : ℂ)) +
        (Complex.exp (-r1) - 1) * ((((q : ℂ) ^ 2 + 6 * q + 3) / 4) / N) + R1 * (Complex.exp (hr : ℂ))⁻¹ := by
      have SR : S = Complex.exp (hr : ℂ) * Ξ + D0 * (((q : ℂ) ^ 2 + 6 * q + 3) / 4) / N + R1 := by
        rw [hR1]; ring
      have d00 : D0 ≠ 0 := Complex.exp_ne_zero _
      have dr : Complex.exp r1 ≠ 0 := Complex.exp_ne_zero _
      have iden : ((1 - a / N : ℝ) : ℂ) = 1 + (Mv : ℂ) + (((q : ℂ) ^ 2 + 6 * q + 3) / 4) / N := by
        rw [ha, hMv]; push_cast; field_simp; ring
      rw [iden, SR, eD, Complex.exp_neg]
      field_simp
      ring
    have t1 : ‖Ξ - 1 - M‖ ≤ E1 * sh / N := xi 1 (by norm_num)
    have t2 : ‖M - (Mv : ℂ)‖ ≤ M2 * β / N + M3 * sh / N := by
      have h1 := H.Mx_one
      rw [← hq, ← hcd, ← hMv, ← hM, ← hM2, ← hM3] at h1
      refine h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ NR.le))
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left invsh M30
    have t3 : ‖(Complex.exp (-r1) - 1) * ((((q : ℂ) ^ 2 + 6 * q + 3) / 4) / N)‖ ≤ M4 * β / N := by
      have h1 : ‖Complex.exp (-r1) - 1‖ ≤ 8 * c * β := by
        refine (Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact r1c)).trans ?_
        rw [norm_neg]; linarith
      have h2 : ‖((q : ℂ) ^ 2 + 6 * q + 3) / 4‖ ≤ (c ^ 2 + 6 * c + 3) / 4 := by
        have e : ((q : ℂ) ^ 2 + 6 * q + 3) / 4 = (((q ^ 2 + 6 * q + 3) / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have := pow_le_pow_left₀ q0 qc 2
        linarith
      rw [norm_mul, norm_div _ (N : ℂ), Complex.norm_natCast]
      refine (mul_le_mul h1 (div_le_div_of_nonneg_right h2 NR.le) (div_nonneg (norm_nonneg _) NR.le)
        (mul_nonneg (mul_nonneg (by norm_num) c0.le) β0.le)).trans_eq ?_
      rw [hM4]; ring
    have t4 : ‖R1 * (Complex.exp (hr : ℂ))⁻¹‖ ≤ 9 * η / N + 6 * CD * S4 * sh / N := by
      rw [norm_mul]
      have η0 : 0 ≤ η := mul_nonneg Cη0 (add_nonneg β0.le sh0.le)
      refine (mul_le_mul R1b invD (norm_nonneg _) (add_nonneg (div_nonneg (mul_nonneg (by norm_num) η0) NR.le)
        (div_nonneg (by linarith) (sq_nonneg _)))).trans ?_
      have e : (3 * η / N + 2 * CD * S4 / (N : ℝ) ^ 2) * 3 = 9 * η / N + 6 * CD * S4 * (1 / N) / N := by
        field_simp; ring
      rw [e]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left invsh (by linarith)) NR.le)
    have eabs : |sr - (1 - a / N)| = ‖(sr : ℂ) - ((1 - a / N : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [eabs, esr, eS]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4).trans ?_)
    have e : E1 * sh / N + (M2 * β / N + M3 * sh / N) + M4 * β / N + (9 * η / N + 6 * CD * S4 * sh / N) =
        (E1 * sh + M2 * β + M3 * sh + M4 * β + 9 * η + 6 * CD * S4 * sh) / N := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ NR.le
    have ex : Cf * (β + sh) = E1 * sh + M2 * β + M3 * sh + M4 * β + 9 * η + 6 * CD * S4 * sh +
        (E1 * β + M2 * sh + M3 * β + M4 * sh + 6 * (CD * S4) * β + (β + sh)) := by rw [hCf, hη]; ring
    rw [ex]
    refine le_add_of_nonneg_right ?_
    have := mul_nonneg E10 β0.le
    have := mul_nonneg M20 sh0.le
    have := mul_nonneg M30 β0.le
    have := mul_nonneg M40 sh0.le
    have := mul_nonneg CDS β0.le
    have := β0.le
    have := sh0.le
    linarith
  -- conclusion
  have sm : Cf * (β + sh) ≤ 2 * τ := by
    rw [mul_add]; linarith
  have sm1 : Cf * (β + sh) ≤ 1 := sm.trans (by linarith [min_le_right (ε / 4) (1 / 2)])
  have sm2 : Cf * (β + sh) ≤ ε / 2 := sm.trans (by linarith [min_le_left (ε / 4) (1 / 2)])
  set u := sr - 1 with hu
  have ua : |u + a / N| ≤ Cf * (β + sh) / N := by
    have e : u + a / N = sr - (1 - a / N) := by rw [hu]; ring
    rw [e]; exact main
  have ub : |u| ≤ (amax + 1) / N := by
    have e : u = (u + a / N) + -(a / N) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (div_nonneg a0 NR.le), add_comm amax, add_div]
    exact add_le_add (ua.trans (div_le_div_of_nonneg_right sm1 NR.le)) (div_le_div_of_nonneg_right aa NR.le)
  have uh : |u| ≤ 1 / 2 := ub.trans e7
  have sr0 : 0 < sr := by
    have := (abs_le.1 uh).1
    rw [hu] at this
    linarith
  have nP : (numPM G : ℝ) = pref * Real.exp hr * sr := by
    rw [hsr, mul_div_cancel₀ _ (mul_pos pref0 (Real.exp_pos _)).ne']
  have nP0 : (0 : ℝ) < numPM G := by rw [nP]; exact mul_pos (mul_pos pref0 (Real.exp_pos _)) sr0
  refine ⟨by exact_mod_cast nP0, ?_⟩
  have et : pmTerm n g G = pref * Real.exp (hr - a / N) := by
    unfold pmTerm
    rw [hpref, hhr, ha]
    simp only [← hN, ← hq]
    congr 2
    field_simp
  have el : Real.log (numPM G) - Real.log (pmTerm n g G) = (Real.log (1 + u) - u) + (u + a / N) := by
    rw [et, nP, Real.log_mul (mul_pos pref0 (Real.exp_pos _)).ne' sr0.ne',
      Real.log_mul pref0.ne' (Real.exp_pos _).ne', Real.log_mul pref0.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, show 1 + u = sr by rw [hu]; ring]
    ring
  rw [el]
  refine (abs_add_le _ _).trans ?_
  have l1 := log_one_add_le uh
  have l2 : 2 * u ^ 2 ≤ (ε / 2) / N := by
    have h1 := pow_le_pow_left₀ (abs_nonneg u) ub 2
    rw [sq_abs] at h1
    refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_
    have e : 2 * ((amax + 1) / (N : ℝ)) ^ 2 = 2 * (amax + 1) ^ 2 / N / N := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right e6 NR.le
  have l3 : Cf * (β + sh) / N ≤ (ε / 2) / N := div_le_div_of_nonneg_right sm2 NR.le
  refine (add_le_add (l1.trans l2) (ua.trans l3)).trans_eq ?_
  ring

/-- **The theorem of the article.** -/
theorem mainStatement : DenseHost.MainStatement := mainStatement_of_partII partII

end

end DenseHost.Templates
