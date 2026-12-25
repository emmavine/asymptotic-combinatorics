module

public import BoundedDegree.Local.Zones.Limit
public import BoundedDegree.Local.Polymers.Theorem

@[expose] public section

/-!
# The integrand away from the two zones is exponentially small (Proposition XVII.5 of the article)
-/

namespace BoundedDegree.Local.Zones

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local BoundedDegree.Local.Polymers
  Filter
open scoped Real Classical Topology

noncomputable section

variable {N : ℕ}

/-- `χ(z) = ξ(z) + ξ(-z) + 2√a`. -/
def chi (j a : ℕ) (φ : ℝ) : ℂ := xi (a / j) j (circ φ) + xi (a / j) j (-circ φ) + 2 * (√a : ℝ)

def zs (j a : ℕ) (s φ : ℝ) : ℂ := Xi j a φ - s * chi j a φ

abbrev dn (j a : ℕ) (φ : ℝ) : ℂ := dens (a / j) j a φ

/-- The integrand, with a bounded factor `g` at the site `w`. -/
def Ib (G : SimpleGraph (Fin N)) (j a : ℕ) (x s : ℝ) (w : Fin N) (g : ℝ → ℂ) (φ : Fin N → ℝ) : ℂ :=
  (∏ v, dn j a (φ v)) * cexp (x * (∑ v, zs j a s (φ v)) - (∑ v, zs j a s (φ v)) ^ 2 / (2 * N))
    * (∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => Xi j a (φ v)) e / j)) * g (φ w)

lemma chi_le {j a : ℕ} (ha : 1 ≤ a) (hj : 4 * a ≤ j) (φ : ℝ) : ‖chi j a φ‖ ≤ 24 * a ^ 2 / j := by
  have h1 := xi_close ha hj (norm_circ φ)
  have h2 := xi_close ha hj (z := -circ φ) (by rw [norm_neg, norm_circ])
  have e : chi j a φ = (xi (a / j) j (circ φ) - (√a : ℝ) * (circ φ - 1))
      + (xi (a / j) j (-circ φ) - (√a : ℝ) * (-circ φ - 1)) := by unfold chi; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

lemma continuous_chi {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) : Continuous (chi j a) := by
  have c2 : Continuous fun φ => xi (a / j) j (-circ φ) := by
    have : ∀ φ, -circ φ = circ (φ + π) := fun φ => by
      unfold circ
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    simp only [this]
    exact (continuous_xi hp2).comp (continuous_id.add continuous_const)
  unfold chi
  exact ((continuous_xi hp2).add c2).add continuous_const

lemma continuous_zs {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) (s : ℝ) : Continuous (zs j a s) :=
  (continuous_xi hp2).sub (continuous_const.mul (continuous_chi hp2))

/-- The Gaussian integral with a small exponent. -/
lemma int_exp_small {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ} (ε0 : 0 ≤ ε) (ε4 : ε ≤ 1 / 4) :
    Integrable (fun y : V × Fin 2 → ℝ => Real.exp (ε * ∑ u, (y (u, 0) ^ 2 + y (u, 1) ^ 2)))
        (Measure.pi fun _ => γ) ∧
      ∫ y : V × Fin 2 → ℝ, Real.exp (ε * ∑ u, (y (u, 0) ^ 2 + y (u, 1) ^ 2)) ∂(Measure.pi fun _ => γ)
        ≤ Real.exp (8 * ε * Fintype.card V) := by
  have one : Integrable (fun y => Real.exp (ε * y ^ 2)) γ ∧ ∫ y, Real.exp (ε * y ^ 2) ∂γ ≤ Real.exp (4 * ε) := by
    refine ⟨(int_exp_sq ε4).1, ?_⟩
    obtain ⟨i4, b4⟩ := int_exp_sq (c := 1 / 4) le_rfl
    have pt : ∀ y : ℝ, Real.exp (ε * y ^ 2) ≤ (1 - 4 * ε) + 4 * ε * Real.exp (1 / 4 * y ^ 2) := by
      intro y
      have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (1 / 4 * y ^ 2))
        (show 0 ≤ 1 - 4 * ε by linarith) (show 0 ≤ 4 * ε by linarith) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; ring
    refine (integral_mono (g := fun y => (1 - 4 * ε) + 4 * ε * Real.exp (1 / 4 * y ^ 2)) (int_exp_sq ε4).1
      ((integrable_const _).add (i4.const_mul _)) pt).trans ?_
    rw [integral_add (integrable_const _) (i4.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left b4 (show 0 ≤ 4 * ε by linarith)
    have := Real.add_one_le_exp (4 * ε)
    linarith
  have e : ∀ y : V × Fin 2 → ℝ, Real.exp (ε * ∑ u, (y (u, 0) ^ 2 + y (u, 1) ^ 2))
      = ∏ p : V × Fin 2, Real.exp (ε * y p ^ 2) := by
    intro y
    rw [← Real.exp_sum, Fintype.sum_prod_type, mul_sum]
    congr 1
    exact sum_congr rfl fun u _ => by rw [Fin.sum_univ_two]; ring
  simp only [e]
  refine ⟨Integrable.fintype_prod (μ := fun _ => γ) (f := fun _ y => Real.exp (ε * y ^ 2)) fun _ => one.1, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun (_ : V × Fin 2) y => Real.exp (ε * y ^ 2)) (μ := fun _ => γ),
    prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) one.2 _).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast; ring

/-- The typical site. -/
lemma site_le {j a : ℕ} {x s κ E P R0' R1 t1 : ℝ} (z : ℝ → ℂ) (X : ℝ → ℂ) (ch : ℝ → ℂ) (d : ℝ → ℂ)
    (w : ℂ) (cX : Continuous X) (cz : Continuous z) (cd : Continuous d)
    (hz : ∀ φ, z φ = X φ - s * ch φ) (hX : ∀ φ, ‖X φ‖ ≤ R0') (hz1 : ∀ φ, ‖z φ‖ ≤ R1)
    (hd : ∀ φ, ‖d φ‖ ≤ P / (2 * π)) (hch : ∀ φ, ‖(x:ℂ) * s * ch φ‖ ≤ t1) (t10 : 0 ≤ t1) (t11 : t1 ≤ 1)
    (hE : Real.exp (|x| * R0') ≤ E) (κ0 : 0 ≤ κ) (κ6 : κ ≤ 1 / 6)
    (hmain : Real.exp (-(x ^ 2 / 2)) * ‖∫ φ, d φ * cexp (x * X φ) ∂arc‖ ≤ 1 - 3 * κ)
    (small : 2 * t1 * P * E ≤ κ) (P0 : 0 ≤ P) :
    Real.exp (-(x ^ 2 / 2)) * ‖∫ φ, d φ * cexp (x * z φ + z φ * w) ∂arc‖
      ≤ (1 - 2 * κ) * Real.exp ((5 * P * E + 1) * R1 * ‖w‖) := by
  have E0 : 0 ≤ E := (Real.exp_pos _).le.trans hE
  have R10 : 0 ≤ R1 := (norm_nonneg _).trans (hz1 0)
  set t2 := R1 * ‖w‖ with ht2
  have t20 : 0 ≤ t2 := mul_nonneg R10 (norm_nonneg _)
  have m : arc.real Set.univ = 2 * π := by
    unfold arc
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
    ring
  have i1 : Integrable (fun φ => d φ * cexp (x * z φ + z φ * w)) arc := by
    unfold arc
    exact (cd.mul (Complex.continuous_exp.comp ((continuous_const.mul cz).add
      (cz.mul continuous_const)))).integrableOn_Ioc
  have i2 : Integrable (fun φ => d φ * cexp (x * X φ)) arc := by
    unfold arc
    exact (cd.mul (Complex.continuous_exp.comp (continuous_const.mul cX))).integrableOn_Ioc
  have diff : ‖(∫ φ, d φ * cexp (x * z φ + z φ * w) ∂arc) - ∫ φ, d φ * cexp (x * X φ) ∂arc‖
      ≤ P * E * (2 * t1 + 3 * (t2 * Real.exp t2)) := by
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_of_norm_le_const (C := P / (2 * π) * (E * (2 * t1 + 3 * (t2 * Real.exp t2))))
      (Eventually.of_forall fun φ => ?_)).trans (le_of_eq ?_)
    swap
    · have := Real.pi_ne_zero
      rw [m]; field_simp
    set h : ℂ := -((x:ℂ) * s * ch φ) + z φ * w with hh
    have e : d φ * cexp (x * z φ + z φ * w) - d φ * cexp (x * X φ)
        = d φ * (cexp (x * X φ) * (cexp h - 1)) := by
      have : (x:ℂ) * z φ + z φ * w = x * X φ + h := by rw [hh, hz φ]; ring
      rw [this, Complex.exp_add]; ring
    rw [e, norm_mul, norm_mul]
    have nh : ‖h‖ ≤ t1 + t2 := by
      refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact hch φ) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hz1 φ) (norm_nonneg _)
    have b1 : ‖cexp (x * X φ)‖ ≤ E := by
      refine (Complex.norm_exp_le_exp_norm _).trans (le_trans (Real.exp_le_exp.2 ?_) hE)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hX φ) (abs_nonneg _)
    have b2 : ‖cexp h - 1‖ ≤ 2 * t1 + 3 * (t2 * Real.exp t2) := by
      have h1 : ‖cexp h - 1‖ ≤ Real.exp ‖h‖ - 1 := by
        simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum h 1
      have h2 : Real.exp ‖h‖ ≤ Real.exp t1 * Real.exp t2 := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 nh
      have h3 : Real.exp t1 ≤ 1 + 2 * t1 := by
        have := Real.abs_exp_sub_one_le (x := t1) (by rwa [abs_of_nonneg t10])
        rw [abs_of_nonneg t10] at this
        linarith [le_abs_self (Real.exp t1 - 1)]
      have h4 : Real.exp t2 ≤ 1 + t2 * Real.exp t2 := by
        have h5 := Real.add_one_le_exp (-t2)
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos t2).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h6
        linarith
      have h7 := mul_le_mul h3 h4 (Real.exp_pos _).le (by linarith)
      have h8 : 0 ≤ t2 * Real.exp t2 := mul_nonneg t20 (Real.exp_pos _).le
      have h9 := mul_le_mul_of_nonneg_right t11 h8
      nlinarith
    exact mul_le_mul (hd φ) (mul_le_mul b1 b2 (norm_nonneg _) E0) (by positivity)
      (div_nonneg P0 (by positivity))
  set I1 := ∫ φ, d φ * cexp (x * z φ + z φ * w) ∂arc with hI1
  set I2 := ∫ φ, d φ * cexp (x * X φ) ∂arc with hI2
  have e1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  have h1 : ‖I1‖ ≤ ‖I2‖ + P * E * (2 * t1 + 3 * (t2 * Real.exp t2)) := by
    have := norm_sub_norm_le I1 I2
    linarith
  have D0 : 0 ≤ P * E * (2 * t1 + 3 * (t2 * Real.exp t2)) := by
    have : 0 ≤ t2 * Real.exp t2 := mul_nonneg t20 (Real.exp_pos _).le
    have := mul_nonneg P0 E0
    positivity
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(x ^ 2 / 2))).le
  have h3 := mul_le_mul_of_nonneg_right e1 D0
  have PE : 0 ≤ P * E := mul_nonneg P0 E0
  set u := t2 * Real.exp t2 with hu
  have u0 : 0 ≤ u := mul_nonneg t20 (Real.exp_pos _).le
  have h4 : Real.exp (-(x ^ 2 / 2)) * ‖I1‖ ≤ (1 - 2 * κ) * (1 + 5 * P * E * u) := by
    have h5 : 3 * (P * E * u) ≤ (1 - 2 * κ) * (5 * P * E * u) := by
      have := mul_le_mul_of_nonneg_right (show 3 / 5 ≤ 1 - 2 * κ by linarith)
        (show 0 ≤ 5 * P * E * u by positivity)
      linarith
    nlinarith
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have h6 : (5 * P * E + 1) * R1 * ‖w‖ = t2 + 5 * P * E * t2 := by rw [ht2]; ring
  rw [h6, Real.exp_add]
  have h7 := Real.add_one_le_exp (5 * P * E * t2)
  have h8 := mul_le_mul_of_nonneg_left h7 (Real.exp_pos t2).le
  have h9 : 1 ≤ Real.exp t2 := Real.one_le_exp t20
  have e2 : 5 * P * E * u = Real.exp t2 * (5 * P * E * t2) := by rw [hu]; ring
  nlinarith

/-- `1 + γ_e = (1 + ξξ/j) e^{-ζζ/j}`. -/
def gam (G : SimpleGraph (Fin N)) (j a : ℕ) (s : ℝ) (e : Sym2 (Fin N)) (φ : Fin N → ℝ) : ℂ :=
  if e ∈ G.edgeFinset then
    (1 + edgeW (fun v => Xi j a (φ v)) e / j) * cexp (-(edgeW (fun v => zs j a s (φ v)) e / j)) - 1
  else 0

lemma gam_dep (G : SimpleGraph (Fin N)) (j a : ℕ) (s : ℝ) (e : Sym2 (Fin N)) (φ φ' : Fin N → ℝ)
    (h : ∀ v ∈ e, φ v = φ' v) : gam G j a s e φ = gam G j a s e φ' := by
  have c : ∀ f : ℝ → ℂ, edgeW (fun v => f (φ v)) e = edgeW (fun v => f (φ' v)) e := by
    intro f
    refine prod_congr rfl fun v _ => ?_
    by_cases m : v ∈ e
    · simp only [if_pos m, h v m]
    · simp only [if_neg m]
  unfold gam
  rw [c (Xi j a), c (zs j a s)]

lemma continuous_gam (G : SimpleGraph (Fin N)) {j a : ℕ} (hp2 : (a : ℝ) / j < 1 / 2) (s : ℝ)
    (e : Sym2 (Fin N)) : Continuous (gam G j a s e) := by
  have c : ∀ f : ℝ → ℂ, Continuous f → Continuous fun φ : Fin N → ℝ => edgeW (fun v => f (φ v)) e := by
    intro f hf
    unfold edgeW
    refine continuous_finsetProd _ fun v _ => ?_
    split_ifs
    · exact hf.comp (continuous_apply v)
    · exact continuous_const
  unfold gam
  split_ifs
  · exact ((continuous_const.add ((c (Xi j a) (continuous_xi hp2)).div_const _)).mul
      (Complex.continuous_exp.comp ((c _ (continuous_zs hp2 s)).div_const _).neg)).sub continuous_const
  · exact continuous_const

lemma gam_le (G : SimpleGraph (Fin N)) {j a : ℕ} {s R0' R1 Cc : ℝ} (j0 : 0 < j)
    (hX : ∀ φ, ‖Xi j a φ‖ ≤ R0') (hz : ∀ φ, ‖zs j a s φ‖ ≤ R1) (hR : R0' ≤ R1) (hR0 : R0' ^ 2 ≤ j)
    (hXz : ∀ φ, ‖Xi j a φ - zs j a s φ‖ ≤ Cc / j) (small : 2 * R1 * Cc ≤ (j:ℝ) ^ 2)
    (e : Sym2 (Fin N)) (φ : Fin N → ℝ) :
    ‖gam G j a s e φ‖ ≤ (3 * R0' ^ 4 + 16 * R1 * Cc) / (j:ℝ) ^ 2 := by
  have j0' : (0:ℝ) < j := by exact_mod_cast j0
  have R00 : 0 ≤ R0' := (norm_nonneg _).trans (hX 0)
  have R10 : 0 ≤ R1 := R00.trans hR
  have Cc0 : 0 ≤ Cc := by
    have h := (norm_nonneg _).trans (hXz 0)
    have := mul_nonneg h j0'.le
    rwa [div_mul_cancel₀ _ j0'.ne'] at this
  unfold gam
  split_ifs with he
  swap
  · rw [norm_zero]; positivity
  induction e using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [Polymers.edgeW_mk _ he.ne, Polymers.edgeW_mk _ he.ne]
    set y : ℂ := Xi j a (φ p) * Xi j a (φ q) / j with hy
    set y' : ℂ := zs j a s (φ p) * zs j a s (φ q) / j with hy'
    have ny : ‖y‖ ≤ R0' ^ 2 / j := by
      rw [hy, norm_div, Complex.norm_natCast, norm_mul, sq]
      exact div_le_div_of_nonneg_right (mul_le_mul (hX _) (hX _) (norm_nonneg _) R00) j0'.le
    have y1 : ‖y‖ ≤ 1 := ny.trans (by rw [div_le_one j0']; exact hR0)
    have nd : ‖y - y'‖ ≤ 2 * R1 * Cc / (j:ℝ) ^ 2 := by
      have id : y - y' = (Xi j a (φ p) * (Xi j a (φ q) - zs j a s (φ q))
          + (Xi j a (φ p) - zs j a s (φ p)) * zs j a s (φ q)) / j := by rw [hy, hy']; ring
      rw [id, norm_div, Complex.norm_natCast, div_le_iff₀ j0']
      have e2 : 2 * R1 * Cc / (j:ℝ) ^ 2 * j = R1 * (Cc / j) + Cc / j * R1 := by
        field_simp; ring
      rw [e2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul ((hX _).trans hR) (hXz _) (norm_nonneg _) R10
      · rw [norm_mul]
        exact mul_le_mul (hXz _) (hz _) (norm_nonneg _) (div_nonneg Cc0 j0'.le)
    have d1 : ‖y - y'‖ ≤ 1 := nd.trans (by rw [div_le_one (by positivity)]; exact small)
    clear_value y y'
    clear hy hy'
    have f1 : ‖(1 + y) * cexp (-y) - 1‖ ≤ 3 * (R0' ^ 2 / j) ^ 2 := by
      have e1 : (1 + y) * cexp (-y) - 1 = (1 + y) * (cexp (-y) - 1 - (-y)) - y ^ 2 := by ring
      have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -y) (by rwa [norm_neg])
      rw [norm_neg] at h1
      have h2 : ‖1 + y‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow]
      have h3 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_two
      have h4 := pow_le_pow_left₀ (norm_nonneg y) ny 2
      nlinarith
    have f2 : ‖(1 + y) * cexp (-y)‖ ≤ 4 := by
      have h1 : ‖(1 + y) * cexp (-y) - 1‖ ≤ 3 := by
        refine f1.trans ?_
        have : R0' ^ 2 / j ≤ 1 := by rw [div_le_one j0']; exact hR0
        have := pow_le_pow_left₀ (by positivity) this 2
        linarith
      have := norm_sub_norm_le ((1 + y) * cexp (-y)) 1
      rw [norm_one] at this
      linarith
    have f3 : ‖cexp (y - y') - 1‖ ≤ 2 * (2 * R1 * Cc / (j:ℝ) ^ 2) :=
      (Complex.norm_exp_sub_one_le d1).trans (mul_le_mul_of_nonneg_left nd zero_le_two)
    have id : (1 + y) * cexp (-y') - 1
        = ((1 + y) * cexp (-y) - 1) + (1 + y) * cexp (-y) * (cexp (y - y') - 1) := by
      have : cexp (-y') = cexp (-y) * cexp (y - y') := by rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    rw [id]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add f1 (mul_le_mul f2 f3 (norm_nonneg _) (by norm_num))).trans (le_of_eq ?_)
    field_simp
    ring

/-- The Gaussian identity for the integrand. -/
lemma Ib_eq (G : SimpleGraph (Fin N)) (j a : ℕ) (x s : ℝ) (w : Fin N) (g : ℝ → ℂ) {δ : ℝ} (δ0 : 0 < δ)
    (φ : Fin N → ℝ) :
    Ib G j a x s w g φ = ∑ E' ∈ G.edgeFinset.powerset, ∫ y,
      (∏ v, dn j a (φ v) * cexp (x * zs j a s (φ v) + zs j a s (φ v)
          * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) * (if v = w then g (φ v) else 1))
        * ∏ e ∈ E', gam G j a s e φ ∂(πy N) := by
  set z : Fin N → ℂ := fun v => zs j a s (φ v) with hz
  have sym : ∀ u v, (Bm G j u v : ℂ) = (Bm G j v u : ℂ) := fun u v => by
    have := (Bm_herm G j).apply u v
    rw [star_trivial] at this
    rw [this]
  set c : ℂ := (∏ v, dn j a (φ v)) * cexp (x * ∑ v, z v) * g (φ w) with hc
  have e1 : ∀ E' y, (∏ v, dn j a (φ v) * cexp (x * z v + z v
        * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) * (if v = w then g (φ v) else 1))
        * (∏ e ∈ E', gam G j a s e φ)
      = c * (∏ e ∈ E', gam G j a s e φ)
        * cexp (∑ v, z v * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) := by
    intro E' y
    have p1 : ∏ v, (if v = w then g (φ v) else 1) = g (φ w) := by
      rw [prod_ite_eq' univ w (fun v => g (φ v)), if_pos (mem_univ _)]
    rw [prod_mul_distrib, prod_mul_distrib, p1]
    have p2 : ∏ v, cexp (x * z v + z v * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v)
        = cexp (x * ∑ v, z v) * cexp (∑ v, z v * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) := by
      rw [← Complex.exp_sum, sum_add_distrib, ← mul_sum, Complex.exp_add]
    rw [p2, hc]
    ring
  have e2 : ∀ E' : Finset (Sym2 (Fin N)), (fun y => (∏ v, dn j a (φ v) * cexp (x * z v + z v
        * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) * (if v = w then g (φ v) else 1))
        * (∏ e ∈ E', gam G j a s e φ))
      = fun y => c * (∏ e ∈ E', gam G j a s e φ)
        * cexp (∑ v, z v * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) := fun E' => funext (e1 E')
  change _ = ∑ E' ∈ G.edgeFinset.powerset, ∫ y, (∏ v, dn j a (φ v) * cexp (x * z v + z v
        * wr univ δ (fun u v => (Bm G j u v : ℂ)) y v) * (if v = w then g (φ v) else 1))
        * (∏ e ∈ E', gam G j a s e φ) ∂(πy N)
  simp only [e2, integral_const_mul, realise univ δ0 sym z]
  rw [← sum_mul, ← mul_sum, ← prod_one_add, quad_Bm]
  have p3 : ∏ e ∈ G.edgeFinset, (1 + gam G j a s e φ)
      = (∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => Xi j a (φ v)) e / j))
        * cexp (-((∑ e ∈ G.edgeFinset, edgeW z e) / j)) := by
    have : ∀ e ∈ G.edgeFinset, 1 + gam G j a s e φ
        = (1 + edgeW (fun v => Xi j a (φ v)) e / j) * cexp (-(edgeW z e / j)) := by
      intro e he
      unfold gam
      rw [if_pos he, add_sub_cancel]
    rw [prod_congr rfl this, prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib, ← sum_div]
  have p4 : cexp (x * (∑ v, z v) - (∑ v, z v) ^ 2 / (2 * N))
      = cexp (x * ∑ v, z v) * cexp (-((∑ e ∈ G.edgeFinset, edgeW z e) / j))
        * cexp ((1 / 2) * (2 * (∑ e ∈ G.edgeFinset, edgeW z e) / j - (∑ v, z v) ^ 2 / N)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  unfold Ib
  change (∏ v, dn j a (φ v)) * cexp (x * (∑ v, z v) - (∑ v, z v) ^ 2 / (2 * N))
    * (∏ e ∈ G.edgeFinset, (1 + edgeW (fun v => Xi j a (φ v)) e / j)) * g (φ w) = _
  rw [p3, p4, hc]
  ring

set_option maxHeartbeats 1000000 in
/-- **Proposition XVII.5.** -/
lemma bulk (Δ : ℕ) {c B : ℝ} (c0 : 0 < c) (B0 : 0 ≤ B) :
    ∃ κ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j a, Range Δ N j a → ∀ G ∈ regs N j, SmallNorm j rho0 G univ →
      ∀ x : ℝ, c ≤ |x| → c ≤ |x + 2 * √a| → |x| ≤ B → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∀ (w : Fin N) (g : ℝ → ℂ), Continuous g → (∀ φ, ‖g φ‖ ≤ 1) →
      Real.exp (-(N * x ^ 2 / 2)) * ‖∫ φ, Ib G j a x s w g φ ∂(Measure.pi fun _ => arc)‖
        ≤ Real.exp (-(κ * N)) := by
  obtain ⟨κ0', κ0p, J1, hfar⟩ := far_bound Δ c0 B0
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min κ0' (1 / 6) := ⟨_, rfl⟩
  have κp : 0 < κ := by rw [hκ]; exact lt_min κ0p (by norm_num)
  have κ6 : κ ≤ 1 / 6 := by rw [hκ]; exact min_le_right _ _
  have κle : κ ≤ κ0' := by rw [hκ]; exact min_le_left _ _
  obtain ⟨R0', hR0'⟩ : ∃ R : ℝ, R = Polymers.R0 Δ := ⟨_, rfl⟩
  have R00 : 0 ≤ R0' := by rw [hR0']; exact R0_nonneg Δ
  obtain ⟨R1, hR1⟩ : ∃ R : ℝ, R = R0' + 1 := ⟨_, rfl⟩
  have R10 : 0 ≤ R1 := by linarith
  obtain ⟨Cc, hCc⟩ : ∃ C : ℝ, C = 24 * (Δ:ℝ) ^ 2 := ⟨_, rfl⟩
  have Cc0 : 0 ≤ Cc := by rw [hCc]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = P1 Δ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact (P1_pos Δ).le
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
  have ev : ∀ᶠ j : ℕ in atTop, J1 ≤ j ∧ 4 * Δ + 1 ≤ j ∧ Cc ≤ (j:ℝ) ∧ B * Cc ≤ (j:ℝ)
      ∧ R0' ^ 2 ≤ (j:ℝ) ∧ 2 * R1 * Cc ≤ (j:ℝ) ∧ 2 * (B * Cc) * P * E / κ ≤ (j:ℝ)
      ∧ A ^ 2 * Cg * 4 / κ ≤ (j:ℝ) ∧ (9 * C ^ 2 / 4 + 2) * (j:ℝ) ^ (-(rho0 / 2)) ≤ κ / 4 := by
    have t : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop J1, eventually_ge_atTop (4 * Δ + 1), t.eventually_ge_atTop Cc,
      t.eventually_ge_atTop (B * Cc), t.eventually_ge_atTop (R0' ^ 2), t.eventually_ge_atTop (2 * R1 * Cc),
      t.eventually_ge_atTop (2 * (B * Cc) * P * E / κ), t.eventually_ge_atTop (A ^ 2 * Cg * 4 / κ),
      ev_le (9 * C ^ 2 / 4 + 2) (c := rho0 / 2) (ε := κ / 4) r0 (by positivity)]
      with j h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 ev
  obtain ⟨N1, hN1⟩ := bN_large J0
  refine ⟨κ, κp, max N1 ⌈2 * A / κ⌉₊, fun N hN j a hR G hG hnorm x x1 x2 x3 s s0 s1 w g cg g1 => ?_⟩
  obtain ⟨hbj, hjN, ha1, haΔ, -, -⟩ := hR
  have hj := hJ0 j (by exact_mod_cast hN1 N (le_trans (le_max_left _ _) hN) j hbj)
  obtain ⟨hJ1, h4Δ, hjCc, hjBCc, hjR, hjRC, hjsmall, hjg, hjrho⟩ := hj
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
  have dle : ∀ φ, ‖dn j a φ‖ ≤ P / (2 * π) := by
    intro φ
    have e : rho j a 0 φ = dn j a φ := by
      have : psi j a ((0:ℝ):ℂ) = 1 := by
        have := mom_zero (j := j) (a := a) ha1 (by omega)
        unfold psi
        simpa [mom] using this
      unfold rho
      rw [this]
      simp
    rw [← e, hP]
    exact rho_le h0 φ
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
  have cd : Continuous (dn j a) := continuous_dens p2
  have cch : Continuous (chi j a) := continuous_chi p2
  -- the Gaussian representation
  set δ : ℝ := (j:ℝ) ^ (-rho0) with hδ
  have δ0 : 0 < δ := Real.rpow_pos_of_pos j0' _
  set sq : ℝ := (j:ℝ) ^ (-(rho0 / 2)) with hsq
  have sq0 : 0 < sq := Real.rpow_pos_of_pos j0' _
  have sq2 : sq ^ 2 = δ := by
    rw [hsq, hδ, ← Real.rpow_natCast, ← Real.rpow_mul j0'.le]; congr 1; push_cast; ring
  have sq1 : sq ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos j1 (by norm_num [rho0])
  set Q : Fin N → Fin N → ℂ := fun u v => (Bm G j u v : ℂ) with hQd
  have hQ : ∀ y : Fin N → ℂ, ∑ u, ‖∑ v, Q u v * y v‖ ^ 2 ≤ δ ^ 2 * ∑ v, ‖y v‖ ^ 2 := by
    have e : Q = specMat (bb G j) (fun k => (muu G j k : ℂ)) := by
      funext u v
      rw [hQd]
      simp only
      rw [Bm_spec]
      unfold specMat
      push_cast; rfl
    rw [e]
    exact op_spec _ _ fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact muu_le hnorm k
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
  set h : (Fin N × Fin 2 → ℝ) → Fin N → ℝ → ℂ := fun y v φ =>
    dn j a φ * cexp (x * zs j a s φ + zs j a s φ * wr univ δ Q y v) * (if v = w then g φ else 1) with hh
  have g1' : ∀ v φ, ‖(if v = w then g φ else 1 : ℂ)‖ ≤ 1 := by
    intro v φ
    split_ifs
    · exact g1 φ
    · rw [norm_one]
  have nh : ∀ y v φ, ‖h y v φ‖ ≤ P / (2 * π) * E * Real.exp (R1 * ‖wr univ δ Q y v‖) := by
    intro y v φ
    have ex : ‖cexp (x * zs j a s φ + zs j a s φ * wr univ δ Q y v)‖
        ≤ E * Real.exp (R1 * ‖wr univ δ Q y v‖) := by
      rw [hE, ← Real.exp_add]
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_add_le _ _).trans ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul x3 (hz φ) (norm_nonneg _) B0)
        (mul_le_mul_of_nonneg_right (hz φ) (norm_nonneg _))
    simp only [hh]
    rw [norm_mul, norm_mul, mul_assoc (P / (2 * π))]
    exact (mul_le_of_le_one_right (by positivity) (g1' v φ)).trans
      (mul_le_mul (dle φ) ex (norm_nonneg _) (div_nonneg P0 (by positivity)))
  have ch : ∀ y v, Continuous (h y v) := by
    intro y v
    simp only [hh]
    refine (cd.mul (Complex.continuous_exp.comp ((continuous_const.mul cz).add
      (cz.mul continuous_const)))).mul ?_
    split_ifs
    · exact cg
    · exact continuous_const
  have ih : ∀ y v, Integrable (h y v) arc := fun y v => by
    unfold arc; exact (ch y v).integrableOn_Ioc
  set γm : ℝ := Cg / (j:ℝ) ^ 2 with hγm
  have γ0 : 0 ≤ γm := by positivity
  have gl : ∀ e φ, ‖gam G j a s e φ‖ ≤ γm := by
    intro e φ
    have s2 : 2 * R1 * Cc ≤ (j:ℝ) ^ 2 := hjRC.trans (le_self_pow₀ j1 two_ne_zero)
    rw [hγm, hCg]
    exact gam_le G j0 hX hz (by linarith) hjR Xz s2 e φ
  have Ml : ∀ (E' : Finset (Sym2 (Fin N))) φ, ‖∏ e ∈ E', gam G j a s e φ‖ ≤ γm ^ E'.card := by
    intro E' φ
    rw [norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => gl e φ
  set F : Finset (Sym2 (Fin N)) → (Fin N → ℝ) → (Fin N × Fin 2 → ℝ) → ℂ := fun E' φ y =>
    (∏ v, h y v (φ v)) * ∏ e ∈ E', gam G j a s e φ with hF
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
        have m2 : Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => zs j a s (p.1 v) :=
          cz.measurable.comp mv
        have m3 : Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => dn j a (p.1 v) :=
          cd.measurable.comp mv
        simp only [hh]
        refine (m3.mul (((m2.const_mul (x:ℂ)).add (m2.mul mw)).cexp)).mul ?_
        split_ifs
        · exact cg.measurable.comp mv
        · exact measurable_const
      have m4 : ∀ e, Measurable fun p : (Fin N → ℝ) × (Fin N × Fin 2 → ℝ) => gam G j a s e p.1 := fun e =>
        (continuous_gam G p2 s e).measurable.comp measurable_fst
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
  have rep : ∫ φ, Ib G j a x s w g φ ∂(Measure.pi fun _ => arc)
      = ∑ E' ∈ G.edgeFinset.powerset, ∫ y, (∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)) ∂(πy N) := by
    have pt : ∀ φ, Ib G j a x s w g φ = ∑ E' ∈ G.edgeFinset.powerset, ∫ y, F E' φ y ∂(πy N) :=
      fun φ => Ib_eq G j a x s w g δ0 φ
    have iy : ∀ E', Integrable (fun φ => ∫ y, F E' φ y ∂(πy N)) (Measure.pi fun _ => arc) :=
      fun E' => (iF E').integral_prod_left
    rw [integral_congr_ae (Eventually.of_forall pt), integral_finsetSum _ fun E' _ => iy E']
    exact sum_congr rfl fun E' _ => integral_integral_swap (iF E')
  -- one term
  have term : ∀ E' ∈ G.edgeFinset.powerset, ∀ y,
      Real.exp (-(N * x ^ 2 / 2)) * ‖∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)‖
        ≤ A * (A ^ 2 * γm) ^ E'.card * (1 - 2 * κ) ^ N * ∏ v, Real.exp (C * ‖wr univ δ Q y v‖) := by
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
        ∏ e ∈ E', gam G j a s e φ = ∏ e ∈ E', gam G j a s e φ' := by
      intro φ φ' hφ
      refine prod_congr rfl fun e he => gam_dep G j a s e _ _ fun v m => hφ v ?_
      exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, e, he, m⟩)
    have sp := norm_split arc (0:ℝ) (h y) W (fun φ => ∏ e ∈ E', gam G j a s e φ) dep (Ml E') (ih y)
    set q : ℝ := 1 - 2 * κ with hq
    have q0 : 0 ≤ q := by rw [hq]; linarith
    have q23 : 2 / 3 ≤ q := by rw [hq]; linarith
    set ee : ℝ := Real.exp (-(x ^ 2 / 2)) with hee
    have ee0 : 0 ≤ ee := (Real.exp_pos _).le
    have ee1 : ee ≤ 1 := by
      rw [hee, Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    have inW : ∀ v, ee * ∫ φ, ‖h y v φ‖ ∂arc ≤ A * (q * Real.exp (C * ‖wr univ δ Q y v‖)) := by
      intro v
      have m : arc.real Set.univ = 2 * π := by
        unfold arc
        rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity)]
        ring
      have b : ∫ φ, ‖h y v φ‖ ∂arc ≤ P * E * Real.exp (R1 * ‖wr univ δ Q y v‖) := by
        refine (integral_mono (ih y v).norm (integrable_const _) (nh y v)).trans (le_of_eq ?_)
        rw [integral_const, m, smul_eq_mul]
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
    have out : ∀ v ∈ univ \ W, ee * ‖∫ φ, h y v φ ∂arc‖ ≤ q * Real.exp (C * ‖wr univ δ Q y v‖) := by
      intro v hv
      have vw : v ≠ w := fun c => (mem_sdiff.1 hv).2 (c ▸ mem_insert_self _ _)
      have e : (fun φ => h y v φ)
          = fun φ => dn j a φ * cexp (x * zs j a s φ + zs j a s φ * wr univ δ Q y v) := by
        funext φ
        simp only [hh, if_neg vw, mul_one]
      rw [e, hC, hee, hq]
      have t10 : 0 ≤ B * Cc / j := div_nonneg (mul_nonneg B0 Cc0) j0'.le
      refine site_le (j := j) (a := a) (zs j a s) (Xi j a) (chi j a) (dn j a) _ cX cz cd
        (s := s) (fun φ => rfl) hX hz dle (t1 := B * Cc / j) ?_ t10 ?_ ?_ κp.le κ6 ?_ ?_ P0
      · intro φ
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg s0, mul_div_assoc]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) s1).trans x3) (chl φ) (norm_nonneg _) B0
      · rw [div_le_one j0']; exact hjBCc
      · rw [hE]
        refine Real.exp_le_exp.2 (mul_le_mul x3 (by linarith) R00 B0)
      · refine (hfar j hJ1 a ha1 haΔ x x1 x2 x3).trans ?_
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
    have p1 : ∏ v ∈ W, (ee * ∫ φ, ‖h y v φ‖ ∂arc)
        ≤ A ^ W.card * ∏ v ∈ W, (q * Real.exp (C * ‖wr univ δ Q y v‖)) := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => mul_nonneg ee0 (integral_nonneg fun _ => norm_nonneg _))
        fun v _ => inW v
    have p2' : ∏ v ∈ univ \ W, (ee * ‖∫ φ, h y v φ ∂arc‖)
        ≤ ∏ v ∈ univ \ W, (q * Real.exp (C * ‖wr univ δ Q y v‖)) :=
      prod_le_prod₀ (fun _ _ => mul_nonneg ee0 (norm_nonneg _)) out
    have Aw : A ^ W.card * γm ^ E'.card ≤ A * (A ^ 2 * γm) ^ E'.card := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ A1 Wc) (pow_nonneg γ0 _)).trans (le_of_eq ?_)
      rw [pow_succ, pow_mul, mul_pow]; ring
    have all : ∏ v, (q * Real.exp (C * ‖wr univ δ Q y v‖))
        = q ^ N * ∏ v, Real.exp (C * ‖wr univ δ Q y v‖) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have q1 : ∀ T : Finset (Fin N), 0 ≤ ∏ v ∈ T, (q * Real.exp (C * ‖wr univ δ Q y v‖)) :=
      fun T => prod_nonneg fun _ _ => mul_nonneg q0 (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left sp (Real.exp_pos _).le).trans ?_
    have e : Real.exp (-(N * x ^ 2 / 2)) * (γm ^ E'.card * (∏ v ∈ W, ∫ φ, ‖h y v φ‖ ∂arc)
          * ∏ v ∈ univ \ W, ‖∫ φ, h y v φ ∂arc‖)
        = γm ^ E'.card * ((∏ v ∈ W, (ee * ∫ φ, ‖h y v φ‖ ∂arc))
          * ∏ v ∈ univ \ W, (ee * ‖∫ φ, h y v φ ∂arc‖)) := by
      rw [split, prod_mul_distrib, prod_mul_distrib]; ring
    rw [e]
    have m := mul_le_mul p1 p2' (prod_nonneg fun _ _ => mul_nonneg ee0 (norm_nonneg _))
      (mul_nonneg (pow_nonneg (by linarith) _) (q1 W))
    refine (mul_le_mul_of_nonneg_left m (pow_nonneg γ0 _)).trans ?_
    have e2 : γm ^ E'.card * (A ^ W.card * (∏ v ∈ W, (q * Real.exp (C * ‖wr univ δ Q y v‖)))
          * ∏ v ∈ univ \ W, (q * Real.exp (C * ‖wr univ δ Q y v‖)))
        = (A ^ W.card * γm ^ E'.card) * ∏ v, (q * Real.exp (C * ‖wr univ δ Q y v‖)) := by
      rw [← prod_sdiff (subset_univ W) (f := fun v => q * Real.exp (C * ‖wr univ δ Q y v‖))]; ring
    rw [e2, all]
    refine (mul_le_mul_of_nonneg_right Aw (mul_nonneg (pow_nonneg q0 _)
      (prod_nonneg fun _ _ => (Real.exp_pos _).le))).trans (le_of_eq (by ring))
  -- the Gaussian average
  set Z : ℝ := Real.exp (N * (C ^ 2 / (4 * lam))) * Real.exp (8 * ε * N) with hZ
  have term2 : ∀ E' ∈ G.edgeFinset.powerset,
      Real.exp (-(N * x ^ 2 / 2)) * ‖∫ y, (∫ φ, F E' φ y ∂(Measure.pi fun _ => arc)) ∂(πy N)‖
        ≤ A * (A ^ 2 * γm) ^ E'.card * (1 - 2 * κ) ^ N * Z := by
    intro E' hE'
    set K1 : ℝ := A * (A ^ 2 * γm) ^ E'.card * (1 - 2 * κ) ^ N with hK1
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
  have su : ∑ E' ∈ G.edgeFinset.powerset, (A ^ 2 * γm) ^ E'.card
      = (1 + A ^ 2 * γm) ^ G.edgeFinset.card := by
    rw [add_comm, ← sum_pow_mul_eq_add_pow (A ^ 2 * γm) 1 G.edgeFinset]
    exact sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
  have e : ∑ E' ∈ G.edgeFinset.powerset, A * (A ^ 2 * γm) ^ E'.card * (1 - 2 * κ) ^ N * Z
      = A * (1 + A ^ 2 * γm) ^ G.edgeFinset.card * (1 - 2 * κ) ^ N * Z := by
    rw [← su, mul_sum, sum_mul, sum_mul]
  rw [e]
  have cardE : G.edgeFinset.card ≤ N * j := by
    have s := G.sum_degrees_eq_twice_card_edges
    have d : ∀ v, G.degree v = j := by
      intro v
      simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hreg v
    simp only [d, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s
    omega
  have Aγ : 0 ≤ A ^ 2 * γm := by positivity
  have f1 : (1 + A ^ 2 * γm) ^ G.edgeFinset.card ≤ Real.exp (N * (κ / 4)) := by
    have h1 : 1 + A ^ 2 * γm ≤ Real.exp (A ^ 2 * γm) := by rw [add_comm]; exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have c1 : (G.edgeFinset.card : ℝ) ≤ N * j := by exact_mod_cast cardE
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
  have f4 : A ≤ Real.exp (N * (κ / 2)) := by
    have h1 : 2 * A / κ ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
    rw [div_le_iff₀ κp] at h1
    have := Real.add_one_le_exp ((N:ℝ) * (κ / 2))
    linarith
  have q0 : (0:ℝ) ≤ 1 - 2 * κ := by linarith
  have Z0 : 0 ≤ Z := by positivity
  refine (mul_le_mul (mul_le_mul (mul_le_mul f4 f1 (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    f2 (pow_nonneg q0 _) (by positivity)) f3 Z0 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end

end BoundedDegree.Local.Zones
