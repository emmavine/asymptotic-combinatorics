module

public import DenseHost.Templates.PartIIGamma
public import DenseHost.Templates.Section13Main

@[expose] public section

/-!
# Part (ii): the number of perfect matchings of one host, up to `o(1/N)`
-/

namespace DenseHost.Templates

open Finset Filter Matrix Equiv OneFactorizations OneFactorizations.Common DenseHost.Blocks
open OneFactorizations.ClusterExpansion
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N g n : ℕ} {G : SimpleGraph (Fin N)} {c₀ β : ℝ}

/-- One point above each vertex: the matchings of the blow-up are those of the host. -/
lemma card_pms_one (G : SimpleGraph (Fin N)) : (pms (k := 1) G fun _ => ()).card = numPM G := by
  rw [numPM_eq]
  unfold OneFactorizations.Z
  refine card_equiv (permCongr (Equiv.prodUnique (Fin N) (Fin 1))) fun ω => ?_
  have ap : ∀ v, permCongr (Equiv.prodUnique (Fin N) (Fin 1)) ω v = (ω (v, 0)).1 := fun v => by
    simp [permCongr_apply, Equiv.prodUnique]
  have pr : ∀ a : Pl N 1, (a.1, (0 : Fin 1)) = a := fun a => Prod.ext rfl (Subsingleton.elim _ _)
  simp only [pms, matchings, mem_filter, mem_univ, true_and, LK, IsMatching, ap]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun v => (G.ne_of_adj (h2 (v, 0))).symm, fun v => ?_⟩, fun v => h2 (v, 0)⟩
    rw [pr, h1]
  · rintro ⟨⟨-, h1⟩, h2⟩
    refine ⟨fun a => ?_, fun a => by simpa [pr a] using h2 a.1⟩
    have h := h1 a.1
    rw [pr, pr] at h
    exact Prod.ext h (Subsingleton.elim _ _)

/-- `W = ∏_{i<j} (1 - a_i)⁻¹` is `1 + ∑ a_i` up to `(∑ a_i)² W`. -/
lemma prod_second (a W : ℕ → ℝ) (m : ℕ) (ha : ∀ i < m, 0 ≤ a i ∧ a i < 1) (W0 : W 0 = 1)
    (hW : ∀ i < m, W (i + 1) * (1 - a i) = W i) :
    ∀ j ≤ m, 1 ≤ W j ∧ W j - 1 ≤ (∑ i ∈ range j, a i) * W j ∧ 0 ≤ W j - 1 - ∑ i ∈ range j, a i ∧
      W j - 1 - ∑ i ∈ range j, a i ≤ (∑ i ∈ range j, a i) ^ 2 * W j := by
  intro j
  induction j with
  | zero => intro _; simp [W0]
  | succ j ih =>
    intro hj
    have hj' : j < m := by omega
    obtain ⟨i1, i2, i3, i4⟩ := ih hj'.le
    obtain ⟨a0, a1⟩ := ha j hj'
    have s0 : 0 ≤ ∑ i ∈ range j, a i := sum_nonneg fun i hi => (ha i (by rw [mem_range] at hi; omega)).1
    rw [sum_range_succ]
    set s := ∑ i ∈ range j, a i with hs
    set x := a j with hx
    set V := W (j + 1) with hV
    have e : V = W j + x * V := by linear_combination hW j hj'
    have V1 : 1 ≤ V := by
      by_contra hc
      have h1 : V * (1 - x) < 1 * 1 := by
        rcases le_or_gt V 0 with h | h
        · have : V * (1 - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
          linarith
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : 1 - x ≤ 1) h.le) (by linarith)
      rw [hW j hj'] at h1
      linarith
    have WV : W j ≤ V := by nlinarith
    have f1 : V - 1 ≤ (s + x) * V := by
      have : s * W j ≤ s * V := mul_le_mul_of_nonneg_left WV s0
      nlinarith
    refine ⟨V1, f1, ?_, ?_⟩
    · have : x * 1 ≤ x * V := mul_le_mul_of_nonneg_left V1 a0
      linarith
    · have h1 : s ^ 2 * W j ≤ s ^ 2 * V := mul_le_mul_of_nonneg_left WV (sq_nonneg _)
      have h2 : x * (V - 1) ≤ x * ((s + x) * V) := mul_le_mul_of_nonneg_left f1 a0
      have h3 : 0 ≤ x * s * V := mul_nonneg (mul_nonneg a0 s0) (by linarith)
      nlinarith

/-- `b_j = M^j (M-2j-1)!!/(M-1)!! = 1 + j²/M + O(j⁴ 6^j/M²)`. -/
lemma bj_second (m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) :
    |((2 * m : ℕ) : ℝ) ^ j * (2 * m - 2 * j - 1).doubleFactorial / (2 * m - 1).doubleFactorial - 1 -
      (j : ℝ) ^ 2 / (2 * m : ℕ)| ≤ (j : ℝ) ^ 4 * 6 ^ j / ((2 * m : ℕ) : ℝ) ^ 2 := by
  set M : ℝ := ((2 * m : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast (by omega : 0 < 2 * m)
  set P : ℕ → ℝ := fun i => ∏ l ∈ range i, ((2 * m - 2 * l - 1 : ℕ) : ℝ) with hP
  set W : ℕ → ℝ := fun i => M ^ i / P i with hW
  set a : ℕ → ℝ := fun i => (2 * i + 1) / M with ha
  have pos : ∀ l < m, (0 : ℝ) < ((2 * m - 2 * l - 1 : ℕ) : ℝ) := fun l hl => by
    exact_mod_cast (by omega : 0 < 2 * m - 2 * l - 1)
  have Ppos : ∀ i ≤ m, 0 < P i := fun i hi => prod_pos fun l hl => pos l (by rw [mem_range] at hl; omega)
  have cast : ∀ l < m, ((2 * m - 2 * l - 1 : ℕ) : ℝ) = M - (2 * l + 1) := fun l hl => by
    rw [show 2 * m - 2 * l - 1 = 2 * m - (2 * l + 1) by omega, Nat.cast_sub (by omega), hM]; push_cast; ring
  have h := prod_second a W m (fun i hi => ⟨by simp only [ha]; positivity, by
      simp only [ha]
      rw [div_lt_one M0, hM]; exact_mod_cast (by omega : 2 * i + 1 < 2 * m)⟩) (by simp [hW, hP]) (fun i hi => by
      have h1 : 1 - a i = ((2 * m - 2 * i - 1 : ℕ) : ℝ) / M := by
        rw [cast i hi, ha]; field_simp
      have p1 := (pos i hi).ne'
      have p2 := (Ppos i hi.le).ne'
      rw [h1]
      simp only [hW, hP, prod_range_succ, pow_succ] at p2 ⊢
      field_simp) j hj
  have sa : ∑ i ∈ range j, a i = (j : ℝ) ^ 2 / M := by
    have : ∀ j : ℕ, ∑ i ∈ range j, (2 * (i : ℝ) + 1) = (j : ℝ) ^ 2 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, ih]; push_cast; ring
    simp only [ha, ← sum_div, this]
  have eW : M ^ j * (2 * m - 2 * j - 1).doubleFactorial / (2 * m - 1).doubleFactorial = W j := by
    have df : ((2 * m - 1).doubleFactorial : ℝ) = (2 * m - 2 * j - 1).doubleFactorial * P j := by
      rw [df_split m j hj, hP]; push_cast; rfl
    have d0 : ((2 * m - 2 * j - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have p2 := (Ppos j hj).ne'
    rw [df, hW]
    field_simp
  have Wle : W j ≤ 6 ^ j := by
    have h1 := prod_ge m j hj
    have h2 : M ^ j ≤ (2 * Real.exp 1) ^ j * P j := by
      rw [hM, Nat.cast_mul, mul_pow, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hW]
    simp only
    rw [div_le_iff₀ (Ppos j hj)]
    refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (Ppos j hj).le)
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨-, -, h3, h4⟩ := h
  rw [sa] at h3 h4
  rw [eW, abs_of_nonneg h3]
  refine h4.trans ?_
  refine (mul_le_mul_of_nonneg_left Wle (sq_nonneg _)).trans_eq ?_
  field_simp

def S4 : ℝ := ∑' j : ℕ, (j : ℝ) ^ 4 * (3 / 4) ^ j

lemma S4_summable : Summable fun j : ℕ => (j : ℝ) ^ 4 * (3 / 4) ^ j :=
  summable_pow_mul_geometric_of_norm_lt_one 4 (by rw [Real.norm_of_nonneg] <;> norm_num)

lemma S4_nonneg : 0 ≤ S4 := tsum_nonneg fun _ => by positivity

/-! ## The function of the covariance parameter -/

def Dz (G : SimpleGraph (Fin N)) (g : ℕ) (z : ℂ) : ℂ := mom (fun a b => z * Rc G g a b) gs 0

def Xi (G : SimpleGraph (Fin N)) (g : ℕ) (z : ℂ) : ℂ := E (fun a b => Xm G g z a b) (fun _ => uk 1)

lemma uk_one : uk 1 = us := by
  funext m; simp [uk]

namespace Hyp

variable (H : Hyp G g c₀ β)
include H

lemma eβ (c : ℝ) (c0 : 0 ≤ c) (c16 : c ≤ 16) : Real.sqrt (Real.exp 1 * (c * β)) ≤ 7 * Real.sqrt β := by
  have hβ := H.β0
  have h7 : (7 : ℝ) * Real.sqrt β = Real.sqrt (49 * β) := by
    rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h7]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 1 * (c * β) ≤ 3 * (16 * β) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right c16 hβ.le) (mul_nonneg c0 hβ.le) (by norm_num)
  linarith

lemma sβ : Real.sqrt β ≤ 1 / 300 := by
  rw [Real.sqrt_le_left (by norm_num)]
  exact H.β1.trans (by norm_num)

lemma nRc8 (z : ℂ) (hz : ‖z‖ ≤ 8) : Bd (fun a b => z * Rc G g a b) (16 * β) := by
  have e : (fun a b => z * Rc G g a b) = fun a b => ((z • Rc G g : Matrix (Fin N) (Fin N) ℂ)) a b := rfl
  rw [e]
  refine bd_of_norm _ ?_
  rw [norm_smul]
  have := H.β0
  refine (mul_le_mul hz H.nRc (norm_nonneg _) (by norm_num)).trans (by linarith)

/-- The norm of the restrictions is positive. -/
lemma mpos (t : ℕ) (ht : 1 ≤ t) : 0 < min (16 * β) (136 * t / (c₀ * N)) := by
  have : (0 : ℝ) < t := by exact_mod_cast ht
  have := H.β0
  have := H.hc
  have := H.NR
  exact lt_min (by positivity) (by positivity)

lemma summ (z : ℂ) (hz : ‖z‖ ≤ 8) :
    Summable fun n : Fin N → ℕ => Fx (fun a b => Xm G g z a b) n := by
  have β0 := H.β0
  obtain ⟨-, -, nX, -, -⟩ := H.facts z hz
  have hbd : Bd (fun a b => Xm G g z a b) (16 * β) := bd_of_norm _ nX
  set r := 7 * Real.sqrt β with hrd
  have r0 : 0 ≤ r := by positivity
  have hadm : Adm r us := by
    have h2 : Adm2 r us := adm2_of_good (by norm_num : (0 : ℝ) ≤ 3) r0 (by
      rw [hrd]; linarith [H.sβ]) good_us
    exact Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (beta_nonneg r0 _))
      (fun j => le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (beta_nonneg r0 _))
        (one_le_pow₀ one_le_two)) h2
  exact E_summable (by positivity) hbd (H.eβ 16 (by norm_num) le_rfl) (fun _ => hadm)

/-- `F(z) = D(z) Ξ(z)`. -/
lemma series (hM : N = 2 * n) (z : ℂ) (hz : ‖z‖ ≤ 8) :
    ∑ j ∈ range (n + 1), cj (Rc G g) 1 j * z ^ j = Dz G g z * Xi G g z := by
  have β0 := H.β0
  obtain ⟨hXe, hXsym, -, -, nA2⟩ := H.facts z hz
  set A : Matrix (Fin N) (Fin N) ℂ := z • Rc G g with hA
  have hu : IsUnit (1 + A) := by
    have h1 : ‖-A‖ < 1 := by rw [norm_neg]; linarith
    have := isUnit_one_sub_of_norm_lt_one h1
    rwa [sub_neg_eq_add] at this
  set W : Fin N → Fin N → ℂ := fun a b => z * Rc G g a b with hW
  have eA : (fun a b => ((1 : ℕ) : ℂ) * W a b) = W := by funext a b; simp
  have Wsym : ∀ a b, W a b = W b a := fun a b => by simp only [hW, Hyp.Rcsym a b]
  have hrow : ∀ d, ∑ c, W c d = 0 := by
    intro d
    have h1 : ∑ c, Rc G g c d = 0 := by
      have : ∑ c, centred G g c d = 0 := by
        simp only [fun c => centred_symm (G := G) (g := g) c d]
        exact centred_row H.reg H.g1 d
      simp only [Rc, Matrix.map_apply]
      exact_mod_cast this
    simp only [hW, ← mul_sum, h1, mul_zero]
  have nW : Bd W (16 * β) := H.nRc8 z hz
  have hsolve : ∀ y v : Fin N → ℂ, (∀ c, y c = ∑ d, ((1 : ℕ) : ℂ) * W c d * (v d - y d)) →
      ∀ c, y c = ∑ d, ((1 : ℕ) : ℂ) * Xm G g z c d * v d := by
    intro y v hyv c
    simp only [Nat.cast_one, one_mul] at hyv ⊢
    have h4 : (1 + A) *ᵥ y = A *ᵥ v := by
      funext a
      rw [add_mulVec, one_mulVec, Pi.add_apply]
      have h5 : (A *ᵥ v) a - (A *ᵥ y) a = y a := by
        conv_rhs => rw [hyv a]
        simp only [mulVec, dotProduct, ← sum_sub_distrib]
        refine sum_congr rfl fun d _ => ?_
        rw [hW, hA, Matrix.smul_apply, smul_eq_mul]
        ring
      linear_combination -h5
    have h6 : y = Xm G g z *ᵥ v := by
      have h7 : (1 + A) *ᵥ y = (1 + A) *ᵥ (Xm G g z *ᵥ v) := by
        rw [h4, mulVec_mulVec, hXe]
      obtain ⟨u, hu'⟩ := hu
      have h8 := congrArg (fun t => (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) *ᵥ t) h7
      simp only [mulVec_mulVec, ← mul_assoc] at h8 ⊢
      rw [← hu'] at h8
      simpa only [Units.inv_mul, one_mul, one_mulVec] using h8
    exact congrFun h6 c
  have sβ0 : 0 < Real.sqrt β := Real.sqrt_pos.2 β0
  have hw := E_weight (N := N) (k := 1) (r := 7 * Real.sqrt β) (δ := 16 * β) (W := W) (Γ := fun a b => Xm G g z a b)
    le_rfl Wsym hXsym hrow (by positivity) nW (by rw [eA]; exact nW) (H.eβ 16 (by norm_num) le_rfl) (by positivity)
    (by push_cast; linarith [H.sβ]) hsolve
  rw [eA] at hw
  have h1 := E_ck_smul (k := 1) (Rc G g) z
  have e : N * 1 / 2 = n := by omega
  rw [e] at h1
  exact h1.symm.trans hw

/-- `h(z) = -∑ log(1 + z λ_i)/2`. -/
lemma Dz_exp : ∃ h : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ 8 → Dz G g z = Complex.exp (h z)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 8 → ‖h z - z / 2 - z ^ 2 * (qq N g : ℂ) / 4‖ ≤ ‖z‖ ^ 3 * β * qq N g / 2) ∧
    h 1 = ((1 / 2 + qq N g / 4 +
      ∑' l : ℕ, (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  have β0 := H.β0
  have β1 := H.β1
  set A := Rc G g with hA
  have hAh : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun a b => ?_
    rw [hA, Rc, Matrix.map_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, centred_symm]
  have hAs : Aᵀ = A := by ext a b; exact Hyp.Rcsym b a
  have nA : ‖A‖ ≤ β := H.nRc
  have trR : trace (centred G g) = -1 := trace_centred H.N0
  have trR2 : trace (centred G g ^ 2) = qq N g := by
    have : ∀ a, (centred G g ^ 2) a a = qq N g / N := fun a => by
      rw [sq, Matrix.mul_apply, ← H.Rsq a]
      exact sum_congr rfl fun b _ => by rw [centred_symm b a, sq]
    simp only [Matrix.trace, Matrix.diag_apply, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [H.NR.ne']
  have trm : ∀ m : ℕ, trace (A ^ m) = ((trace (centred G g ^ m) : ℝ) : ℂ) := by
    intro m
    have e : A ^ m = Complex.ofRealHom.mapMatrix (centred G g ^ m) := by
      rw [map_pow]; rfl
    rw [e]
    simp [Matrix.trace]
  have trA : A.trace = -1 := by
    have := trm 1
    rw [pow_one, pow_one, trR] at this
    simpa using this
  have trA2 : (A * A).trace = (qq N g : ℂ) := by
    have := trm 2
    rw [sq, trR2] at this
    exact this
  refine ⟨fun z => -(∑ i, Complex.log (1 + z * (hAh.eigenvalues i : ℂ))) / 2, ?_, ?_, ?_⟩
  · intro z hz
    exact mom_gs_eigen A hAh hAs β nA β0 (by linarith) z (by linarith)
  · intro z hz
    have h1 : ‖z‖ * β ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hz β0.le
      linarith
    obtain ⟨l1, l2⟩ := log_expand A hAh β nA z h1
    rw [trA, trA2] at l1
    have l3 : ∑ i, hAh.eigenvalues i ^ 2 = qq N g := by
      rw [trA2] at l2
      exact_mod_cast l2.symm
    rw [l3] at l1
    have e : -(∑ i, Complex.log (1 + z * (hAh.eigenvalues i : ℂ))) / 2 - z / 2 - z ^ 2 * (qq N g : ℂ) / 4 =
        -(∑ i, Complex.log (1 + z * (hAh.eigenvalues i : ℂ))) / 2 + z * (-1) / 2 - z ^ 2 * (qq N g : ℂ) / 4 := by
      ring
    simp only
    rw [e]; exact l1
  · set l := hAh.eigenvalues with hl
    have hsp : A = Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) hAh.eigenvectorUnitary
        (diagonal fun i => (l i : ℂ)) := hAh.spectral_theorem
    have pw : ∀ m : ℕ, ∑ i, l i ^ m = trace (centred G g ^ m) := by
      intro m
      have h1 : trace (A ^ m) = ∑ i, (l i : ℂ) ^ m := by
        conv_lhs => rw [hsp]
        rw [← map_pow, trace_conj, diagonal_pow, trace_diagonal]
        rfl
      rw [trm] at h1
      exact_mod_cast h1.symm
    have lb : ∀ i, |l i| ≤ β := by
      intro i
      have h1 := Matrix.l2_opNorm_mulVec A (hAh.eigenvectorBasis i)
      have h2 : A *ᵥ (hAh.eigenvectorBasis i).ofLp = (l i : ℂ) • (hAh.eigenvectorBasis i).ofLp := by
        rw [hAh.mulVec_eigenvectorBasis i]
        funext a
        simp [hl]
      rw [h2] at h1
      have h3 : ‖hAh.eigenvectorBasis i‖ = 1 := hAh.eigenvectorBasis.orthonormal.1 i
      have h4 : (WithLp.equiv 2 (Fin N → ℂ)).symm ((l i : ℂ) • (hAh.eigenvectorBasis i).ofLp) =
          (l i : ℂ) • hAh.eigenvectorBasis i := rfl
      simp only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv] at h1
      have h5 : WithLp.toLp 2 ((l i : ℂ) • (hAh.eigenvectorBasis i).ofLp) = (l i : ℂ) • hAh.eigenvectorBasis i := rfl
      rw [h5, norm_smul, h3, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.trans nA
    have ser : ∀ i, HasSum (fun m : ℕ => (-l i) ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ))) (-Real.log (1 + l i) / 2) := by
      intro i
      have hx : |-l i| < 1 := by rw [abs_neg]; exact (lb i).trans_lt (by linarith)
      have h := (Real.hasSum_pow_div_log_of_abs_lt_one hx).div_const 2
      rw [sub_neg_eq_add] at h
      refine h.congr_fun fun m => ?_
      rw [div_div]; congr 1; push_cast; ring
    have tot := hasSum_sum (s := univ) fun i (_ : i ∈ univ) => ser i
    have eterm : ∀ m : ℕ, ∑ i, (-l i) ^ (m + 1) / (2 * ((m + 1 : ℕ) : ℝ)) =
        (-1) ^ (m + 1) * trace (centred G g ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      intro m
      rw [← sum_div, ← pw, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => neg_pow _ _
    simp only [eterm] at tot
    have tail := (hasSum_nat_add_iff' 2).2 tot
    have val := tail.tsum_eq
    have h2 : ∑ i ∈ range 2, (-1 : ℝ) ^ (i + 1) * trace (centred G g ^ (i + 1)) / (2 * ((i + 1 : ℕ) : ℝ)) =
        1 / 2 + qq N g / 4 := by
      rw [sum_range_succ, sum_range_one, zero_add, pow_one, pow_one, trR, show 1 + 1 = 2 from rfl, trR2]
      norm_num
    rw [h2] at val
    have val' : ∑' m : ℕ, (-1 : ℝ) ^ (m + 3) * trace (centred G g ^ (m + 3)) / (2 * ((m + 3 : ℕ) : ℝ)) =
        ∑ i, -Real.log (1 + l i) / 2 - (1 / 2 + qq N g / 4) := val
    rw [val']
    have lg : ∀ i, Complex.log (1 + 1 * (l i : ℂ)) = ((Real.log (1 + l i) : ℝ) : ℂ) := by
      intro i
      have h0 : 0 ≤ 1 + l i := by
        have := (abs_le.1 (lb i)).1
        linarith
      rw [Complex.ofReal_log h0]; push_cast; rw [one_mul]
    simp only [lg]
    rw [add_sub_cancel]
    push_cast
    rw [← sum_div, sum_neg_distrib]

/-- The terms which are not of order `1/N`. -/
lemma Xi_rest (T0 : ℕ) (κ : ℝ) (hκ : κ = 8 * Real.sqrt (Real.exp 1 * (136 / c₀)))
    (K : ℝ) (hK : K = 2 * Real.exp 1 * κ ^ 2) (hQ : K * (56 * Real.sqrt β) ≤ 1 / 2)
    (hB : K * κ * Real.sqrt T0 / Real.sqrt N ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 8) :
    ‖Xi G g z - 1 - Mx (fun a b => Xm G g z a b)‖ ≤
      (2 * κ ^ 5 + 2048 * κ ^ 7 + T0 * (K * κ * Real.sqrt T0) ^ 3) / (N * Real.sqrt N) +
        2 * (K * (56 * Real.sqrt β)) ^ T0 := by
  have β0 := H.β0
  have β1 := H.β1
  have NR := H.NR
  have hc := H.hc
  set Γ : Fin N → Fin N → ℂ := fun a b => Xm G g z a b with hΓd
  obtain ⟨-, hXsym, -, -, -⟩ := H.facts z hz
  have hΓ : ∀ a b, Γ a b = Γ b a := hXsym
  set μ : ℕ → ℝ := fun t => min (16 * β) (136 * t / (c₀ * N)) with hμ
  set y : ℕ → ℝ := fun t => 8 * Real.sqrt (Real.exp 1 * μ t) with hy
  have y56 : ∀ t, y t ≤ 56 * Real.sqrt β := by
    intro t
    have h1 : Real.sqrt (Real.exp 1 * μ t) ≤ 7 * Real.sqrt β :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_nonneg _))).trans
        (H.eβ 16 (by norm_num) le_rfl)
    simp only [hy]; linarith
  have y0 : ∀ t, 0 ≤ y t := fun t => by simp only [hy]; positivity
  have y2 : ∀ t, y t ≤ 1 / 2 := fun t => (y56 t).trans (by linarith [H.sβ])
  have hbnd := rest_bound Γ hΓ μ (fun t ht _ => H.mpos t ht) (fun J _ => H.restrict z hz J) y (fun _ => rfl)
    (fun t ht => by
      simp only [hy]
      exact mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos (Real.exp_pos 1) (H.mpos t ht)))) y2
  -- the sizes of the weights
  set s := Real.sqrt N with hs
  have s0 : 0 < s := Real.sqrt_pos.2 NR
  have s2 : s ^ 2 = N := Real.sq_sqrt NR.le
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have κ2 : κ ^ 2 = 64 * (Real.exp 1 * (136 / c₀)) := by
    rw [hκ, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have y2le : ∀ t : ℕ, y t ^ 2 ≤ κ ^ 2 * t / N := by
    intro t
    have m0 : 0 ≤ μ t := le_min (by positivity) (by positivity)
    have e : y t ^ 2 = 64 * (Real.exp 1 * μ t) := by
      simp only [hy]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.exp_nonneg _) m0)]; ring
    rw [e, κ2]
    have h1 : μ t ≤ 136 * t / (c₀ * N) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 64 * Real.exp 1 by positivity)
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq ?_))
    field_simp
  have yle : ∀ t : ℕ, y t ≤ κ * Real.sqrt t / s := by
    intro t
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (y2le t).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), s2]
  have y1 : y 1 ≤ κ / s := by simpa using yle 1
  have y2' : y 2 ≤ 2 * κ / s := by
    refine (yle 2).trans (div_le_div_of_nonneg_right ?_ s0.le)
    rw [mul_comm 2 κ]
    refine mul_le_mul_of_nonneg_left ?_ κ0
    push_cast
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set Q := K * (56 * Real.sqrt β) with hQd
  have Q0 : 0 ≤ Q := by positivity
  set B := K * κ * Real.sqrt T0 with hBd
  have B0 : 0 ≤ B := by positivity
  have big : ∑ t ∈ range N, (if 3 ≤ t + 1 then (N.choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 3) ^ (t + 1) else 0) ≤
      T0 * (B / s) ^ 3 + 2 * Q ^ T0 := by
    have term : ∀ t : ℕ, 3 ≤ t + 1 → (N.choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 3) ^ (t + 1) ≤
        (if t ∈ range T0 then (B / s) ^ 3 else 0) + (if T0 < t + 1 then Q ^ (t + 1) else 0) := by
      intro t ht
      set u := t + 1 with hu
      have uR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
      have h1 := choose_pow_le (N := N) u (by omega) (b := 2 * y u ^ 3) (mul_nonneg zero_le_two (pow_nonneg (y0 _) _))
      have h2 : Real.exp 1 * N * (2 * y u ^ 3) / u ≤ K * y u := by
        rw [div_le_iff₀ uR, hK]
        have h3 := mul_le_mul_of_nonneg_left (y2le u) (show 0 ≤ 2 * Real.exp 1 * N * y u by
          exact mul_nonneg (by positivity) (y0 _))
        refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
        field_simp
      have h4 : (N.choose u : ℝ) * (2 * y u ^ 3) ^ u ≤ (K * y u) ^ u := by
        refine h1.trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity)
          (mul_nonneg zero_le_two (pow_nonneg (y0 _) _))) uR.le) h2 _)
      refine h4.trans ?_
      have hKy : 0 ≤ K * y u := mul_nonneg K0 (y0 _)
      by_cases hT : T0 < u
      · rw [if_pos hT]
        refine (pow_le_pow_left₀ hKy (mul_le_mul_of_nonneg_left (y56 u) K0) _).trans
          (le_add_of_nonneg_left ?_)
        split_ifs
        · exact pow_nonneg (div_nonneg B0 s0.le) _
        · exact le_rfl
      · have hm : t ∈ range T0 := mem_range.2 (by omega)
        rw [if_neg hT, add_zero, if_pos hm]
        have h5 : K * y u ≤ B / s := by
          refine (mul_le_mul_of_nonneg_left (yle u) K0).trans ?_
          rw [hBd, show K * (κ * Real.sqrt u / s) = K * κ * Real.sqrt u / s by ring]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (mul_nonneg K0 κ0)) s0.le
          exact_mod_cast (by omega : u ≤ T0)
        exact (pow_le_pow_left₀ hKy h5 _).trans (pow_le_pow_of_le_one (div_nonneg B0 s0.le) hB ht)
    have h1 : ∀ t ∈ range N, (if 3 ≤ t + 1 then (N.choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 3) ^ (t + 1) else 0) ≤
        (if t ∈ range T0 then (B / s) ^ 3 else 0) + (if T0 < t + 1 then Q ^ (t + 1) else 0) := by
      intro t _
      split_ifs with a b c c
      all_goals first
        | exact add_nonneg (pow_nonneg (div_nonneg B0 s0.le) _) (pow_nonneg Q0 _)
        | (simp only [add_zero, zero_add]; positivity)
        | skip
      all_goals
        have := term t a
        simpa only [if_pos, if_neg, b, c, not_false_eq_true] using this
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [sum_ite_mem, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg B0 s0.le) _)
      exact_mod_cast (card_le_card inter_subset_right).trans_eq (card_range T0)
    · rw [← sum_filter]
      have h2 : ∑ t ∈ (range N).filter (fun t => T0 < t + 1), Q ^ (t + 1) ≤ ∑ m ∈ Ico (T0 + 1) (N + 1), Q ^ m := by
        have inj : Set.InjOn (fun t : ℕ => t + 1) ((range N).filter fun t => T0 < t + 1) :=
          fun a _ b _ h => Nat.succ_injective h
        rw [← sum_image (f := fun m => Q ^ m) inj]
        refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => pow_nonneg Q0 _
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
        rw [mem_filter, mem_range] at ht
        exact mem_Ico.2 ⟨by omega, by omega⟩
      refine h2.trans ((geo_tail Q0 hQ _ _).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact pow_le_pow_of_le_one Q0 (hQ.trans (by norm_num)) (Nat.le_succ _)
  set C1 := 2 * κ ^ 5 + 2048 * κ ^ 7 + T0 * B ^ 3 with hC1
  set R := C1 / (N * s) + 2 * Q ^ T0 with hR
  have total : (N : ℝ) * (2 * y 1 ^ 5) + (N : ℝ) ^ 2 * (16 * y 2 ^ 7) +
      ∑ t ∈ range N, (if 3 ≤ t + 1 then (N.choose (t + 1) : ℝ) * (2 * y (t + 1) ^ 3) ^ (t + 1) else 0) ≤ R := by
    have a1 : (N : ℝ) * (2 * y 1 ^ 5) ≤ 2 * κ ^ 5 / (N * s) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (y0 1) y1 5) zero_le_two)
        NR.le).trans_eq ?_
      rw [← s2]
      field_simp
    have a2 : (N : ℝ) ^ 2 * (16 * y 2 ^ 7) ≤ 2048 * κ ^ 7 / (N * s) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (y0 2) y2' 7)
        (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg _)).trans_eq ?_
      rw [← s2]
      field_simp
      ring
    have a3 : (T0 : ℝ) * (B / s) ^ 3 = T0 * B ^ 3 / (N * s) := by
      rw [← s2]; field_simp
    have e : R = 2 * κ ^ 5 / (N * s) + 2048 * κ ^ 7 / (N * s) + (T0 * B ^ 3 / (N * s) + 2 * Q ^ T0) := by
      rw [hR, hC1]; ring
    rw [e, ← a3]
    exact add_le_add (add_le_add a1 a2) big
  -- the sum
  have hsum : Summable fun n => Fx Γ n := H.summ z hz
  have z0 : (0 : Fin N → ℕ) ∉ S0 N := by
    have h0 : spt (0 : Fin N → ℕ) = ∅ := by ext a; simp [spt]
    intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨v, -, hv⟩ := mem_image.1 h
      have := congrArg spt hv
      rw [spt_n4, h0] at this
      exact singleton_ne_empty _ this
    · obtain ⟨J, hJ, hv⟩ := mem_image.1 h
      have := congrArg spt hv
      rw [spt_n3, h0] at this
      rw [this, mem_powersetCard] at hJ
      simp at hJ
  have F0 : Fx Γ 0 = 1 := by simp [Fx, us_zero, haf_zero]
  set F' : (Fin N → ℕ) → ℂ := fun n => if n ∈ insert 0 (S0 N) then 0 else Fx Γ n with hF'
  have split : Xi G g z - 1 - Mx Γ = ∑' n, F' n := by
    have h1 : Xi G g z = ∑' n, Fx Γ n := by
      unfold Xi E Fx
      rw [uk_one]
    have h2 : HasSum (fun n => if n ∈ insert 0 (S0 N) then Fx Γ n else 0) (1 + Mx Γ) := by
      have h3 : ∑ n ∈ insert 0 (S0 N), (if n ∈ insert 0 (S0 N) then Fx Γ n else 0) = 1 + Mx Γ := by
        rw [sum_congr rfl fun n hn => if_pos hn, sum_insert z0, F0, sum_S0 Γ hΓ]
      rw [← h3]
      exact hasSum_sum_of_ne_finset_zero fun n hn => if_neg hn
    have h4 := hsum.hasSum.sub h2
    have e : (fun n => Fx Γ n - if n ∈ insert 0 (S0 N) then Fx Γ n else 0) = F' := by
      funext n
      simp only [hF']
      split_ifs <;> simp
    rw [e] at h4
    rw [h4.tsum_eq, h1]; ring
  rw [split]
  have hsn : Summable fun n => ‖F' n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum.norm
    simp only [hF']
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  refine (norm_tsum_le_tsum_norm hsn).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun t => ?_)
  have e : ∑ n ∈ t, ‖F' n‖ = ∑ n ∈ t.filter (fun n => n ∉ insert 0 (S0 N)), ‖Fx Γ n‖ := by
    rw [sum_filter]
    exact sum_congr rfl fun n _ => by simp only [hF']; split_ifs <;> simp_all
  rw [e]
  refine (hbnd _ fun n hn => ?_).trans total
  have := (mem_filter.1 hn).2
  rw [mem_insert, not_or] at this
  exact this

end Hyp

end

end DenseHost.Templates
