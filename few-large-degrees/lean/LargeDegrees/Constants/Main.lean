module

public import LargeDegrees.ImportedStatement
public import LargeDegrees.Constants.Gauss
public import BoundedDegree.Stirling

@[expose] public section

/-!
# The main term of Isaev, McKay, Southwell and Zhukovskii against `B(s,d)` (lemma 4.1 of the article)

Only linear algebra and Stirling's formula: the host is regular with small spectral norm; no codegrees are used.
-/

namespace LargeDegrees.Constants

open MeasureTheory Matrix Finset BoundedDegree LargeDegrees.Spectral Filter
open scoped Real

noncomputable section

open scoped Classical

variable {N : ℕ}

def Qm (H : SimpleGraph (Fin N)) (s : ℕ) : Matrix (Fin N) (Fin N) ℝ := (s : ℝ) • 1 + H.adjMatrix ℝ

/-- The incidence matrix (vertices × pairs; the columns of the non-edges vanish). -/
def inc (H : SimpleGraph (Fin N)) : Matrix (Fin N) (Sym2 (Fin N)) ℝ := Matrix.of fun v e => H.incMatrix ℝ v e

/-- `x_j + x_k` for the edge `e = jk`. -/
def edgeForm (H : SimpleGraph (Fin N)) (e : Sym2 (Fin N)) (x : Fin N → ℝ) : ℝ := (fun v => inc H v e) ⬝ᵥ x

def uPoly (H : SimpleGraph (Fin N)) (L : ℝ) (x : Fin N → ℝ) : ℝ :=
  L * (1 - 6 * L) / 24 * ∑ e ∈ H.edgeFinset, edgeForm H e x ^ 4

def vPoly (H : SimpleGraph (Fin N)) (l L : ℝ) (x : Fin N → ℝ) : ℝ :=
  L * (1 - 2 * l) / 6 * ∑ e ∈ H.edgeFinset, edgeForm H e x ^ 3

/-- The exponent `4 E u / Λ² - 4 E v² / Λ³`. -/
def Xi (H : SimpleGraph (Fin N)) (s d : ℕ) : ℝ :=
  4 * Gexp (Qm H s) (uPoly H ((d : ℝ) / s * (1 - (d : ℝ) / s))) / ((d : ℝ) / s * (1 - (d : ℝ) / s)) ^ 2
    - 4 * Gexp (Qm H s) (fun x => vPoly H ((d : ℝ) / s) ((d : ℝ) / s * (1 - (d : ℝ) / s)) x ^ 2)
        / ((d : ℝ) / s * (1 - (d : ℝ) / s)) ^ 3

/-- The main term of theorem 3.1 of Isaev–McKay–Southwell–Zhukovskii (without its error `O(N^(-1/2+ε))`). -/
def ismzMain (H : SimpleGraph (Fin N)) (s d : ℕ) : ℝ :=
  2 * (((d : ℝ) / s) ^ ((d : ℝ) / s) * (1 - (d : ℝ) / s) ^ (1 - (d : ℝ) / s)) ^ (-((s : ℝ) * N / 2))
    / ((2 * π * ((d : ℝ) / s * (1 - (d : ℝ) / s))) ^ ((N : ℝ) / 2) * Real.sqrt (Qm H s).det)
    * Real.exp (Xi H s d)

/-! ### Diagonalisation -/

section diag

variable {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℝ}

def cj (U : Matrix n n ℝ) (f : n → ℝ) : Matrix n n ℝ := U * diagonal f * Uᵀ

lemma cj_mul (h : Uᵀ * U = 1) (f g : n → ℝ) : cj U f * cj U g = cj U (fun i => f i * g i) := by
  unfold cj
  rw [show U * diagonal f * Uᵀ * (U * diagonal g * Uᵀ) = U * diagonal f * (Uᵀ * U) * diagonal g * Uᵀ by
    simp only [Matrix.mul_assoc], h, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

lemma cj_one (h : U * Uᵀ = 1) : cj U (fun _ => 1) = 1 := by
  rw [cj, diagonal_one, Matrix.mul_one, h]

lemma cj_trace (h : Uᵀ * U = 1) (f : n → ℝ) : (cj U f).trace = ∑ i, f i := by
  rw [cj, trace_mul_cycle, h, Matrix.one_mul, trace_diagonal]

lemma cj_det (h : Uᵀ * U = 1) (f : n → ℝ) : (cj U f).det = ∏ i, f i := by
  have h1 : Uᵀ.det * U.det = 1 := by rw [← det_mul, h, det_one]
  rw [cj, det_mul, det_mul, det_diagonal]
  linear_combination (∏ i, f i) * h1

lemma cj_transpose (f : n → ℝ) : (cj U f)ᵀ = cj U f := by
  rw [cj, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

lemma cj_add (f g : n → ℝ) : cj U f + cj U g = cj U (fun i => f i + g i) := by
  unfold cj; rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma cj_smul (c : ℝ) (f : n → ℝ) : c • cj U f = cj U (fun i => c * f i) := by
  unfold cj; rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl

end diag

/-! ### The spectrum of the host -/

variable {H : SimpleGraph (Fin N)} {s : ℕ} {ρ : ℝ}

lemma adj_one (hreg : ∀ v, H.degree v = s) : H.adjMatrix ℝ *ᵥ 1 = (s : ℝ) • 1 := by
  funext v
  have h := SimpleGraph.adjMatrix_mulVec_const_apply (G := H) (α := ℝ) (a := 1) (v := v)
  simp only [mul_one, hreg] at h
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact h

lemma dot_adj_comm (x y : Fin N → ℝ) : x ⬝ᵥ H.adjMatrix ℝ *ᵥ y = (H.adjMatrix ℝ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, SimpleGraph.transpose_adjMatrix]

lemma quad_dot (x : Fin N → ℝ) : quad H x = x ⬝ᵥ H.adjMatrix ℝ *ᵥ x := by
  simp only [quad, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma spec_dot (hsp : SpecBound H ρ) (x : Fin N → ℝ) (hx : ∑ v, x v = 0) :
    |x ⬝ᵥ H.adjMatrix ℝ *ᵥ x| ≤ ρ * (x ⬝ᵥ x) := by
  have h := hsp x hx
  rw [quad_dot] at h
  simpa only [dotProduct, pow_two] using h

lemma dot_one (x : Fin N → ℝ) : (1 : Fin N → ℝ) ⬝ᵥ x = ∑ v, x v := one_dotProduct x

lemma sum_adj (hreg : ∀ v, H.degree v = s) (x : Fin N → ℝ) :
    ∑ v, (H.adjMatrix ℝ *ᵥ x) v = s * ∑ v, x v := by
  rw [← dot_one, dot_adj_comm, adj_one hreg, smul_dotProduct, dot_one, smul_eq_mul]

/-- The adjacency matrix in an orthonormal basis: one eigenvalue `s`, the others at most `ρ` in absolute value. -/
lemma exists_diag (hreg : ∀ v, H.degree v = s) (hN : 0 < N) (hsp : SpecBound H ρ) (hρs : ρ < s) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ) (i0 : Fin N), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      H.adjMatrix ℝ = cj U μ ∧ μ i0 = s ∧ ∀ i, i ≠ i0 → |μ i| ≤ ρ := by
  have hA : (H.adjMatrix ℝ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, SimpleGraph.transpose_adjMatrix]
  set U : Matrix (Fin N) (Fin N) ℝ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) with hU
  set μ := hA.eigenvalues with hμ
  have h1 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have h2 : U * Uᵀ = 1 := mul_eq_one_comm.1 h1
  have hdec : H.adjMatrix ℝ = cj U μ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    simpa only [cj, RCLike.ofReal_real_eq_id, Function.id_comp, ← hU, ← hμ] using h
  -- the columns
  set col : Fin N → Fin N → ℝ := fun i v => U v i with hcol
  have hdot : ∀ i j, col i ⬝ᵥ col j = if i = j then 1 else 0 := by
    intro i j
    have h := Matrix.ext_iff.2 h1 i j
    rw [Matrix.one_apply] at h
    exact h
  have heig : ∀ i, H.adjMatrix ℝ *ᵥ col i = μ i • col i := by
    intro i
    have h : H.adjMatrix ℝ * U = U * diagonal μ := by
      rw [hdec, cj, Matrix.mul_assoc, h1, Matrix.mul_one]
    funext v
    have h' := Matrix.ext_iff.2 h v i
    rw [Matrix.mul_diagonal] at h'
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    exact h'
  have hsum : ∀ i, (μ i - s) * ∑ v, col i v = 0 := by
    intro i
    have h := sum_adj hreg (col i)
    rw [heig] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
    linear_combination h
  have hconst : ∀ i, μ i = s → ∀ v, col i v = (∑ u, col i u) / N := by
    intro i hi
    set c := (∑ u, col i u) / N with hc
    set w : Fin N → ℝ := col i - c • 1 with hw
    have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hw0 : ∑ v, w v = 0 := by
      simp only [hw, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sum_sub_distrib,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      field_simp
      ring
    have hAw : H.adjMatrix ℝ *ᵥ w = (s : ℝ) • w := by
      rw [hw, mulVec_sub, mulVec_smul, adj_one hreg, heig, hi, smul_sub, smul_comm]
    have h := spec_dot hsp w hw0
    rw [hAw, dotProduct_smul, smul_eq_mul] at h
    have ww : 0 ≤ w ⬝ᵥ w := sum_nonneg fun _ _ => mul_self_nonneg _
    have : w ⬝ᵥ w = 0 := by
      have h' := (le_abs_self _).trans h
      nlinarith
    intro v
    have h0 := congrFun (dotProduct_self_eq_zero.1 this) v
    simpa [hw, sub_eq_zero] using h0
  have hex : ∃ i, μ i = s := by
    by_contra h
    push Not at h
    have z : ∀ i, ∑ v, col i v = 0 := fun i =>
      (mul_eq_zero.1 (hsum i)).resolve_left (sub_ne_zero.2 (h i))
    have e : (1 : Fin N → ℝ) ᵥ* (U * Uᵀ) = 1 := by rw [h2, vecMul_one]
    have e0 : (1 : Fin N → ℝ) ᵥ* U = 0 := by
      funext i
      change (1 : Fin N → ℝ) ⬝ᵥ col i = 0
      rw [dot_one, z]
    rw [← vecMul_vecMul, e0, zero_vecMul] at e
    exact one_ne_zero (congrFun e ⟨0, hN⟩).symm
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨U, μ, i0, h1, h2, hdec, hi0, fun i hi => ?_⟩
  have z : ∑ v, col i v = 0 := by
    rcases mul_eq_zero.1 (hsum i) with h | h
    swap
    · exact h
    exfalso
    have hi' : μ i = s := sub_eq_zero.1 h
    have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have cc0 : ∀ j, μ j = s → (∑ u, col j u) ≠ 0 := by
      intro j hj h0
      have : col j = 0 := funext fun v => by rw [hconst j hj v, h0, zero_div]; rfl
      have h := hdot j j
      rw [this, dotProduct_zero, if_pos rfl] at h
      exact zero_ne_one h
    have h := hdot i i0
    rw [if_neg hi] at h
    have e : col i ⬝ᵥ col i0 = (N : ℝ) * ((∑ u, col i u) / N * ((∑ u, col i0 u) / N)) := by
      rw [dotProduct, sum_congr rfl fun v _ => by rw [hconst i hi' v, hconst i0 hi0 v]]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e] at h
    exact mul_ne_zero N0 (mul_ne_zero (div_ne_zero (cc0 i hi') N0) (div_ne_zero (cc0 i0 hi0) N0)) h
  have h := spec_dot hsp (col i) z
  rw [heig, dotProduct_smul, smul_eq_mul, hdot, if_pos rfl, mul_one, mul_one] at h
  exact h

lemma log_one_add_bound {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at h
  have e : (∑ i ∈ range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) = -(x - x ^ 2 / 2) := by
    rw [sum_range_succ, sum_range_one]; push_cast; ring
  rw [e, neg_add_eq_sub] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  rw [show (2 + 1 : ℕ) = 3 from rfl]
  have := pow_nonneg (abs_nonneg x) 3
  nlinarith [mul_nonneg this (show 0 ≤ 1 - 2 * |x| by linarith)]

/-- The determinant: `log det (sI + A) = N log s + log 2 - 1/2 - N/(2s) + O(ρ N / s²)`. -/
lemma det_estimate (hreg : ∀ v, H.degree v = s) (hN : 0 < N) (hs : 0 < s) (hsp : SpecBound H ρ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ s / 2) {U : Matrix (Fin N) (Fin N) ℝ} {μ : Fin N → ℝ} {i0 : Fin N} (h1 : Uᵀ * U = 1)
    (h2 : U * Uᵀ = 1) (hdec : H.adjMatrix ℝ = cj U μ) (hi0 : μ i0 = s) (hμ : ∀ i, i ≠ i0 → |μ i| ≤ ρ)
    (htr : (H.adjMatrix ℝ * H.adjMatrix ℝ).trace = s * N) :
    0 < (Qm H s).det ∧
      |Real.log (Qm H s).det - (N * Real.log s + Real.log 2 - 1 / 2 - N / (2 * s))| ≤ 2 * ρ * N / s ^ 2 := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hQ : Qm H s = cj U (fun i => s + μ i) := by
    rw [Qm, hdec, ← cj_one h2, cj_smul, cj_add]; simp
  have pos : ∀ i, 0 < (s : ℝ) + μ i := by
    intro i
    by_cases h : i = i0
    · rw [h, hi0]; linarith
    · have := (abs_le.1 (hμ i h)).1; linarith
  have hdet : (Qm H s).det = ∏ i, ((s : ℝ) + μ i) := by rw [hQ, cj_det h1]
  refine ⟨hdet ▸ prod_pos fun i _ => pos i, ?_⟩
  have s1 : ∑ i, μ i = 0 := by
    rw [← cj_trace h1, ← hdec, SimpleGraph.trace_adjMatrix]
  have s2 : ∑ i, μ i ^ 2 = s * N := by
    rw [← htr, hdec, cj_mul h1, cj_trace h1]
    exact sum_congr rfl fun i _ => pow_two _
  have e1 : ∑ i ∈ univ.erase i0, μ i = -s := by
    have h := add_sum_erase univ μ (mem_univ i0)
    rw [s1, hi0] at h; linarith
  have e2 : ∑ i ∈ univ.erase i0, μ i ^ 2 = s * N - s ^ 2 := by
    have h := add_sum_erase univ (fun i => μ i ^ 2) (mem_univ i0)
    rw [s2, hi0] at h; linarith
  have hlog : Real.log (Qm H s).det = N * Real.log s + Real.log 2
      + ∑ i ∈ univ.erase i0, Real.log (1 + μ i / s) := by
    have each : ∀ i, Real.log ((s : ℝ) + μ i) = Real.log s + Real.log (1 + μ i / s) := by
      intro i
      have e : (s : ℝ) + μ i = s * (1 + μ i / s) := by field_simp
      have p : 0 < 1 + μ i / s := by
        have := pos i
        rw [e] at this
        exact pos_of_mul_pos_right this s0.le
      rw [e, Real.log_mul s0.ne' p.ne']
    rw [hdet, Real.log_prod fun i _ => (pos i).ne', sum_congr rfl fun i _ => each i, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_sum_erase univ _ (mem_univ i0), hi0,
      div_self s0.ne']
    norm_num
    ring
  have main : ∑ i ∈ univ.erase i0, (μ i / s - (μ i / s) ^ 2 / 2) = (-(1 / 2) - (N : ℝ) / (2 * (s : ℝ)) : ℝ) := by
    have e : ∀ i, μ i / (s : ℝ) - (μ i / s) ^ 2 / 2 = (1 / s) * μ i - (1 / (2 * s ^ 2)) * μ i ^ 2 := by
      intro i; field_simp
    simp_rw [e]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, e1, e2]
    field_simp
    ring
  have err : ∑ i ∈ univ.erase i0, |Real.log (1 + μ i / s) - (μ i / s - (μ i / s) ^ 2 / 2)|
      ≤ 2 * ρ * N / s ^ 2 := by
    have each : ∀ i ∈ univ.erase i0,
        |Real.log (1 + μ i / s) - (μ i / s - (μ i / s) ^ 2 / 2)| ≤ 2 * ρ / s ^ 3 * μ i ^ 2 := by
      intro i hi
      have hm := hμ i (mem_erase.1 hi).1
      have hx : |μ i / s| = |μ i| / s := by rw [abs_div, abs_of_pos s0]
      have hx2 : |μ i / s| ≤ 1 / 2 := by
        rw [hx, div_le_iff₀ s0]; linarith
      refine (log_one_add_bound hx2).trans ?_
      rw [hx, div_pow, ← sq_abs (μ i)]
      have : |μ i| ^ 3 ≤ ρ * |μ i| ^ 2 := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      rw [show 2 * ρ / (s : ℝ) ^ 3 * |μ i| ^ 2 = 2 * (ρ * |μ i| ^ 2 / s ^ 3) by ring]
      gcongr
    refine (sum_le_sum each).trans ?_
    rw [← mul_sum, e2]
    have h := mul_le_mul_of_nonneg_left (show (s : ℝ) * N - s ^ 2 ≤ s * N by nlinarith)
      (show 0 ≤ 2 * ρ / (s : ℝ) ^ 3 by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
  have e : Real.log (Qm H s).det - (N * Real.log s + Real.log 2 - 1 / 2 - N / (2 * s))
      = ∑ i ∈ univ.erase i0, (Real.log (1 + μ i / s) - (μ i / s - (μ i / s) ^ 2 / 2)) := by
    rw [sum_sub_distrib, main, hlog]; ring
  rw [e]
  exact (abs_sum_le_sum_abs _ _).trans err

/-! ### The edge variables -/

lemma inc01 (v : Fin N) (e : Sym2 (Fin N)) : inc H v e = if e ∈ H.incidenceSet v then 1 else 0 :=
  SimpleGraph.incMatrix_apply' (R := ℝ) H

lemma inc_nonneg (v : Fin N) (e : Sym2 (Fin N)) : 0 ≤ inc H v e := by
  rw [inc01]; split <;> norm_num

lemma inc_sq (v : Fin N) (e : Sym2 (Fin N)) : inc H v e * inc H v e = inc H v e := by
  rw [inc01]; split <;> norm_num

/-- `Σ_v B_{ve}`. -/
lemma col_sum (e : Sym2 (Fin N)) : ∑ v, inc H v e = if e ∈ H.edgeSet then 2 else 0 := by
  split_ifs with h
  · exact SimpleGraph.sum_incMatrix_apply_of_mem_edgeSet (R := ℝ) H h
  · exact SimpleGraph.sum_incMatrix_apply_of_notMem_edgeSet (R := ℝ) H h

lemma col_zero {e : Sym2 (Fin N)} (h : e ∉ H.edgeSet) (v : Fin N) : inc H v e = 0 :=
  SimpleGraph.incMatrix_of_notMem_incidenceSet (R := ℝ) H fun h' => h h'.1

def Cm (H : SimpleGraph (Fin N)) : Matrix (Sym2 (Fin N)) (Sym2 (Fin N)) ℝ := (inc H)ᵀ * inc H

lemma Cm_apply (e f : Sym2 (Fin N)) : Cm H e f = ∑ v, inc H v e * inc H v f := by
  simp only [Cm, Matrix.mul_apply, Matrix.transpose_apply]

lemma Cm_diag (e : Sym2 (Fin N)) : Cm H e e = if e ∈ H.edgeSet then 2 else 0 := by
  rw [Cm_apply, sum_congr rfl fun v _ => inc_sq v e, col_sum]

lemma Cm_off {e f : Sym2 (Fin N)} (h : e ≠ f) : Cm H e f = 0 ∨ Cm H e f = 1 := by
  have key : ∀ u v, inc H u e * inc H u f ≠ 0 → inc H v e * inc H v f ≠ 0 → u = v := by
    intro u v hu hv
    have mem : ∀ (w : Fin N) (g : Sym2 (Fin N)), inc H w g ≠ 0 → w ∈ g := by
      intro w g hw
      rw [inc01] at hw
      by_contra hc
      exact hw (if_neg fun h' => hc h'.2)
    by_contra huv
    have a := (Sym2.mem_and_mem_iff huv).1 ⟨mem u e (left_ne_zero_of_mul hu), mem v e (left_ne_zero_of_mul hv)⟩
    have b := (Sym2.mem_and_mem_iff huv).1 ⟨mem u f (right_ne_zero_of_mul hu), mem v f (right_ne_zero_of_mul hv)⟩
    exact h (a.trans b.symm)
  rw [Cm_apply]
  by_cases hex : ∃ v, inc H v e * inc H v f ≠ 0
  swap
  · push Not at hex
    exact Or.inl (sum_eq_zero fun v _ => hex v)
  obtain ⟨v, hv⟩ := hex
  refine Or.inr ?_
  rw [sum_eq_single v (fun u _ hu => by_contra fun h => hu (key u v h hv)) (fun h => (h (mem_univ v)).elim)]
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hv
  rw [inc01] at a b ⊢
  rw [inc01]
  split_ifs at a b ⊢ <;> simp_all

lemma Cm_nonneg (e f : Sym2 (Fin N)) : 0 ≤ Cm H e f := by
  rw [Cm_apply]; exact sum_nonneg fun v _ => mul_nonneg (inc_nonneg _ _) (inc_nonneg _ _)

lemma Cm_le (e f : Sym2 (Fin N)) : Cm H e f ≤ 2 := by
  by_cases h : e = f
  · rw [h, Cm_diag]; split <;> norm_num
  · rcases Cm_off (H := H) h with h | h <;> rw [h] <;> norm_num

lemma sum_edge_ind (f : Sym2 (Fin N) → ℝ) :
    ∑ e, (if e ∈ H.edgeSet then f e else 0) = ∑ e ∈ H.edgeFinset, f e := by
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

lemma card_edges (hreg : ∀ v, H.degree v = s) : (H.edgeFinset.card : ℝ) = s * N / 2 := by
  have h := H.sum_degrees_eq_twice_card_edges
  simp_rw [hreg] at h
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have h' : (N : ℝ) * s = 2 * H.edgeFinset.card := by exact_mod_cast h
  linarith

lemma inc_mul_transpose (hreg : ∀ v, H.degree v = s) : inc H * (inc H)ᵀ = Qm H s := by
  rw [show inc H = H.incMatrix ℝ from rfl, SimpleGraph.incMatrix_mul_transpose]
  ext a b
  simp only [of_apply, Qm, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases h : a = b
  · subst h; simp [hreg]
  · simp [h]

lemma row_sum (hreg : ∀ v, H.degree v = s) (v : Fin N) : ∑ e, inc H v e = s := by
  change ∑ e, H.incMatrix ℝ v e = _
  rw [SimpleGraph.sum_incMatrix_apply, hreg]

/-! ### The sums `S₁`, `S₂`, `S₃` -/

section sums

variable (hreg : ∀ v, H.degree v = s) {G : Matrix (Fin N) (Fin N) ℝ}

def Pm (H : SimpleGraph (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) : Matrix (Sym2 (Fin N)) (Sym2 (Fin N)) ℝ :=
  (inc H)ᵀ * G * inc H

lemma Pm_apply (e f : Sym2 (Fin N)) :
    Pm H G e f = (fun v => inc H v e) ⬝ᵥ G *ᵥ (fun v => inc H v f) := by
  simp only [Pm, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Pm_zero {e : Sym2 (Fin N)} (h : e ∉ H.edgeSet) (f : Sym2 (Fin N)) : Pm H G e f = 0 := by
  have : (fun v => inc H v e) = 0 := funext fun v => col_zero h v
  rw [Pm_apply, this, zero_dotProduct]

lemma Pm_symm (hG : Gᵀ = G) : (Pm H G)ᵀ = Pm H G := by
  rw [Pm, transpose_mul, transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]

def S1 (H : SimpleGraph (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ e, Pm H G e e ^ 2
def S2 (H : SimpleGraph (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ e, ∑ f, Pm H G e e * Pm H G f f * Pm H G e f
def S3 (H : SimpleGraph (Fin N)) (G : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ e, ∑ f, Pm H G e f ^ 3

set_option maxHeartbeats 2000000 in
include hreg in
lemma sums (hN : 0 < N) (hs4 : 4 ≤ s) (hsp : SpecBound H ρ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ s / 2)
    (hG : Gᵀ = G) (hQG : Qm H s * G = 1) (hGQ : G * Qm H s = 1)
    (htr : (H.adjMatrix ℝ * H.adjMatrix ℝ).trace = s * N) :
    |S1 H G - 2 * N / s| ≤ N * (2 / N + 4 * ρ / s) ^ 2 / (2 * s) ∧
    |S2 H G - 2 * N / s| ≤ N * (2 / N + 4 * ρ / s) ^ 2 / (2 * s) ∧
    |S3 H G - N / s| ≤ 9 * N / s ^ 2 + 4 * N * (2 / N + 4 * ρ / s) / s := by
  set m : ℝ := 2 / N + 4 * ρ / s with hm
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have s4 : (4 : ℝ) ≤ s := by exact_mod_cast hs4
  have s0 : (0 : ℝ) < s := by linarith
  have m0 : 0 ≤ m := by positivity
  set A := H.adjMatrix ℝ with hA
  set K : Matrix (Fin N) (Fin N) ℝ := (s : ℝ) • G - 1 with hK
  set eps : Matrix (Sym2 (Fin N)) (Sym2 (Fin N)) ℝ := (inc H)ᵀ * K * inc H with heps
  have hsplit : ∀ e f, (s : ℝ) * Pm H G e f = Cm H e f + eps e f := by
    intro e f
    have h : eps = (s : ℝ) • Pm H G - Cm H := by
      rw [heps, hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Pm, Cm]
    rw [h]; simp
  have hQ1 : Qm H s *ᵥ 1 = (2 * s : ℝ) • 1 := by
    rw [Qm, add_mulVec, smul_mulVec, one_mulVec, adj_one hreg, ← add_smul, two_mul]
  have hG1 : G *ᵥ 1 = (1 / (2 * s) : ℝ) • 1 := by
    have h := congrArg (G *ᵥ ·) hQ1
    simp only [mulVec_mulVec, hGQ, one_mulVec, mulVec_smul] at h
    conv_rhs => rw [h]
    rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
  have hK1 : K *ᵥ 1 = (-(1 / 2) : ℝ) • 1 := by
    rw [hK, sub_mulVec, smul_mulVec, one_mulVec, hG1, smul_smul,
      show (s : ℝ) * (1 / (2 * s)) = 1 / 2 by field_simp]
    ext; simp; norm_num
  have hKt : Kᵀ = K := by rw [hK, transpose_sub, transpose_smul, hG, transpose_one]
  -- F4
  have F4 : ∀ e f, |eps e f| ≤ m := by
    intro e f
    have eap : eps e f = (fun v => inc H v e) ⬝ᵥ K *ᵥ (fun v => inc H v f) := by
      simp only [heps, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    by_cases he : e ∈ H.edgeSet
    swap
    · have : (fun v => inc H v e) = 0 := funext fun v => col_zero he v
      rw [eap, this, zero_dotProduct, abs_zero]; exact m0
    by_cases hf : f ∈ H.edgeSet
    swap
    · have : (fun v => inc H v f) = 0 := funext fun v => col_zero hf v
      rw [eap, this, mulVec_zero, dotProduct_zero, abs_zero]; exact m0
    set c : ℝ := 2 / N with hc
    have hw : ∀ g ∈ H.edgeSet, ∃ w : Fin N → ℝ, (fun v => inc H v g) = w + c • 1 ∧ ∑ v, w v = 0 ∧ w ⬝ᵥ w ≤ 2 := by
      intro g hg
      refine ⟨(fun v => inc H v g) - c • 1, (sub_add_cancel _ _).symm, ?_, ?_⟩
      · simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sum_sub_distrib, col_sum,
          if_pos hg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
        field_simp
        ring
      · have each : ∀ v, (inc H v g - c) * (inc H v g - c) = inc H v g - 2 * c * inc H v g + c * c := by
          intro v; linear_combination inc_sq (H := H) v g
        have e2 : ∑ v, (inc H v g - c) * (inc H v g - c) = 2 - 4 / N := by
          simp_rw [each]
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, col_sum, if_pos hg, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, hc]
          field_simp
          ring
        have : (0 : ℝ) ≤ 4 / N := by positivity
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
    obtain ⟨w, ew, w0, w2⟩ := hw e he
    obtain ⟨w', ew', w0', w2'⟩ := hw f hf
    have c1 : (1 : Fin N → ℝ) ⬝ᵥ K *ᵥ w' = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hKt, hK1, smul_dotProduct, dot_one, w0', smul_zero]
    have c2 : w ⬝ᵥ K *ᵥ (1 : Fin N → ℝ) = 0 := by
      rw [hK1, dotProduct_smul, dotProduct_one, w0, smul_zero]
    have c3 : (1 : Fin N → ℝ) ⬝ᵥ K *ᵥ (1 : Fin N → ℝ) = -(N : ℝ) / 2 := by
      rw [hK1, dotProduct_smul, dot_one]
      simp; ring
    have expand : eps e f = w ⬝ᵥ K *ᵥ w' - 2 / N := by
      rw [eap, ew, ew', mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, c1, c2, c3, hc]
      simp only [smul_eq_mul]
      field_simp
      ring
    set z := G *ᵥ w' with hz
    have hQz : Qm H s *ᵥ z = w' := by rw [hz, mulVec_mulVec, hQG, one_mulVec]
    have hz0 : ∑ v, z v = 0 := by
      rw [← dot_one, hz, dotProduct_mulVec, ← mulVec_transpose, hG, hG1, smul_dotProduct, dot_one, w0', smul_zero]
    have hw' : w' = (s : ℝ) • z + A *ᵥ z := by
      rw [← hQz, Qm, add_mulVec, smul_mulVec, one_mulVec]
    have hKw : K *ᵥ w' = -(A *ᵥ z) := by
      rw [hK, sub_mulVec, smul_mulVec, one_mulVec, ← hz]
      conv_lhs => arg 2; rw [hw']
      abel
    have hAz0 : ∑ v, (A *ᵥ z) v = 0 := by rw [hA, sum_adj hreg, hz0, mul_zero]
    have zz0 : 0 ≤ z ⬝ᵥ z := sum_nonneg fun _ _ => mul_self_nonneg _
    have aa0 : 0 ≤ (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := sum_nonneg fun _ _ => mul_self_nonneg _
    have CS : ∀ x y : Fin N → ℝ, (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      intro x y
      simpa only [dotProduct, ← pow_two] using sum_mul_sq_le_sq_mul_sq univ x y
    -- the norm of `A z`
    have hAz : (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ ρ ^ 2 * (z ⬝ᵥ z) := by
      have pol : ∀ x y : Fin N → ℝ, ∑ v, x v = 0 → ∑ v, y v = 0 →
          4 * (x ⬝ᵥ A *ᵥ y) ≤ 2 * ρ * (x ⬝ᵥ x + y ⬝ᵥ y) := by
        intro x y hx hy
        have a := (abs_le.1 (spec_dot hsp (x + y) (by simp [sum_add_distrib, hx, hy]))).2
        have b := (abs_le.1 (spec_dot hsp (x - y) (by simp [sum_sub_distrib, hx, hy]))).1
        have sym : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by rw [dotProduct_comm, hA, ← dot_adj_comm]
        rw [← hA] at a b
        simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, sym,
          dotProduct_comm y x] at a b
        linarith
      rcases hρ0.lt_or_eq with hr | hr
      · have h := pol (A *ᵥ z) (ρ • z) hAz0 (by simp [← mul_sum, hz0])
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul] at h
        have h' : ρ * ((A *ᵥ z) ⬝ᵥ (A *ᵥ z)) ≤ ρ * (ρ ^ 2 * (z ⬝ᵥ z)) := by linarith
        exact le_of_mul_le_mul_left h' hr
      · have h := pol (A *ᵥ z) z hAz0 hz0
        rw [← hr] at h ⊢
        linarith
    have hZ : z ⬝ᵥ z ≤ 8 / s ^ 2 := by
      have low : (s : ℝ) / 2 * (z ⬝ᵥ z) ≤ w' ⬝ᵥ z := by
        have h := (abs_le.1 (spec_dot hsp z hz0)).1
        rw [← hA] at h
        have e : w' ⬝ᵥ z = s * (z ⬝ᵥ z) + z ⬝ᵥ A *ᵥ z := by
          conv_lhs => arg 1; rw [hw']
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (A *ᵥ z)]
        have := mul_le_mul_of_nonneg_right hρ zz0
        linarith
      have h1 := pow_le_pow_left₀ (mul_nonneg (by positivity) zz0) low 2
      have h2 := h1.trans ((CS w' z).trans (mul_le_mul_of_nonneg_right w2' zz0))
      rw [le_div_iff₀ (by positivity)]
      rcases zz0.lt_or_eq with h | h
      · refine le_of_mul_le_mul_right ?_ h
        nlinarith
      · rw [← h]; norm_num
    have hwAz : |w ⬝ᵥ (A *ᵥ z)| ≤ 4 * ρ / s := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h1 := (CS w (A *ᵥ z)).trans (mul_le_mul w2 (hAz.trans (mul_le_mul_of_nonneg_left hZ (sq_nonneg ρ)))
        aa0 zero_le_two)
      refine h1.trans (le_of_eq ?_)
      ring
    rw [expand, hKw, dotProduct_neg]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 / N by positivity), hm]
    linarith
  -- basic identities
  have hE := card_edges (H := H) hreg
  have trP : ∑ e, Pm H G e e = N := by
    change (Pm H G).trace = _
    rw [Pm, trace_mul_cycle, inc_mul_transpose hreg, hQG, trace_one, Fintype.card_fin]
  set χ : Sym2 (Fin N) → ℝ := fun e => if e ∈ H.edgeSet then 1 else 0 with hχ
  set δ : Sym2 (Fin N) → ℝ := fun e => (s : ℝ) / 2 * Pm H G e e - χ e with hδ
  have hPee : ∀ e, Pm H G e e = 2 / s * (χ e + δ e) := by
    intro e; simp only [hδ]; field_simp; ring
  have χχ : ∀ e, χ e * χ e = χ e := fun e => by simp only [hχ]; split <;> norm_num
  have δχ : ∀ e, χ e * δ e = δ e := by
    intro e
    by_cases h : e ∈ H.edgeSet
    · simp [hχ, h]
    · simp [hδ, hχ, h, Pm_zero h]
  have sχ : ∑ e, χ e = s * N / 2 := by
    rw [hχ, sum_edge_ind (H := H) fun _ => (1 : ℝ), sum_const, nsmul_eq_mul, mul_one, hE]
  have sδ : ∑ e, δ e = 0 := by
    simp only [hδ]
    rw [sum_sub_distrib, ← mul_sum, trP, sχ]; ring
  have hδle : ∀ e, δ e ^ 2 ≤ χ e * (m ^ 2 / 4) := by
    intro e
    by_cases h : e ∈ H.edgeSet
    · have e1 : δ e = eps e e / 2 := by
        have := hsplit e e
        rw [Cm_diag, if_pos h] at this
        simp only [hδ, hχ, if_pos h]
        linear_combination (1 / 2 : ℝ) * this
      have := pow_le_pow_left₀ (abs_nonneg _) (F4 e e) 2
      rw [sq_abs] at this
      simp only [hχ, if_pos h, one_mul]
      rw [e1, div_pow]; linarith
    · simp [hδ, hχ, h, Pm_zero h]
  have δδ : δ ⬝ᵥ δ ≤ s * N * m ^ 2 / 8 := by
    have h := sum_le_sum (s := univ) fun e _ => hδle e
    rw [← sum_mul, sχ] at h
    rw [dotProduct, sum_congr rfl fun e _ => (pow_two (δ e)).symm]
    linarith
  have δδ0 : 0 ≤ δ ⬝ᵥ δ := sum_nonneg fun _ _ => mul_self_nonneg _
  have fin : ∀ y : ℝ, 0 ≤ y → y ≤ δ ⬝ᵥ δ → ∀ S : ℝ, S = 2 * N / s + 4 / s ^ 2 * y →
      |S - 2 * N / s| ≤ N * m ^ 2 / (2 * s) := by
    intro y y0 yle S hS
    rw [hS, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left (yle.trans δδ) (show (0 : ℝ) ≤ 4 / s ^ 2 by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have h1 : |S1 H G - 2 * N / s| ≤ N * m ^ 2 / (2 * s) := by
    refine fin (δ ⬝ᵥ δ) δδ0 le_rfl _ ?_
    have each : ∀ e, Pm H G e e ^ 2 = 4 / s ^ 2 * (χ e + 2 * δ e + δ e * δ e) := by
      intro e
      rw [hPee]
      linear_combination (4 / (s : ℝ) ^ 2) * χχ e + (8 / (s : ℝ) ^ 2) * δχ e
    rw [S1, sum_congr rfl fun e _ => each e, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sχ, sδ,
      dotProduct]
    field_simp
    ring
  have h2 : |S2 H G - 2 * N / s| ≤ N * m ^ 2 / (2 * s) := by
    set P := Pm H G with hP
    have Pt : Pᵀ = P := Pm_symm hG
    have Pidem : P * P = P := by
      rw [hP, Pm]
      rw [show (inc H)ᵀ * G * inc H * ((inc H)ᵀ * G * inc H)
          = (inc H)ᵀ * G * (inc H * (inc H)ᵀ) * G * inc H by simp only [Matrix.mul_assoc],
        inc_mul_transpose hreg, Matrix.mul_assoc ((inc H)ᵀ) G, hGQ, Matrix.mul_one]
    have χinc : χ = (1 / 2 : ℝ) • ((inc H)ᵀ *ᵥ 1) := by
      funext e
      have : ((inc H)ᵀ *ᵥ 1) e = ∑ v, inc H v e := by simp [mulVec, dotProduct]
      rw [Pi.smul_apply, this, col_sum, hχ]
      simp only [smul_eq_mul]; split <;> norm_num
    have Pχ : P *ᵥ χ = χ := by
      rw [χinc, mulVec_smul, hP, Pm, mulVec_mulVec]
      congr 2
      rw [Matrix.mul_assoc ((inc H)ᵀ * G), inc_mul_transpose hreg, Matrix.mul_assoc, hGQ, Matrix.mul_one]
    have symm : ∀ x y : Sym2 (Fin N) → ℝ, x ⬝ᵥ P *ᵥ y = (P *ᵥ x) ⬝ᵥ y := by
      intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, Pt]
    have PδPδ : (P *ᵥ δ) ⬝ᵥ (P *ᵥ δ) = δ ⬝ᵥ P *ᵥ δ := by
      rw [← symm, mulVec_mulVec, Pidem]
    refine fin (δ ⬝ᵥ P *ᵥ δ) ?_ ?_ _ ?_
    · rw [← PδPδ]; exact sum_nonneg fun _ _ => mul_self_nonneg _
    · have h : 0 ≤ (δ - P *ᵥ δ) ⬝ᵥ (δ - P *ᵥ δ) := sum_nonneg fun _ _ => mul_self_nonneg _
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ δ) δ, PδPδ] at h
      linarith
    · have pvec : (fun e => P e e) = (2 / s : ℝ) • (χ + δ) := funext fun e => by
        rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hPee]
      have e1 : S2 H G = (fun e => P e e) ⬝ᵥ P *ᵥ (fun e => P e e) := by
        rw [S2]
        simp only [dotProduct, mulVec, mul_sum, ← hP]
        exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
      have χδ : χ ⬝ᵥ δ = 0 := by rw [dotProduct, sum_congr rfl fun e _ => δχ e, sδ]
      have χχ' : χ ⬝ᵥ χ = s * N / 2 := by rw [dotProduct, sum_congr rfl fun e _ => χχ e, sχ]
      have a : χ ⬝ᵥ P *ᵥ δ = 0 := by rw [symm, Pχ, χδ]
      have b : δ ⬝ᵥ P *ᵥ χ = 0 := by rw [Pχ, dotProduct_comm, χδ]
      rw [e1, pvec, mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add,
        dotProduct_add, a, b, Pχ, χχ']
      simp only [smul_eq_mul]
      field_simp
      ring
  refine ⟨h1, h2, ?_⟩
  -- F3 and the cubes
  have epst : epsᵀ = eps := by
    rw [heps, transpose_mul, transpose_mul, transpose_transpose, hKt, Matrix.mul_assoc]
  have F3 : ∑ e, ∑ f, eps e f ^ 2 = s * N := by
    have e1 : ∑ e, ∑ f, eps e f ^ 2 = (eps * eps).trace := by
      simp only [trace, diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
      rw [pow_two]
      conv_lhs => arg 2; rw [← epst]
      rfl
    have KQ : K * Qm H s = -A := by
      rw [hK, Matrix.sub_mul, Matrix.smul_mul, hGQ, Matrix.one_mul, Qm, ← hA]
      abel
    have e2 : eps * eps = (inc H)ᵀ * (K * (inc H * (inc H)ᵀ) * K * inc H) := by
      rw [heps]; simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm, inc_mul_transpose hreg,
      show K * Qm H s * K * inc H * (inc H)ᵀ = (K * Qm H s) * (K * (inc H * (inc H)ᵀ)) by
        simp only [Matrix.mul_assoc],
      inc_mul_transpose hreg, KQ, neg_mul_neg]
    exact htr
  have C1 : ∑ e, ∑ f, Cm H e f = N * s ^ 2 := by
    simp_rw [Cm_apply]
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
    have each : ∀ v, ∑ e, ∑ f, inc H v e * inc H v f = (s : ℝ) ^ 2 := by
      intro v
      rw [← Fintype.sum_mul_sum, row_sum hreg, pow_two]
    rw [sum_congr rfl fun v _ => each v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have Cpow : ∀ (k : ℕ), k ≠ 0 → ∑ e, ∑ f, Cm H e f ^ k = N * s ^ 2 + (2 ^ k - 2) * (s * N / 2) := by
    intro k hk
    have each : ∀ e f, Cm H e f ^ k = Cm H e f + if e = f then (2 ^ k - 2) * χ e else 0 := by
      intro e f
      by_cases h : e = f
      · subst h
        rw [if_pos rfl, Cm_diag, hχ]
        dsimp only
        split
        · ring
        · rw [zero_pow hk]; ring
      · rw [if_neg h, add_zero]
        rcases Cm_off (H := H) h with h | h
        · rw [h, zero_pow hk]
        · rw [h, one_pow]
    simp_rw [each, sum_add_distrib, sum_ite_eq univ, if_pos (mem_univ _)]
    rw [C1, ← mul_sum, sχ]
  have C3 := Cpow 3 (by norm_num)
  have C2 := Cpow 2 (by norm_num)
  have dbl : ∀ f g : Sym2 (Fin N) → Sym2 (Fin N) → ℝ, (∀ e f', |f e f'| ≤ g e f') →
      |∑ e, ∑ f', f e f'| ≤ ∑ e, ∑ f', g e f' := fun f g h =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f' _ => h e f'))
  have T1 : |∑ e, ∑ f, Cm H e f ^ 2 * eps e f| ≤ m * (N * s ^ 2 + N * s) := by
    refine (dbl _ (fun e f => m * Cm H e f ^ 2) fun e f => ?_).trans (le_of_eq ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (F4 e f) (sq_nonneg _)
    · simp_rw [← mul_sum]
      rw [C2]; ring
  have T2 : |∑ e, ∑ f, Cm H e f * eps e f ^ 2| ≤ 2 * (s * N) := by
    refine (dbl _ (fun e f => 2 * eps e f ^ 2) fun e f => ?_).trans (le_of_eq ?_)
    · rw [abs_mul, abs_of_nonneg (Cm_nonneg _ _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Cm_le _ _) (sq_nonneg _)
    · simp_rw [← mul_sum]
      rw [F3]
  have T3 : |∑ e, ∑ f, eps e f ^ 3| ≤ m * (s * N) := by
    refine (dbl _ (fun e f => m * eps e f ^ 2) fun e f => ?_).trans (le_of_eq ?_)
    · rw [pow_succ', abs_mul, abs_of_nonneg (sq_nonneg (eps e f))]
      exact mul_le_mul_of_nonneg_right (F4 e f) (sq_nonneg _)
    · simp_rw [← mul_sum]
      rw [F3]
  have expand : (s : ℝ) ^ 3 * S3 H G = (∑ e, ∑ f, Cm H e f ^ 3) + 3 * (∑ e, ∑ f, Cm H e f ^ 2 * eps e f)
      + 3 * (∑ e, ∑ f, Cm H e f * eps e f ^ 2) + ∑ e, ∑ f, eps e f ^ 3 := by
    rw [S3]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [← mul_pow, hsplit]; ring
  have main : |(s : ℝ) ^ 3 * S3 H G - N * s ^ 2| ≤ 9 * N * s + 4 * m * N * s ^ 2 := by
    rw [expand, C3]
    have a := abs_le.1 T1
    have b := abs_le.1 T2
    have c := abs_le.1 T3
    have e : ((2 : ℝ) ^ 3 - 2) = 6 := by norm_num
    rw [e]
    have k : m * (4 * (N * s)) ≤ m * (N * s ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ m0
      have := mul_le_mul_of_nonneg_left s4 (mul_nonneg N0.le s0.le)
      nlinarith
    have Ns : 0 ≤ (N : ℝ) * s := by positivity
    rw [abs_le]
    constructor <;> nlinarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have e : S3 H G - N / s = ((s : ℝ) ^ 3 * S3 H G - N * s ^ 2) / s ^ 3 := by field_simp
  rw [e, abs_div, abs_of_pos (pow_pos s0 3), div_le_iff₀ (pow_pos s0 3)]
  refine main.trans (le_of_eq ?_)
  field_simp

end sums

/-! ### The Gaussian moments -/

lemma Xi_eq {d : ℕ} (hd1 : 1 ≤ d) (hds : d < s) {G T : Matrix (Fin N) (Fin N) ℝ} (hT : Tᵀ = T)
    (hTQ : Tᵀ * ((2 : ℝ) • Qm H s) * T = 1) (hTT : T * T = (1 / 2 : ℝ) • G) :
    Xi H s d = (1 - 6 * ((d : ℝ) / s * (1 - (d : ℝ) / s))) / (8 * ((d : ℝ) / s * (1 - (d : ℝ) / s))) * S1 H G
      - (1 - 4 * ((d : ℝ) / s * (1 - (d : ℝ) / s))) / (24 * ((d : ℝ) / s * (1 - (d : ℝ) / s)))
        * (3 * S2 H G + 2 * S3 H G) := by
  set l : ℝ := (d : ℝ) / s with hl
  set L : ℝ := l * (1 - l) with hL
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have l0 : 0 < l := div_pos (by exact_mod_cast hd1) s0
  have l1 : l < 1 := by rw [hl, div_lt_one s0]; exact_mod_cast hds
  have L0 : 0 < L := mul_pos l0 (by linarith)
  set a : Sym2 (Fin N) → Fin N → ℝ := fun e => T *ᵥ fun v => inc H v e with ha
  have hform : ∀ e g, edgeForm H e (T *ᵥ g) = a e ⬝ᵥ g := by
    intro e g
    rw [edgeForm, dotProduct_mulVec, ← mulVec_transpose, hT]
  have hdot : ∀ e f, a e ⬝ᵥ a f = Pm H G e f / 2 := by
    intro e f
    have h : a e ⬝ᵥ a f = (fun v => inc H v e) ⬝ᵥ (T * T) *ᵥ fun v => inc H v f := by
      change (T *ᵥ fun v => inc H v e) ⬝ᵥ (T *ᵥ fun v => inc H v f) = _
      rw [← mulVec_mulVec, dotProduct_mulVec (fun v => inc H v e) T, ← mulVec_transpose, hT]
    rw [h, hTT, smul_mulVec, dotProduct_smul, smul_eq_mul, Pm_apply]; ring
  have cont : ∀ e : Sym2 (Fin N), Continuous fun x => edgeForm H e x := fun e =>
    continuous_const.dotProduct continuous_id
  have edge_sum : ∀ f : Sym2 (Fin N) → ℝ, (∀ e, e ∉ H.edgeSet → f e = 0) → ∑ e ∈ H.edgeFinset, f e = ∑ e, f e :=
    fun f hf => sum_subset (subset_univ _) fun e _ he => hf e (by simpa using he)
  have Eu : Gexp (Qm H s) (uPoly H L) = L * (1 - 6 * L) / 24 * (3 / 4 * S1 H G) := by
    rw [Gexp_eq_std hTQ (uPoly H L) (by unfold uPoly edgeForm dotProduct; fun_prop)]
    simp only [uPoly, hform]
    rw [integral_const_mul, integral_finsetSum _ fun e _ => integrable_pow_std (a e) 4]
    congr 1
    rw [sum_congr rfl fun e _ => by rw [wick_four (a e), hdot],
      edge_sum _ (fun e he => by rw [Pm_zero he]; ring), S1, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  have Ev : Gexp (Qm H s) (fun x => vPoly H l L x ^ 2)
      = (L * (1 - 2 * l) / 6) ^ 2 * (9 / 8 * S2 H G + 6 / 8 * S3 H G) := by
    rw [Gexp_eq_std hTQ (fun x => vPoly H l L x ^ 2) (by unfold vPoly edgeForm dotProduct; fun_prop)]
    have expand : ∀ g : Fin N → ℝ, vPoly H l L (T *ᵥ g) ^ 2
        = (L * (1 - 2 * l) / 6) ^ 2 * ∑ e ∈ H.edgeFinset, ∑ f ∈ H.edgeFinset,
            (a e ⬝ᵥ g) ^ 3 * (a f ⬝ᵥ g) ^ 3 := by
      intro g
      simp only [vPoly, hform]
      rw [mul_pow, pow_two (∑ e ∈ H.edgeFinset, _), sum_mul_sum]
    simp_rw [expand]
    rw [integral_const_mul, integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ =>
      (wick_cube_cube (a e) (a f)).1]
    congr 1
    have inner : ∀ e, ∫ g, ∑ f ∈ H.edgeFinset, (a e ⬝ᵥ g) ^ 3 * (a f ⬝ᵥ g) ^ 3 ∂std (Fin N)
        = ∑ f, (9 / 8 * (Pm H G e e * Pm H G f f * Pm H G e f) + 6 / 8 * Pm H G e f ^ 3) := by
      intro e
      rw [integral_finsetSum _ fun f _ => (wick_cube_cube (a e) (a f)).1,
        sum_congr rfl fun f _ => by rw [(wick_cube_cube (a e) (a f)).2, hdot, hdot, hdot]]
      rw [edge_sum _ (fun f hf => by
        have h : Pm H G e f = 0 := by
          have hG2 : ∀ x y, Pm H G x y = 2 * (a x ⬝ᵥ a y) := fun x y => by rw [hdot]; ring
          rw [hG2, dotProduct_comm, ← hG2, Pm_zero hf]
        rw [Pm_zero hf f, h]; ring)]
      exact sum_congr rfl fun f _ => by ring
    rw [sum_congr rfl fun e _ => inner e, edge_sum _ (fun e he => sum_eq_zero fun f _ => by
      rw [Pm_zero he, Pm_zero he]; ring), S2, S3, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_add_distrib, mul_sum, mul_sum]
  have key : (1 - 2 * l) ^ 2 = 1 - 4 * L := by rw [hL]; ring
  unfold Xi
  rw [← hl, ← hL, Eu, Ev, ← key]
  have := L0.ne'
  field_simp
  ring

/-! ### Stirling and assembly -/

lemma log_W_eq (N s : ℕ) : Real.log (W N s) = N * (Real.log s.factorial - (s : ℝ) / 2 * Real.log s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [W]
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have f0 : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  rw [W, Real.log_pow, Real.log_div f0.ne' (Real.rpow_pos_of_pos s0 _).ne', Real.log_rpow s0]

lemma stirErr_close {n : ℕ} (hn : 0 < n) : |stirErr n - 1 / (12 * n)| ≤ 1 / (24 * (n : ℝ) ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a := stirErr_le hn
  have b := le_stirErr hn
  have d : 1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) + 1 / 2)) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have : 0 ≤ 1 / (24 * (n : ℝ) ^ 2) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma 4.1.** The main term of Isaev–McKay–Southwell–Zhukovskii is `B(s,d)` up to an explicit error. -/
theorem log_ismzMain_sub_log_Bf {d : ℕ} (hreg : H ∈ regs N s) (hN : 0 < N) (hs4 : 4 ≤ s) (hd1 : 1 ≤ d)
    (hds : d < s) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ s / 2) (hsp : SpecBound H ρ) :
    0 < ismzMain H s d ∧
    |Real.log (ismzMain H s d) - Real.log (Bf N s d)|
      ≤ N * (2 / N + 4 * ρ / s) ^ 2 / (8 * ((d : ℝ) / s * (1 - (d : ℝ) / s)) * s)
        + 3 * N / (4 * ((d : ℝ) / s * (1 - (d : ℝ) / s)) * (s : ℝ) ^ 2)
        + N * (2 / N + 4 * ρ / s) / (3 * ((d : ℝ) / s * (1 - (d : ℝ) / s)) * s)
        + ρ * N / (s : ℝ) ^ 2 + N / (8 * (min d (s - d) : ℕ) ^ 2) := by
  have deg : ∀ v, H.degree v = s := by
    intro v
    have h := mem_regs.1 hreg v
    rwa [Set.ncard_eq_toFinset_card', ← SimpleGraph.neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] at h
  have s4 : (4 : ℝ) ≤ s := by exact_mod_cast hs4
  have s0 : (0 : ℝ) < s := by linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have htr : (H.adjMatrix ℝ * H.adjMatrix ℝ).trace = s * N := by
    simp only [trace, diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, deg, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨U, μ, i0, h1, h2, hdec, hi0, hμ⟩ := exists_diag deg hN hsp (show ρ < s by linarith)
  obtain ⟨detpos, hdet⟩ := det_estimate deg hN (by omega) hsp hρ0 hρ h1 h2 hdec hi0 hμ htr
  have pos : ∀ i, 0 < (s : ℝ) + μ i := by
    intro i
    by_cases h : i = i0
    · rw [h, hi0]; linarith
    · have := (abs_le.1 (hμ i h)).1; linarith
  have hQ : Qm H s = cj U (fun i => s + μ i) := by
    rw [Qm, hdec, ← cj_one h2, cj_smul, cj_add]; simp
  set G := cj U (fun i => 1 / ((s : ℝ) + μ i)) with hGdef
  set T := cj U (fun i => 1 / Real.sqrt (2 * ((s : ℝ) + μ i))) with hTdef
  have hG : Gᵀ = G := cj_transpose _
  have hQG : Qm H s * G = 1 := by
    rw [hQ, hGdef, cj_mul h1, ← cj_one h2]
    congr 1; funext i
    have := (pos i).ne'
    field_simp
  have hGQ : G * Qm H s = 1 := mul_eq_one_comm.1 hQG
  have hsq : ∀ i, Real.sqrt (2 * ((s : ℝ) + μ i)) * Real.sqrt (2 * ((s : ℝ) + μ i)) = 2 * ((s : ℝ) + μ i) :=
    fun i => Real.mul_self_sqrt (by linarith [pos i])
  have hsq0 : ∀ i, Real.sqrt (2 * ((s : ℝ) + μ i)) ≠ 0 := fun i =>
    (Real.sqrt_pos.2 (by linarith [pos i])).ne'
  have hT : Tᵀ = T := cj_transpose _
  have hTQ : Tᵀ * ((2 : ℝ) • Qm H s) * T = 1 := by
    rw [hT, hQ, hTdef, cj_smul, cj_mul h1, cj_mul h1, ← cj_one h2]
    congr 1; funext i
    have h0 := hsq0 i
    field_simp
    rw [pow_two]; exact (hsq i).symm
  have hTT : T * T = (1 / 2 : ℝ) • G := by
    rw [hTdef, hGdef, cj_mul h1, cj_smul]
    congr 1; funext i
    rw [div_mul_div_comm, hsq, one_mul]
    have := (pos i).ne'
    field_simp
  have hXi := Xi_eq (H := H) hd1 hds hT hTQ hTT
  obtain ⟨b1, b2, b3⟩ := sums deg hN hs4 hsp hρ0 hρ hG hQG hGQ htr
  set l : ℝ := (d : ℝ) / s with hl
  set L : ℝ := l * (1 - l) with hL
  set m : ℝ := 2 / N + 4 * ρ / s with hm
  have m0 : 0 ≤ m := by positivity
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have l0 : 0 < l := div_pos d0 s0
  have l1 : l < 1 := by rw [hl, div_lt_one s0]; exact_mod_cast hds
  have l1' : 0 < 1 - l := by linarith
  have L0 : 0 < L := mul_pos l0 l1'
  have L4 : L ≤ 1 / 4 := by rw [hL]; nlinarith [sq_nonneg (l - 1 / 2)]
  -- the exponent
  have hXibound : |Xi H s d - -((1 + 2 * L) * N / (12 * L * s))|
      ≤ N * m ^ 2 / (8 * L * s) + 3 * N / (4 * L * (s : ℝ) ^ 2) + N * m / (3 * L * s) := by
    set x := S1 H G - 2 * N / s with hx
    set y := S2 H G - 2 * N / s with hy
    set z := S3 H G - N / s with hz
    have e : Xi H s d - -((1 + 2 * L) * N / (12 * L * s))
        = (1 - 6 * L) / (8 * L) * x - (1 - 4 * L) / (8 * L) * y - (1 - 4 * L) / (12 * L) * z := by
      have e1 : S1 H G = 2 * N / s + x := by rw [hx]; ring
      have e2 : S2 H G = 2 * N / s + y := by rw [hy]; ring
      have e3 : S3 H G = N / s + z := by rw [hz]; ring
      rw [hXi, e1, e2, e3]
      have := L0.ne'
      field_simp
      ring
    have c1 : |(1 - 6 * L) / (8 * L)| ≤ 1 / (8 * L) := by
      rw [abs_div, abs_of_pos (show 0 < 8 * L by positivity)]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    have c2 : |(1 - 4 * L) / (8 * L)| ≤ 1 / (8 * L) := by
      rw [abs_div, abs_of_pos (show 0 < 8 * L by positivity)]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    have c3 : |(1 - 4 * L) / (12 * L)| ≤ 1 / (12 * L) := by
      rw [abs_div, abs_of_pos (show 0 < 12 * L by positivity)]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    have t1 := mul_le_mul c1 b1 (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul c2 b2 (abs_nonneg _) (by positivity)
    have t3 := mul_le_mul c3 b3 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at t1 t2 t3
    rw [e]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq ?_))
    have := L0.ne'
    field_simp
    ring
  -- the logarithms
  have base0 : 0 < l ^ l * (1 - l) ^ (1 - l) := mul_pos (Real.rpow_pos_of_pos l0 _) (Real.rpow_pos_of_pos l1' _)
  have pi0 : 0 < 2 * π * L := by have := Real.pi_pos; positivity
  have den0 : 0 < (2 * π * L) ^ ((N : ℝ) / 2) * Real.sqrt (Qm H s).det :=
    mul_pos (Real.rpow_pos_of_pos pi0 _) (Real.sqrt_pos.2 detpos)
  have num0 : 0 < 2 * (l ^ l * (1 - l) ^ (1 - l)) ^ (-((s : ℝ) * N / 2)) :=
    mul_pos two_pos (Real.rpow_pos_of_pos base0 _)
  have Fpos : 0 < ismzMain H s d := by
    unfold ismzMain
    rw [← hl, ← hL]
    exact mul_pos (div_pos num0 den0) (Real.exp_pos _)
  refine ⟨Fpos, ?_⟩
  have logF : Real.log (ismzMain H s d) = Real.log 2
      - (s : ℝ) * N / 2 * (l * Real.log l + (1 - l) * Real.log (1 - l))
      - (N : ℝ) / 2 * Real.log (2 * π * L) - Real.log (Qm H s).det / 2 + Xi H s d := by
    unfold ismzMain
    rw [← hl, ← hL, Real.log_mul (div_pos num0 den0).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div num0.ne' den0.ne', Real.log_mul two_ne_zero (Real.rpow_pos_of_pos base0 _).ne',
      Real.log_mul (Real.rpow_pos_of_pos pi0 _).ne' (Real.sqrt_pos.2 detpos).ne', Real.log_rpow base0,
      Real.log_rpow pi0, Real.log_sqrt detpos.le,
      Real.log_mul (Real.rpow_pos_of_pos l0 _).ne' (Real.rpow_pos_of_pos l1' _).ne', Real.log_rpow l0,
      Real.log_rpow l1']
    ring
  have d' : 0 < s - d := by omega
  have logB : Real.log (Bf N s d) = Real.log 2 / 2 + 1 / 4
      - (s : ℝ) * N / 2 * (l * Real.log l + (1 - l) * Real.log (1 - l))
      - (N : ℝ) / 2 * Real.log (2 * π * L) - (N : ℝ) / 2 * Real.log s
      + N * (stirErr s - stirErr d - stirErr (s - d)) := by
    have b0 : (0 : ℝ) < (s - d : ℕ) := by exact_mod_cast d'
    have eb : ((s - d : ℕ) : ℝ) = s - d := by rw [Nat.cast_sub hds.le]
    have Wp : ∀ k, 0 < W N k := fun k => by
      unfold W
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have : (0 : ℝ) < k := by exact_mod_cast hk
      have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      positivity
    have cc0 : (0 : ℝ) < cc := by unfold cc; positivity
    have logcc : Real.log cc = Real.log 2 / 2 + 1 / 4 := by
      unfold cc
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_sqrt zero_le_two, Real.log_exp]
    have el : l = d / s := hl
    have e1l : 1 - l = (s - d : ℕ) / s := by rw [eb, el]; field_simp
    have logl : Real.log l = Real.log d - Real.log s := by rw [el, Real.log_div d0.ne' s0.ne']
    have log1l : Real.log (1 - l) = Real.log (s - d : ℕ) - Real.log s := by
      rw [e1l, Real.log_div b0.ne' s0.ne']
    have logpi : Real.log (2 * π * L) = Real.log 2 + Real.log π + Real.log l + Real.log (1 - l) := by
      rw [hL, Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero Real.pi_pos.ne',
        Real.log_mul l0.ne' l1'.ne']
      ring
    have lsq : Real.log (√π) = Real.log π / 2 := Real.log_sqrt Real.pi_pos.le
    have l2 : ∀ k : ℕ, 0 < k → Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k := fun k hk =>
      Real.log_mul two_ne_zero (by exact_mod_cast hk.ne')
    rw [Bf, Real.log_div (mul_pos cc0 (Wp s)).ne' (mul_pos (Wp d) (Wp _)).ne', Real.log_mul cc0.ne' (Wp s).ne',
      Real.log_mul (Wp d).ne' (Wp _).ne', logcc, log_W_eq, log_W_eq, log_W_eq,
      log_factorial_eq (show 0 < s by omega), log_factorial_eq (show 0 < d by omega), log_factorial_eq d',
      l2 s (by omega), l2 d (by omega), l2 _ d', logpi, logl, log1l, lsq, el, eb]
    field_simp
    ring
  -- Stirling's error terms
  set mn : ℕ := min d (s - d) with hmn
  have mn0 : 0 < mn := lt_min hd1 d'
  have mnR : (0 : ℝ) < mn := by exact_mod_cast mn0
  have close : ∀ k : ℕ, mn ≤ k → |stirErr k - 1 / (12 * k)| ≤ 1 / (24 * (mn : ℝ) ^ 2) := by
    intro k hk
    refine (stirErr_close (lt_of_lt_of_le mn0 hk)).trans ?_
    have : (mn : ℝ) ≤ k := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  set err : ℝ := (stirErr s - 1 / (12 * s)) - (stirErr d - 1 / (12 * d))
    - (stirErr (s - d) - 1 / (12 * (s - d : ℕ))) with herr
  have errb : |err| ≤ 1 / (8 * (mn : ℝ) ^ 2) := by
    have a := close s (le_trans (min_le_left _ _) hds.le)
    have b := close d (min_le_left _ _)
    have c := close (s - d) (min_le_right _ _)
    rw [herr]
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      ((add_le_add (add_le_add a b) c).trans (le_of_eq ?_))
    field_simp
    ring
  have main12 : stirErr s - stirErr d - stirErr (s - d) = (1 - 1 / L) / (12 * s) + err := by
    have eb : ((s - d : ℕ) : ℝ) = s - d := by rw [Nat.cast_sub hds.le]
    have sd : (s : ℝ) - d ≠ 0 := by
      rw [← eb]; exact_mod_cast d'.ne'
    have eL : L = d * (s - d) / s ^ 2 := by rw [hL, hl]; field_simp
    rw [herr, eb, eL]
    have := d0.ne'
    field_simp
    ring
  have total : Real.log (ismzMain H s d) - Real.log (Bf N s d)
      = (Xi H s d - -((1 + 2 * L) * N / (12 * L * s)))
        - (Real.log (Qm H s).det - (N * Real.log s + Real.log 2 - 1 / 2 - N / (2 * s))) / 2 - N * err := by
    rw [logF, logB, main12]
    have := L0.ne'
    field_simp
    ring
  have t2 : |(Real.log (Qm H s).det - (N * Real.log s + Real.log 2 - 1 / 2 - N / (2 * s))) / 2|
      ≤ ρ * N / (s : ℝ) ^ 2 := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    refine hdet.trans (le_of_eq ?_)
    ring
  have t3 : |(N : ℝ) * err| ≤ N / (8 * (mn : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_pos N0]
    refine (mul_le_mul_of_nonneg_left errb N0.le).trans (le_of_eq ?_)
    rw [mul_one_div]
  rw [total]
  refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  linarith

/-- **Lemma 4.1, asymptotic form**, for the hosts of spectral norm at most `√N log N`. -/
theorem ismzMain_div_Bf {ω : ℕ → ℝ} (hω : SlowFunction ω) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ ((s - d : ℕ) : ℝ) → d ≤ s →
      ∀ H ∈ regs N s, SpecBound H (specT N) → |ismzMain H s d / Bf N s d - 1| ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := by
  have e1 : ∀ᶠ N : ℕ in atTop, Real.log N ≤ 1 / 2 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with N hN h1
    rwa [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hN
  have e2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have e3 : ∀ᶠ N : ℕ in atTop, ω N ≤ Real.log N := by
    filter_upwards [hω.isLittleO.bound one_pos, e2] with N h h2
    rwa [one_mul, Real.norm_of_nonneg (zero_le_one.trans (hω.one_le N)), Real.norm_of_nonneg (by linarith)] at h
  refine eventually_atTop.1 ?_
  filter_upwards [e1, e2, e3, eventually_ge_atTop 4096] with N hsmall l2 hw hN
  intro s d hd hsd hds H hH hsp
  set L := Real.log N with hL
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have L0 : 0 < L := by linarith
  have w1 := hω.one_le N
  set x := (N : ℝ) ^ ((1 : ℝ) / 20) with hx
  have x0 : 0 ≤ x := Real.rpow_nonneg N0.le _
  have hx5 : x ^ 5 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hx, ← Real.rpow_mul_natCast N0.le]; norm_num
  set q := (N : ℝ) ^ ((1 : ℝ) / 4) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos N0 _
  have L5 : 32 * L ^ 5 ≤ q := by
    have h := pow_le_pow_left₀ L0.le hsmall 5
    rw [mul_pow, hx5] at h
    linarith
  set r := Real.sqrt N with hr
  have rr : r * r = N := Real.mul_self_sqrt N0.le
  have r0 : 0 < r := Real.sqrt_pos.2 N0
  have rq : r = q * q := by
    rw [hr, hq, Real.sqrt_eq_rpow, ← Real.rpow_add N0]; norm_num
  have L1 : 1 ≤ L := by linarith
  have L2r : L ^ 2 ≤ r := by
    have h1 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ L1 (by norm_num)
    have q1 : 1 ≤ q := Real.one_le_rpow N1 (by norm_num)
    have h2 : q ≤ q * q := le_mul_of_one_le_left q0.le q1
    have := pow_nonneg L0.le 5
    rw [rq]; linarith
  have hdL : (N : ℝ) / L ≤ d := le_trans (div_le_div_of_nonneg_left N0.le (by linarith) hw) hd
  have hsdL : (N : ℝ) / L ≤ ((s - d : ℕ) : ℝ) := le_trans (div_le_div_of_nonneg_left N0.le (by linarith) hw) hsd
  set b : ℝ := ((s - d : ℕ) : ℝ) with hb
  have NL : (0 : ℝ) < N / L := div_pos N0 L0
  have d0 : (0 : ℝ) < d := lt_of_lt_of_le NL hdL
  have b0 : 0 < b := lt_of_lt_of_le NL hsdL
  have hd1 : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast d0
    omega
  have hds' : d < s := by
    have : 0 < s - d := by rw [hb] at b0; exact_mod_cast b0
    omega
  have sdb : (s : ℝ) = d + b := by rw [hb, Nat.cast_sub hds]; ring
  have s0 : (0 : ℝ) < s := by linarith
  have sL : 2 * ((N : ℝ) / L) ≤ s := by linarith
  have NLr : r ≤ N / L := by
    rw [le_div_iff₀ L0]
    have h1 : L ≤ r := le_trans (le_self_pow₀ L1 two_ne_zero) L2r
    have := mul_le_mul_of_nonneg_left h1 r0.le
    linarith
  have r64 : 64 ≤ r := by
    rw [hr]; refine Real.le_sqrt_of_sq_le ?_
    have : (4096 : ℝ) ≤ N := by exact_mod_cast hN
    norm_num; linarith
  have hs4 : 4 ≤ s := by
    have : (4 : ℝ) ≤ s := by linarith
    exact_mod_cast this
  set ρ := specT N with hρ
  have eρ : ρ = r * L := rfl
  have ρ0 : 0 ≤ ρ := by rw [eρ]; positivity
  have ρs : ρ ≤ s / 2 := by
    have h : r * L ≤ N / L := by
      rw [le_div_iff₀ L0]
      have := mul_le_mul_of_nonneg_left L2r r0.le
      linarith
    rw [eρ]; linarith
  obtain ⟨Fpos, main⟩ := log_ismzMain_sub_log_Bf (H := H) (ρ := ρ) (d := d) hH (by omega) hs4 hd1 hds' ρ0 ρs hsp
  set Λ : ℝ := (d : ℝ) / s * (1 - (d : ℝ) / s) with hΛ
  have Λs : Λ * s = d * b / s := by
    rw [hΛ, sdb]; rw [sdb] at s0; field_simp; ring
  have Λs0 : (N : ℝ) / (2 * L) ≤ Λ * s := by
    have e : (N : ℝ) / (2 * L) = (N / L) / 2 := by ring
    rw [e, Λs, le_div_iff₀ s0, sdb]
    -- `d b / (d + b) ≥ min d b / 2`
    rcases le_total (d : ℝ) b with h | h
    · have := mul_le_mul_of_nonneg_right hdL (show (0 : ℝ) ≤ (d + b) / 2 by linarith)
      have := mul_le_mul_of_nonneg_left (show ((d : ℝ) + b) / 2 ≤ b by linarith) d0.le
      linarith
    · have := mul_le_mul_of_nonneg_right hsdL (show (0 : ℝ) ≤ (d + b) / 2 by linarith)
      have := mul_le_mul_of_nonneg_left (show ((d : ℝ) + b) / 2 ≤ d by linarith) b0.le
      linarith
  have Λs1 : 1 / (Λ * s) ≤ 2 * L / N := by
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < N / (2 * L) by positivity) Λs0
    rwa [one_div_div] at h
  have Λpos : 0 < Λ * s := lt_of_lt_of_le (by positivity) Λs0
  set m : ℝ := 2 / N + 4 * ρ / s with hm
  have m0 : 0 ≤ m := by positivity
  have mle : m ≤ 3 * L ^ 2 / r := by
    have h1 : 4 * ρ / s ≤ 2 * L ^ 2 / r := by
      rw [div_le_div_iff₀ s0 r0, eρ]
      have h := mul_le_mul_of_nonneg_left sL (show (0 : ℝ) ≤ 2 * L ^ 2 by positivity)
      have e : 2 * L ^ 2 * (2 * ((N : ℝ) / L)) = 4 * L * N := by field_simp; ring
      have e' : 4 * (r * L) * r = 4 * L * N := by rw [← rr]; ring
      linarith
    have h2 : 2 / (N : ℝ) ≤ L ^ 2 / r := by
      rw [div_le_div_iff₀ N0 r0]
      have h1 : 2 ≤ L ^ 2 * r := by
        have a : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ L1
        have b := mul_le_mul_of_nonneg_right a r0.le
        linarith
      have := mul_le_mul_of_nonneg_right h1 r0.le
      rw [mul_assoc, rr] at this
      exact this
    rw [hm, show 3 * L ^ 2 / r = 2 * L ^ 2 / r + L ^ 2 / r by ring]
    linarith
  have sinv : 1 / (s : ℝ) ≤ L / (2 * N) := by
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 2 * (N / L) by positivity) sL
    have e : 1 / (2 * ((N : ℝ) / L)) = L / (2 * N) := by field_simp
    linarith
  have Lr : L ^ 5 / (N : ℝ) ≤ L ^ 5 / r := by
    have : r ≤ N := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ r by linarith) r0.le
      linarith
    exact div_le_div_of_nonneg_left (by positivity) r0 this
  have powN : ∀ k : ℕ, k ≤ 5 → L ^ k / (N : ℝ) ≤ L ^ 5 / r := fun k hk =>
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ L1 hk) N0.le) Lr
  have powr : ∀ k : ℕ, k ≤ 5 → L ^ k / r ≤ L ^ 5 / r := fun k hk =>
    div_le_div_of_nonneg_right (pow_le_pow_right₀ L1 hk) r0.le
  have T1 : N * m ^ 2 / (8 * Λ * s) ≤ 3 * (L ^ 5 / r) := by
    have e : (N : ℝ) * m ^ 2 / (8 * Λ * s) = N * m ^ 2 / 8 * (1 / (Λ * s)) := by
      rw [mul_one_div, div_div, mul_assoc]
    have h := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ m0 mle 2) N0.le) (show (0 : ℝ) ≤ 8 by norm_num)) Λs1 (by positivity) (by positivity)
    have e' : (N : ℝ) * (3 * L ^ 2 / r) ^ 2 / 8 * (2 * L / N) = 9 / 4 * (L ^ 5 / N) := by
      rw [div_pow, show r ^ 2 = (N : ℝ) by rw [pow_two]; exact rr]
      field_simp
      ring
    have := powN 5 le_rfl
    have : 0 ≤ L ^ 5 / r := by positivity
    linarith
  have T2 : 3 * N / (4 * Λ * (s : ℝ) ^ 2) ≤ L ^ 5 / r := by
    have e : 3 * (N : ℝ) / (4 * Λ * (s : ℝ) ^ 2) = 3 * N / 4 * (1 / (Λ * s)) * (1 / s) := by
      have := Λpos.ne'
      have Λ0 : Λ ≠ 0 := left_ne_zero_of_mul this
      field_simp
    have h := mul_le_mul (mul_le_mul_of_nonneg_left Λs1 (show (0 : ℝ) ≤ 3 * N / 4 by positivity)) sinv
      (by positivity) (by positivity)
    have e' : 3 * (N : ℝ) / 4 * (2 * L / N) * (L / (2 * N)) = 3 / 4 * (L ^ 2 / N) := by
      field_simp
    have := powN 2 (by norm_num)
    have : 0 ≤ L ^ 5 / r := by positivity
    linarith
  have T3 : N * m / (3 * Λ * s) ≤ 2 * (L ^ 5 / r) := by
    have e : (N : ℝ) * m / (3 * Λ * s) = N * m / 3 * (1 / (Λ * s)) := by
      rw [mul_one_div, div_div, mul_assoc]
    have h := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mle N0.le)
      (show (0 : ℝ) ≤ 3 by norm_num)) Λs1 (by positivity) (by positivity)
    have e' : (N : ℝ) * (3 * L ^ 2 / r) / 3 * (2 * L / N) = 2 * (L ^ 3 / r) := by
      field_simp
    have := powr 3 (by norm_num)
    linarith
  have T4 : ρ * N / (s : ℝ) ^ 2 ≤ L ^ 5 / r := by
    have e : ρ * N / (s : ℝ) ^ 2 = ρ * N * (1 / s) ^ 2 := by ring
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sinv 2)
      (show (0 : ℝ) ≤ ρ * N by positivity)
    have e' : ρ * N * (L / (2 * N)) ^ 2 = 1 / 4 * (L ^ 3 / r) := by
      rw [eρ]
      have r1 := r0.ne'
      rw [← rr]
      field_simp
      ring
    have := powr 3 (by norm_num)
    have : 0 ≤ L ^ 5 / r := by positivity
    linarith
  have T5 : (N : ℝ) / (8 * (min d (s - d) : ℕ) ^ 2) ≤ L ^ 5 / r := by
    have hmin : (N : ℝ) / L ≤ ((min d (s - d) : ℕ) : ℝ) := by
      rw [Nat.cast_min]; exact le_min hdL hsdL
    have h : (N : ℝ) / (8 * (min d (s - d) : ℕ) ^ 2) ≤ N / (8 * (N / L) ^ 2) := by
      exact div_le_div_of_nonneg_left N0.le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ NL.le hmin 2) (by norm_num))
    have e' : (N : ℝ) / (8 * (N / L) ^ 2) = 1 / 8 * (L ^ 2 / N) := by
      field_simp
    have := powN 2 (by norm_num)
    have : 0 ≤ L ^ 5 / r := by positivity
    linarith
  have bound : |Real.log (ismzMain H s d) - Real.log (Bf N s d)| ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) / 2 := by
    have h8 : 8 * (L ^ 5 / r) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) / 2 := by
      rw [Real.rpow_neg N0.le, ← hq, rq]
      have h : 8 * (L ^ 5 / (q * q)) ≤ 8 * ((q / 32) / (q * q)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by norm_num)
      have e : 8 * ((q / 32) / (q * q)) = q⁻¹ / 4 := by field_simp; ring
      have : (0 : ℝ) ≤ q⁻¹ := by positivity
      linarith
    have : 0 ≤ L ^ 5 / r := by positivity
    linarith
  have Bpos : 0 < Bf N s d := by
    have Wp : ∀ k, 0 < W N k := fun k => by
      unfold W
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have : (0 : ℝ) < k := by exact_mod_cast hk
      have : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      positivity
    unfold Bf
    exact div_pos (mul_pos (by unfold cc; positivity) (Wp _)) (mul_pos (Wp _) (Wp _))
  have e : ismzMain H s d / Bf N s d = Real.exp (Real.log (ismzMain H s d) - Real.log (Bf N s d)) := by
    rw [Real.exp_sub, Real.exp_log Fpos, Real.exp_log Bpos]
  have small : (N : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos N1 (by norm_num)
  rw [e]
  refine (Real.abs_exp_sub_one_le (by linarith)).trans ?_
  linarith

end

end LargeDegrees.Constants
