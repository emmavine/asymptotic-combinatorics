module

public import BoundedDegree.Local.Polymers.Clusters
public import BoundedDegree.Local.Polymers.Vertex
public import BoundedDegree.Local.Assembly

@[expose] public section

/-!
# `PolymerStep` (§ 7 of the article)
-/

namespace BoundedDegree.Local.Polymers

open Finset Complex MeasureTheory ProbabilityTheory BoundedDegree.Local Filter Matrix
open scoped Real Classical Topology

noncomputable section

/-! ## Holomorphy under the integral -/

lemma differentiableOn_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) {F : ℂ → α → ℂ} {R : ℝ}
    (g : α → ℝ) (hg : Integrable g μ) (hm : ∀ t ∈ Metric.ball (0:ℂ) R, AEStronglyMeasurable (F t) μ)
    (hd : ∀ x, DifferentiableOn ℂ (fun t => F t x) (Metric.ball 0 R))
    (hb : ∀ t ∈ Metric.ball (0:ℂ) R, ∀ x, ‖F t x‖ ≤ g x) :
    DifferentiableOn ℂ (fun t => ∫ x, F t x ∂μ) (Metric.ball 0 R) := by
  intro t0 ht0
  set r := (R - ‖t0‖) / 4 with hr
  have h0 : ‖t0‖ < R := by simpa using ht0
  have r0 : 0 < r := by rw [hr]; linarith
  have sub : ∀ t ∈ Metric.ball t0 r, Metric.closedBall t r ⊆ Metric.ball (0:ℂ) R := by
    intro t ht s hs
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have h1 := norm_le_norm_add_norm_sub' s t
    have h2 := norm_le_norm_add_norm_sub' t t0
    rw [hr] at ht hs
    linarith
  have hda : ∀ x, ∀ t ∈ Metric.ball t0 r, DifferentiableAt ℂ (fun t => F t x) t := by
    intro x t ht
    exact (hd x).differentiableAt (Metric.isOpen_ball.mem_nhds (sub t ht (Metric.mem_closedBall_self r0.le)))
  have bd : ∀ x, ∀ t ∈ Metric.ball t0 r, ‖deriv (fun t => F t x) t‖ ≤ g x / r := by
    intro x t ht
    refine norm_deriv_le_of_forall_mem_sphere_norm_le r0 ?_ fun s hs =>
      hb s (sub t ht (Metric.sphere_subset_closedBall hs)) x
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ r0.ne']
    exact (hd x).mono (sub t ht)
  have t0m : t0 ∈ Metric.ball t0 r := Metric.mem_ball_self r0
  have md : AEStronglyMeasurable (fun x => deriv (fun t => F t x) t0) μ := by
    set h : ℕ → ℂ := fun n => ((r / (n + 2) : ℝ) : ℂ) with hh
    have hpos : ∀ n : ℕ, 0 < r / (n + 2) := fun n => div_pos r0 (by positivity)
    have hmem : ∀ n, t0 + h n ∈ Metric.ball (0:ℂ) R := by
      intro n
      refine sub t0 t0m ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hh, Complex.norm_real,
        Real.norm_of_nonneg (hpos n).le]
      exact div_le_self r0.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hlim : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => r / (n + 2)) atTop (𝓝 0) :=
          Tendsto.div_atTop tendsto_const_nhds
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        rw [hh, ← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto _).comp this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hh, Complex.ofReal_eq_zero]
        exact (hpos n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (h n)⁻¹ • (F (t0 + h n) x - F t0 x))
      (fun n => ((hm _ (hmem n)).sub (hm _ ht0)).const_smul ((h n)⁻¹)) (Eventually.of_forall fun x => ?_)
    exact (hda x t0 t0m).hasDerivAt.tendsto_slope_zero.comp hlim
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun t x => deriv (fun t => F t x) t) (x₀ := t0) (s := Metric.ball t0 r) (bound := fun x => g x / r)
    (Metric.ball_mem_nhds _ r0)
    (by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht0] with t ht using hm t ht)
    (hg.mono' (hm t0 ht0) (Eventually.of_forall (hb t0 ht0))) md
    (Eventually.of_forall fun x t ht => bd x t ht) (hg.div_const _)
    (Eventually.of_forall fun x t ht => (hda x t ht).hasDerivAt)
  exact this.2.differentiableAt.differentiableWithinAt

/-! ## The matrix `B = A/j - 11ᵀ/N` -/

variable {N : ℕ} (G : SimpleGraph (Fin N)) (j a : ℕ)

def Bm : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => G.adjMatrix ℝ u v / j - 1 / N

lemma Bm_herm : (Bm G j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v => ?_
  simp only [Bm, Matrix.of_apply, star_trivial, SimpleGraph.adjMatrix_apply, G.adj_comm u v]

def bb : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) := (Bm_herm G j).eigenvectorBasis
def muu : Fin N → ℝ := (Bm_herm G j).eigenvalues

lemma Bm_eig (k u : Fin N) : ∑ v, Bm G j u v * bb G j k v = muu G j k * bb G j k u := by
  have := congrFun ((Bm_herm G j).mulVec_eigenvectorBasis k) u
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, bb, muu] using this

lemma completeness (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (u v : Fin N) :
    ∑ k, b k u * b k v = if u = v then 1 else 0 := by
  set M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k u => b k u with hM
  have h : M * Mᵀ = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, Matrix.of_apply, Matrix.one_apply]
    exact ortho b k l
  have h' : Mᵀ * M = 1 := mul_eq_one_comm.1 h
  have := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A u v) h'
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, hM, Matrix.of_apply, Matrix.one_apply] using this

/-- `∑ μ_kⁿ b_k b_kᵀ`. -/
def Pw (n : ℕ) (u v : Fin N) : ℝ := ∑ k, muu G j k ^ n * bb G j k u * bb G j k v

lemma Bm_spec (u v : Fin N) : Bm G j u v = ∑ k, muu G j k * bb G j k u * bb G j k v := by
  have : ∑ k, muu G j k * bb G j k u * bb G j k v = ∑ w, Bm G j u w * ∑ k, bb G j k w * bb G j k v := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← Bm_eig, sum_mul]
    exact sum_congr rfl fun w _ => by ring
  rw [this]
  simp only [completeness, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

lemma Pw_succ (n : ℕ) (u v : Fin N) : Pw G j (n + 1) u v = ∑ w, Bm G j u w * Pw G j n w v := by
  unfold Pw
  have : ∀ w, Bm G j u w * ∑ k, muu G j k ^ n * bb G j k w * bb G j k v
      = ∑ k, muu G j k ^ n * bb G j k v * (Bm G j u w * bb G j k w) := by
    intro w
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, Bm_eig, pow_succ]
  ring

lemma parseval_row (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (c : Fin N → ℂ) :
    ∑ u, ‖∑ k, (b k u : ℂ) * c k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := by
  have key : ∑ u, (∑ k, (b k u : ℂ) * c k) * (starRingEnd ℂ) (∑ k, (b k u : ℂ) * c k)
      = ∑ k, c k * (starRingEnd ℂ) (c k) := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    have : ∀ l, ∑ u, (b k u : ℂ) * c k * ((b l u : ℂ) * (starRingEnd ℂ) (c l))
        = (if k = l then 1 else 0) * (c k * (starRingEnd ℂ) (c l)) := by
      intro l
      have o : ∑ u, (b k u : ℂ) * (b l u : ℂ) = if k = l then 1 else 0 := by
        have := congrArg (fun r : ℝ => (r : ℂ)) (ortho b k l)
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
          Complex.ofReal_zero] using this
      rw [← o, sum_mul]
      exact sum_congr rfl fun u _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  simp only [Complex.mul_conj'] at key
  exact_mod_cast key

lemma parseval_col (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (x : Fin N → ℂ) :
    ∑ k, ‖∑ u, (b k u : ℂ) * x u‖ ^ 2 = ∑ u, ‖x u‖ ^ 2 := by
  rw [← parseval_row b fun k => ∑ u, (b k u : ℂ) * x u]
  refine sum_congr rfl fun u _ => ?_
  congr 2
  have : ∀ v, ∑ k, (b k u : ℂ) * ((b k v : ℂ) * x v) = (if u = v then 1 else 0) * x v := by
    intro v
    have o : ∑ k, (b k u : ℂ) * (b k v : ℂ) = if u = v then 1 else 0 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (completeness b u v)
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero] using this
    rw [← o, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  simp only [mul_sum]
  rw [sum_comm]
  simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

lemma op_spec (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (l : Fin N → ℂ) {δ : ℝ}
    (hl : ∀ k, ‖l k‖ ≤ δ) : Op δ (specMat b l) := by
  intro x
  have e : ∀ u, ∑ v, specMat b l u v * x v = ∑ k, (b k u : ℂ) * (l k * ∑ v, (b k v : ℂ) * x v) := by
    intro u
    simp only [specMat, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun v _ => by ring
  simp only [e]
  rw [parseval_row, ← parseval_col b x, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hl k) 2) (sq_nonneg _)

variable {G j}

lemma muu_le (hn : SmallNorm j rho0 G univ) (k : Fin N) : |muu G j k| ≤ (j:ℝ) ^ (-rho0) := by
  have h := hn (fun u => bb G j k u) (fun u => bb G j k u)
  have n1 : ∑ u, bb G j k u ^ 2 = 1 := by
    have := ortho (bb G j) k k
    simpa only [sq, if_true] using this
  have e : ∑ u, ∑ v, bb G j k u * (G.adjMatrix ℝ u v / j - 1 / N) * bb G j k v = muu G j k := by
    have : ∀ u, ∑ v, bb G j k u * (G.adjMatrix ℝ u v / j - 1 / N) * bb G j k v
        = bb G j k u * (muu G j k * bb G j k u) := by
      intro u
      rw [← Bm_eig, mul_sum]
      exact sum_congr rfl fun v _ => by simp only [Bm, Matrix.of_apply]; ring
    simp only [this]
    have : ∀ u, bb G j k u * (muu G j k * bb G j k u) = muu G j k * bb G j k u ^ 2 := fun u => by ring
    simp only [this, ← mul_sum, n1, mul_one]
  rw [e, n1, Real.sqrt_one, mul_one, mul_one] at h
  exact h

lemma adj_row (hG : IsRegular G j) (u : Fin N) : ∑ v, G.adjMatrix ℝ u v = j := by
  have h : G.degree u = j := by
    have := hG u
    simpa [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using this
  simp only [SimpleGraph.adjMatrix_apply, sum_boole]
  rw [← h, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

lemma Bm_abs_row (hG : IsRegular G j) (hj : 0 < j) (hN : 0 < N) (u : Fin N) : ∑ v, |Bm G j u v| ≤ 2 := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have : ∀ v, |Bm G j u v| ≤ G.adjMatrix ℝ u v / j + 1 / N := by
    intro v
    have a0 : 0 ≤ G.adjMatrix ℝ u v / j := by
      refine div_nonneg ?_ hj'.le
      rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    have b0 : (0:ℝ) ≤ 1 / N := by positivity
    rw [Bm, Matrix.of_apply, abs_le]
    constructor <;> linarith
  refine (sum_le_sum fun v _ => this v).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_div, adj_row hG, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma Pw_row (hG : IsRegular G j) (hj : 0 < j) (hN : 0 < N) (n : ℕ) (u : Fin N) :
    ∑ v, |Pw G j (n + 1) u v| ≤ 2 ^ (n + 1) := by
  induction n generalizing u with
  | zero =>
    have : ∀ v, Pw G j 1 u v = Bm G j u v := fun v => by
      rw [Bm_spec]; simp only [Pw, pow_one]
    simp only [zero_add, this, pow_one]
    exact Bm_abs_row hG hj hN u
  | succ n ih =>
    have : ∀ v, |Pw G j (n + 2) u v| ≤ ∑ w, |Bm G j u w| * |Pw G j (n + 1) w v| := by
      intro v
      rw [Pw_succ]
      exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun w _ => abs_mul _ _))
    refine (sum_le_sum fun v _ => this v).trans ?_
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (abs_nonneg _)).trans ?_
    rw [← sum_mul, pow_succ' 2 (n + 1)]
    exact mul_le_mul_of_nonneg_right (Bm_abs_row hG hj hN u) (by positivity)

/-! ## The system at `t` -/

variable (G j)

def lamt (x : ℝ) (t : ℂ) (k : Fin N) : ℂ := t * muu G j k / (1 - t * VV j a x * muu G j k)

def Sm (x : ℝ) (t : ℂ) : Fin N → Fin N → ℂ := specMat (bb G j) (lamt G j a x t)

def yy (t : ℂ) (e : Sym2 (Fin N)) (φ : Fin N → ℝ) : ℂ := t * edgeW (fun v => Xi j a (φ v)) e / j

def Rf (t : ℂ) (e : Sym2 (Fin N)) (φ : Fin N → ℝ) : ℂ :=
  if e ∈ G.edgeFinset then (1 + yy j a t e φ) * cexp (-(yy j a t e φ)) - 1 else 0

lemma edgeW_mk (z : Fin N → ℂ) {u v : Fin N} (h : u ≠ v) : edgeW z s(u, v) = z u * z v := by
  unfold edgeW
  have : ∀ w, (if w ∈ s(u, v) then z w else 1) = (if w = u then z w else 1) * (if w = v then z w else 1) := by
    intro w
    by_cases a : w = u
    · subst a; simp [h]
    by_cases b : w = v
    · subst b; simp [a]
    simp [a, b]
  simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

lemma Rf_dep (t : ℂ) (e : Sym2 (Fin N)) (φ φ' : Fin N → ℝ) (h : ∀ v ∈ e, φ v = φ' v) :
    Rf G j a t e φ = Rf G j a t e φ' := by
  have e1 : edgeW (fun v => Xi j a (φ v)) e = edgeW (fun v => Xi j a (φ' v)) e := by
    refine prod_congr rfl fun v _ => ?_
    by_cases m : v ∈ e
    · simp only [if_pos m, h v m]
    · simp only [if_neg m]
  simp only [Rf, yy, e1]

lemma Rf_le {Δ x} (h : Loc0 Δ j a x) {t : ℂ} {T : ℝ} (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j)
    (e : Sym2 (Fin N)) (φ : Fin N → ℝ) : ‖Rf G j a t e φ‖ ≤ 3 * (T * R0 Δ ^ 2 / j) ^ 2 := by
  have T0 : 0 ≤ T := le_trans (norm_nonneg _) ht
  have hj : (0:ℝ) < j := by exact_mod_cast j_pos h
  unfold Rf
  split_ifs with he
  swap
  · rw [norm_zero]; positivity
  have hy : ‖yy j a t e φ‖ ≤ T * R0 Δ ^ 2 / j := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      unfold yy
      rw [edgeW_mk _ he.ne, norm_div, Complex.norm_natCast, norm_mul, norm_mul, sq]
      refine div_le_div_of_nonneg_right ?_ hj.le
      exact mul_le_mul ht (mul_le_mul (Xi_le h _) (Xi_le h _) (norm_nonneg _) (R0_nonneg Δ))
        (by positivity) T0
  set y := yy j a t e φ with hyy
  set b := T * R0 Δ ^ 2 / j with hb
  have b1 : b ≤ 1 := by rw [hb, div_le_one hj]; exact hT
  have y1 : ‖y‖ ≤ 1 := hy.trans b1
  have e1 : (1 + y) * cexp (-y) - 1 = (1 + y) * (cexp (-y) - 1 - (-y)) - y ^ 2 := by ring
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := -y) (by rwa [norm_neg])
  rw [norm_neg] at h1
  have h2 : ‖1 + y‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow]
  have h3 := mul_le_mul h2 h1 (norm_nonneg _) zero_le_two
  have h4 := pow_le_pow_left₀ (norm_nonneg y) hy 2
  nlinarith

lemma meas_Rf {Δ x} (h : Loc0 Δ j a x) (t : ℂ) (e : Sym2 (Fin N)) : Continuous (Rf G j a t e) := by
  have c : Continuous fun φ : Fin N → ℝ => yy j a t e φ := by
    unfold yy edgeW
    refine (continuous_const.mul (continuous_finsetProd _ fun v _ => ?_)).div_const _
    split_ifs
    · exact (cont_Xi h).comp (continuous_apply v)
    · exact continuous_const
  unfold Rf
  split_ifs
  · fun_prop
  · exact continuous_const

/-- The data of the cluster expansion at `t`. -/
def Dt {Δ x} (h : Loc0 Δ j a x) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j) :
    Sys (Fin N) (ℝ × ℝ) where
  μ := arc.prod γ
  ρ s := rho j a x s.1
  ζ s := zet j a x s.1 s.2
  R e y := Rf G j a t e fun v => (y v).1
  G := G
  α := 3 * (T * R0 Δ ^ 2 / j) ^ 2
  κ := kap Δ
  mρ := ((cont_rho h).comp continuous_fst).measurable
  mζ := by
    refine Continuous.measurable ?_
    have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
    unfold zet
    exact this.add (by fun_prop)
  mR e := ((meas_Rf G j a h t e).comp (by fun_prop)).measurable
  hR e y := Rf_le G j a h ht hT e _
  hα := by positivity
  hκ := kap_pos Δ
  int := by
    have C10 : 0 ≤ C1 Δ := le_trans zero_le_one (C1_ge Δ)
    have K00 : 0 ≤ K0 Δ := le_trans zero_le_one (K0_ge Δ)
    have cz : Continuous fun s : ℝ × ℝ => zet j a x s.1 s.2 := by
      have := (cont_eta h).comp (continuous_fst (X := ℝ) (Y := ℝ))
      unfold zet
      exact this.add (by fun_prop)
    have i8 := (int_exp_sq (c := 1 / 4) le_rfl).1
    have g := (integrable_const (P1 Δ / (2 * π) * Real.exp (kap Δ * (2 * C1 Δ ^ 2))) (μ := arc)).mul_prod i8
    refine g.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun s => ?_)
    · exact ((cont_rho h).comp continuous_fst).norm.mul
        (Real.continuous_exp.comp (continuous_const.mul (cz.norm.pow 2)))
    rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    refine mul_le_mul (rho_le h _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (div_nonneg (P1_pos Δ).le (by positivity))
    have z := zet_le h s.1 s.2
    have z2 := pow_le_pow_left₀ (norm_nonneg _) z 2
    have z3 : ‖zet j a x s.1 s.2‖ ^ 2 ≤ 2 * C1 Δ ^ 2 + 2 * K0 Δ ^ 2 * s.2 ^ 2 := by
      nlinarith [sq_nonneg (C1 Δ - K0 Δ * |s.2|), sq_abs s.2]
    have k0 := (kap_pos Δ).le
    have k8 : kap Δ * (2 * K0 Δ ^ 2) ≤ 1 / 4 := by
      unfold kap
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (K0 Δ)]
    have := mul_le_mul_of_nonneg_left z3 k0
    have := mul_le_mul_of_nonneg_right k8 (sq_nonneg s.2)
    nlinarith
  one := by
    have e := integral_fun_fst (μ := arc) (ν := γ) (rho j a x)
    rw [e, int_rho h]
    simp

/-- `T` on all vertices: the partition function on `A`, as a function of `t`. -/
def Zf (x : ℝ) (t : ℂ) (A : Finset (Fin N)) : ℂ :=
  ∫ y : Fin N → ℝ × ℝ, (∏ v, rho j a x (y v).1)
    * cexp ((1 / 2) * ∑ u ∈ A, ∑ v ∈ A, Sm G j a x t u v * zet j a x (y u).1 (y u).2 * zet j a x (y v).1 (y v).2)
    * ∏ e ∈ G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ A), (1 + Rf G j a t e fun v => (y v).1)
    ∂(Measure.pi fun _ => arc.prod γ)

lemma Zf_eq {Δ x} (h : Loc0 Δ j a x) (t : ℂ) (T : ℝ) (ht : ‖t‖ ≤ T) (hT : T * R0 Δ ^ 2 ≤ j)
    (A : Finset (Fin N)) : (Dt G j a h t T ht hT).Z (Sm G j a x t) A = Zf G j a x t A := by
  unfold Sys.Z Sys.T Zf
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Sys.f, Dt, Sys.E, Pi.zero_apply, pow_zero, prod_const_one, mul_one, prod_empty, Pi.one_apply,
    Complex.ofReal_one, one_mul]
  congr!

end

end BoundedDegree.Local.Polymers
