module

public import BoundedDegree.Local.Core.Price.Log.Complex

@[expose] public section

/-!
# The resolvent `Σ_t = t B (1 - t V B)⁻¹` and the Gaussian identity
-/

namespace BoundedDegree.Local.Core.PLog

open Finset Complex MeasureTheory ProbabilityTheory Matrix Polynomial
open BoundedDegree.Local.Polymers (γ int_exp_sq Op differentiableOn_integral)
open scoped Real Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Op` for matrices. -/
abbrev OpM (a : ℝ) (A : Matrix V V ℂ) : Prop := Op a fun u v => A u v

lemma opM_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Matrix V V ℂ} (hA : OpM a A) (hB : OpM b B) :
    OpM (a * b) (A * B) := by
  unfold OpM at *
  rw [op_iff (mul_nonneg ha hb)]
  intro x
  have e : vecOf (fun u v => (A * B) u v) x = vecOf (fun u v => A u v) (B *ᵥ x) := by
    have h : (A * B) *ᵥ x = A *ᵥ (B *ᵥ x) := (mulVec_mulVec _ _ _).symm
    ext u
    exact congrFun h u
  rw [e, mul_assoc]
  refine ((op_iff ha _).1 hA _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  exact (op_iff hb _).1 hB x

lemma opM_diag {a : ℝ} (ha : 0 ≤ a) {d : V → ℂ} (hd : ∀ v, ‖d v‖ ≤ a) : OpM a (diagonal d) := by
  intro x
  have e : ∀ u, ∑ v, diagonal d u v * x v = d u * x u := fun u => mulVec_diagonal d x u
  simp only [e, norm_mul, mul_pow]
  rw [mul_sum]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hd u) 2) (sq_nonneg _)

lemma opM_one : OpM 1 (1 : Matrix V V ℂ) := by
  rw [← diagonal_one]
  exact opM_diag zero_le_one fun v => by simp

lemma opM_pow {a : ℝ} (ha : 0 ≤ a) {A : Matrix V V ℂ} (hA : OpM a A) (n : ℕ) : OpM (a ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using opM_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact opM_mul (pow_nonneg ha n) ha ih hA

lemma opM_entry {a : ℝ} (ha : 0 ≤ a) {A : Matrix V V ℂ} (hA : OpM a A) (u v : V) : ‖A u v‖ ≤ a := by
  have h := hA (Pi.single v 1)
  have e : ∀ w, ∑ z, A w z * (Pi.single v 1 : V → ℂ) z = A w v := fun w => by
    rw [sum_eq_single v (fun z _ hz => by rw [Pi.single_eq_of_ne hz, mul_zero]) (fun h => absurd (mem_univ v) h),
      Pi.single_eq_same, mul_one]
  have n1 : ∑ z, ‖(Pi.single v 1 : V → ℂ) z‖ ^ 2 = 1 := by
    rw [sum_eq_single v (fun z _ hz => by rw [Pi.single_eq_of_ne hz, norm_zero, zero_pow two_ne_zero])
      (fun h => absurd (mem_univ v) h), Pi.single_eq_same, norm_one, one_pow]
  simp only [e, n1, mul_one] at h
  have := (single_le_sum (f := fun w => ‖A w v‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha two_ne_zero).1 this

/-- Row `ℓ¹` bound. -/
def RowM (r : ℝ) (A : Matrix V V ℂ) : Prop := ∀ u, ∑ v, ‖A u v‖ ≤ r

lemma rowM_mul {a b : ℝ} (hb : 0 ≤ b) {A B : Matrix V V ℂ} (hA : RowM a A) (hB : RowM b B) :
    RowM (a * b) (A * B) := by
  intro u
  have h1 : ∑ v, ‖(A * B) u v‖ ≤ ∑ v, ∑ w, ‖A u w‖ * ‖B w v‖ := by
    refine sum_le_sum fun v _ => ?_
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun w _ => norm_mul _ _))
  refine h1.trans ?_
  rw [sum_comm]
  have h2 : ∑ w, ∑ v, ‖A u w‖ * ‖B w v‖ ≤ ∑ w, ‖A u w‖ * b := by
    refine sum_le_sum fun w _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _)
  refine h2.trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hA u) hb

/-! ## The resolvent -/

variable (B : Matrix V V ℂ) (d : V → ℂ)

def Am (t : ℂ) : Matrix V V ℂ := t • (diagonal d * B)
def Sg (t : ℂ) : Matrix V V ℂ := t • (B * (1 - Am B d t)⁻¹)

/-- The standing bounds. -/
structure Res (b K T : ℝ) : Prop where
  b0 : 0 ≤ b
  K1 : 1 ≤ K
  T1 : 1 ≤ T
  th : T * K * b ≤ 1 / 2
  sym : ∀ u v, B u v = B v u
  op : OpM b B
  d : ∀ v, ‖d v‖ ≤ K

variable {B d} {b K T : ℝ} (R : Res B d b K T) {t : ℂ} (ht : ‖t‖ ≤ T)
include R ht

lemma Res.opA : OpM (T * K * b) (Am B d t) := by
  have K0 : 0 ≤ K := le_trans zero_le_one R.K1
  have h := opM_mul K0 R.b0 (opM_diag K0 R.d) R.op
  have h' := op_smul t h
  refine op_mono (mul_nonneg (norm_nonneg _) (mul_nonneg K0 R.b0)) ?_ h'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (mul_nonneg K0 R.b0)

omit ht in
lemma Res.th0 : 0 ≤ T * K * b :=
  mul_nonneg (mul_nonneg (le_trans zero_le_one R.T1) (le_trans zero_le_one R.K1)) R.b0

lemma Res.det_ne : (1 - Am B d t).det ≠ 0 := by
  have h := op_smul (-1) (R.opA ht)
  rw [norm_neg, norm_one, one_mul] at h
  have e : (fun u v => (-1 : ℂ) * Am B d t u v) = fun u v => (-Am B d t) u v := by
    funext u v; simp
  rw [e] at h
  have := det_one_add_ne R.th0 (lt_of_le_of_lt R.th (by norm_num)) h
  rwa [← sub_eq_add_neg] at this

lemma Res.inv_mul : (1 - Am B d t)⁻¹ * (1 - Am B d t) = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (R.det_ne ht))

lemma Res.mul_inv : (1 - Am B d t) * (1 - Am B d t)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (R.det_ne ht))

lemma Res.opInv : OpM 2 (1 - Am B d t)⁻¹ := by
  unfold OpM
  rw [op_iff (by norm_num)]
  intro x
  set y := (1 - Am B d t)⁻¹ *ᵥ x with hy
  have e : y = x + Am B d t *ᵥ y := by
    have : (1 - Am B d t) *ᵥ y = x := by rw [hy, mulVec_mulVec, R.mul_inv ht, one_mulVec]
    rw [sub_mulVec, one_mulVec] at this
    rw [← this]; abel
  have e1 : vecOf (fun u v => (1 - Am B d t)⁻¹ u v) x = WithLp.toLp 2 y := rfl
  have e2 : (WithLp.toLp 2 y : EuclideanSpace ℂ V)
      = WithLp.toLp 2 x + vecOf (fun u v => Am B d t u v) y := by
    conv_lhs => rw [e]
    rfl
  have h1 := (op_iff R.th0 _).1 (R.opA ht) y
  have h2 := congrArg norm e2
  have h3 := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ V) (vecOf (fun u v => Am B d t u v) y)
  have h4 := mul_le_mul_of_nonneg_right R.th (norm_nonneg (WithLp.toLp 2 y : EuclideanSpace ℂ V))
  rw [e1]
  linarith

lemma Res.opSg : OpM (2 * T * b) (Sg B d t) := by
  have h := op_smul t (opM_mul R.b0 zero_le_two R.op (R.opInv ht))
  refine op_mono (mul_nonneg (norm_nonneg _) (mul_nonneg R.b0 zero_le_two)) ?_ h
  have := mul_le_mul_of_nonneg_right ht (mul_nonneg R.b0 zero_le_two)
  linarith

/-- Push-through: `Σ_t` is symmetric. -/
lemma Res.Sg_sym (u v : V) : Sg B d t u v = Sg B d t v u := by
  have Bt : Bᵀ = B := Matrix.ext fun i j => R.sym j i
  have At : (1 - Am B d t)ᵀ = 1 - t • (B * diagonal d) := by
    unfold Am
    rw [transpose_sub, transpose_one, transpose_smul, transpose_mul, Bt, diagonal_transpose]
  have push : (1 - t • (B * diagonal d)) * B = B * (1 - Am B d t) := by
    unfold Am
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have d2 : IsUnit (1 - t • (B * diagonal d)).det := by
    rw [← At, det_transpose]
    exact isUnit_iff_ne_zero.2 (R.det_ne ht)
  have key : (B * (1 - Am B d t)⁻¹)ᵀ = B * (1 - Am B d t)⁻¹ := by
    rw [transpose_mul, Bt, transpose_nonsing_inv, At]
    have h := congrArg (fun M => (1 - t • (B * diagonal d))⁻¹ * M * (1 - Am B d t)⁻¹) push
    rw [← Matrix.mul_assoc (1 - t • (B * diagonal d))⁻¹, nonsing_inv_mul _ d2, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (1 - Am B d t), R.mul_inv ht, Matrix.mul_one] at h
    exact h.symm
  have := congrFun (congrFun key v) u
  rw [transpose_apply] at this
  simp only [Sg, Matrix.smul_apply, this]

lemma Res.Sg_eq : Sg B d t = t • B + Sg B d t * Am B d t := by
  have h : Sg B d t * (1 - Am B d t) = t • B := by
    unfold Sg
    rw [Matrix.smul_mul, Matrix.mul_assoc, R.inv_mul ht, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one] at h
  rw [← h]; abel

lemma Res.Sg_iter (n : ℕ) :
    Sg B d t = (∑ k ∈ range n, (t • B) * Am B d t ^ k) + Sg B d t * Am B d t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Sg B d t * Am B d t ^ n = (t • B) * Am B d t ^ n + Sg B d t * Am B d t ^ (n + 1) := by
      conv_lhs => rw [R.Sg_eq ht]
      rw [Matrix.add_mul, Matrix.mul_assoc, ← pow_succ']
    conv_lhs => rw [ih, e]
    rw [sum_range_succ]; abel

lemma Res.row (hB : RowM 2 B) (n : ℕ) (u : V) :
    ∑ v, ‖Sg B d t u v‖ ≤ n * (2 * T * K) ^ (n + 1)
      + Fintype.card V * ((T * K * b) ^ n * (2 * T * b)) := by
  have T0 : 0 ≤ T := le_trans zero_le_one R.T1
  have K0 : 0 ≤ K := le_trans zero_le_one R.K1
  have x1 : 1 ≤ 2 * T * K := by
    have := one_le_mul_of_one_le_of_one_le R.T1 R.K1
    linarith
  have rA : RowM (2 * T * K) (Am B d t) := by
    intro w
    have e : ∀ v, ‖Am B d t w v‖ = ‖t‖ * ‖d w‖ * ‖B w v‖ := fun v => by
      simp only [Am, Matrix.smul_apply, diagonal_mul, smul_eq_mul, norm_mul, mul_assoc]
    simp only [e, ← mul_sum]
    refine (mul_le_mul (mul_le_mul ht (R.d w) (norm_nonneg _) T0) (hB w)
      (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg T0 K0)).trans_eq (by ring)
  have rtB : RowM (2 * T) (t • B) := by
    intro w
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← mul_sum]
    exact (mul_le_mul ht (hB w) (sum_nonneg fun _ _ => norm_nonneg _) T0).trans_eq (by ring)
  have rpow : ∀ k, RowM ((2 * T * K) ^ k) (Am B d t ^ k) := by
    intro k
    induction k with
    | zero =>
      intro w
      rw [pow_zero, pow_zero, sum_eq_single w (fun v _ hv => by rw [one_apply_ne hv.symm, norm_zero])
        (fun h => absurd (mem_univ w) h), one_apply_eq, norm_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact rowM_mul (le_trans zero_le_one x1) ih rA
  have term : ∀ k ∈ range n, ∑ v, ‖((t • B) * Am B d t ^ k) u v‖ ≤ (2 * T * K) ^ (n + 1) := by
    intro k hk
    refine (rowM_mul (pow_nonneg (le_trans zero_le_one x1) k) rtB (rpow k) u).trans ?_
    have h1 : 2 * T ≤ 2 * T * K := by
      have := mul_le_mul_of_nonneg_left R.K1 (show 0 ≤ 2 * T by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_trans zero_le_one x1) k)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ x1 (by have := mem_range.1 hk; omega)
  have tail : ∀ v, ‖(Sg B d t * Am B d t ^ n) u v‖ ≤ (T * K * b) ^ n * (2 * T * b) := by
    intro v
    have c0 : 0 ≤ 2 * T * b := mul_nonneg (by linarith) R.b0
    have h := opM_mul c0 (pow_nonneg (R.th0) n) (R.opSg ht) (opM_pow (R.th0) (R.opA ht) n)
    exact (opM_entry (mul_nonneg c0 (pow_nonneg (R.th0) n)) h u v).trans_eq (mul_comm _ _)
  have e : ∀ v, ‖Sg B d t u v‖ ≤ (∑ k ∈ range n, ‖((t • B) * Am B d t ^ k) u v‖)
      + ‖(Sg B d t * Am B d t ^ n) u v‖ := by
    intro v
    conv_lhs => rw [R.Sg_iter ht n]
    rw [Matrix.add_apply, Matrix.sum_apply]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  refine (sum_le_sum fun v _ => e v).trans ?_
  rw [sum_add_distrib, sum_comm]
  refine add_le_add ((sum_le_sum term).trans_eq ?_) ((sum_le_sum fun v _ => tail v).trans_eq ?_)
  · rw [sum_const, card_range, nsmul_eq_mul]
  · rw [sum_const, card_univ, nsmul_eq_mul]

omit ht

lemma Res.diff (u v : V) : DifferentiableOn ℂ (fun t => Sg B d t u v) (Metric.ball 0 T) := by
  have mem : ∀ z ∈ Metric.ball (0 : ℂ) T, ‖z‖ ≤ T := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
  have dM : ∀ u v, DifferentiableOn ℂ (fun z => (1 - Am B d z) u v) (Metric.ball 0 T) := by
    intro u v
    simp only [Am, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact Differentiable.differentiableOn (by fun_prop)
  have dd := diff_det (fun z => 1 - Am B d z) dM
  have dadj : ∀ u v, DifferentiableOn ℂ (fun z => (1 - Am B d z).adjugate u v) (Metric.ball 0 T) := by
    intro u v
    simp only [adjugate_apply]
    refine diff_det _ fun k l => ?_
    by_cases h : k = v
    · simp only [h, updateRow_self]; exact differentiableOn_const _
    · simp only [updateRow_ne h]; exact dM k l
  have dinv : ∀ u v, DifferentiableOn ℂ (fun z => (1 - Am B d z)⁻¹ u v) (Metric.ball 0 T) := by
    intro u v
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    exact (dd.inv fun z hz => R.det_ne (mem z hz)).mul (dadj u v)
  simp only [Sg, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  exact differentiableOn_id.mul (DifferentiableOn.fun_sum fun w _ => (dinv w v).const_mul _)

/-! ## The logarithm of the determinant -/

def Lg (B : Matrix V V ℂ) (d : V → ℂ) (t : ℂ) : ℂ :=
  ((diagonal d * B).charpoly.roots.map fun r => Complex.log (1 - t * r)).sum

include ht

lemma Res.root_le {r : ℂ} (hr : r ∈ (diagonal d * B).charpoly.roots) : ‖t * r‖ ≤ 1 / 2 := by
  have K0 : 0 ≤ K := le_trans zero_le_one R.K1
  have h0 := (mem_roots'.1 hr).2
  rw [IsRoot, eval_charpoly] at h0
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 h0
  have e : (diagonal d * B) *ᵥ x = r • x := by
    rw [sub_mulVec, sub_eq_zero] at hx
    rw [← hx]
    funext i
    simp [scalar_apply, mulVec_diagonal]
  have h := (op_iff (mul_nonneg K0 R.b0) _).1 (opM_mul K0 R.b0 (opM_diag K0 R.d) R.op) x
  have e2 : vecOf (fun u v => (diagonal d * B) u v) x = r • (WithLp.toLp 2 x : EuclideanSpace ℂ V) := by
    ext u
    exact congrFun e u
  rw [e2, norm_smul] at h
  have n0 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ V)‖ :=
    norm_pos_iff.2 fun h => x0 ((WithLp.toLp_eq_zero 2).1 h)
  have rb := le_of_mul_le_mul_right h n0
  rw [norm_mul]
  refine (mul_le_mul ht rb (norm_nonneg _) (le_trans zero_le_one R.T1)).trans ?_
  rw [← mul_assoc]; exact R.th

lemma Res.exp_Lg : cexp (Lg B d t) = (1 - Am B d t).det := by
  set P := diagonal d * B with hP
  set s := P.charpoly.roots with hs
  have split : P.charpoly.Splits := IsAlgClosed.splits _
  have monic := charpoly_monic P
  have eP : P.charpoly = (s.map fun r => X - C r).prod := split.eq_prod_roots_of_monic monic
  have card : s.card = Fintype.card V := by
    rw [hs, ← split.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  have e1 : cexp (Lg B d t) = (s.map fun r => 1 - t * r).prod := by
    unfold Lg
    rw [← hP, ← hs, Complex.exp_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun r hr => ?_)
    refine Complex.exp_log fun h => ?_
    have := R.root_le ht hr
    rw [← sub_eq_zero.1 h, norm_one] at this
    norm_num at this
  rw [e1]
  by_cases t0 : t = 0
  · have : Am B d t = 0 := by simp [Am, t0]
    simp [t0, Am]
  have e2 : (1 - Am B d t) = t • (scalar V t⁻¹ - P) := by
    unfold Am
    rw [← hP, smul_sub]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp [t0]
    · simp [h]
  rw [e2, det_smul, ← eval_charpoly, eP, eval_multiset_prod, Multiset.map_map]
  have e3 : (s.map fun r => 1 - t * r) = s.map fun r => t * (t⁻¹ - r) :=
    Multiset.map_congr rfl fun r _ => by field_simp
  rw [e3, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card]
  congr 2
  exact Multiset.map_congr rfl fun r _ => by simp

lemma Res.norm_Lg : ‖Lg B d t‖ ≤ Fintype.card V := by
  unfold Lg
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have h : ∀ y ∈ (diagonal d * B).charpoly.roots.map (norm ∘ fun r => Complex.log (1 - t * r)), y ≤ (1:ℝ) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    have z := R.root_le ht hr
    have := Complex.norm_log_one_add_half_le_self (z := -(t * r)) (by rwa [norm_neg])
    rw [← sub_eq_add_neg, norm_neg] at this
    simp only [Function.comp]
    linarith
  refine (Multiset.sum_le_card_nsmul _ 1 h).trans ?_
  rw [Multiset.card_map, nsmul_eq_mul, mul_one]
  have c : (diagonal d * B).charpoly.roots.card ≤ Fintype.card V := by
    refine (card_roots' _).trans ?_
    rw [charpoly_natDegree_eq_dim]
  exact_mod_cast c

omit ht

lemma Res.diff_Lg : DifferentiableOn ℂ (fun t => Lg B d t) (Metric.ball 0 T) := by
  have mem : ∀ z ∈ Metric.ball (0 : ℂ) T, ‖z‖ ≤ T := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
  have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∈ (diagonal d * B).charpoly.roots) →
      DifferentiableOn ℂ (fun t => (s.map fun r => Complex.log (1 - t * r)).sum) (Metric.ball 0 T) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons r s ih =>
      intro h
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine DifferentiableOn.fun_add ?_ (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
      refine DifferentiableOn.clog (Differentiable.differentiableOn (by fun_prop)) fun t ht => Or.inl ?_
      have z := R.root_le (mem t ht) (h r (Multiset.mem_cons_self _ _))
      have := (abs_re_le_norm (t * r)).trans z
      rw [abs_le] at this
      rw [sub_re, one_re]
      linarith [this.2]
  exact key _ fun _ h => h

/-! ## The Gaussian identity -/

include ht

lemma Res.gauss_sq (s η : V → ℂ) (hs : ∀ v, s v ^ 2 = d v)
    (hM : Op (1 / 8) fun u v => s u * Sg B d t u v * s v) :
    (∫ g : V → ℝ, cexp ((1 / 2) * ∑ u, ∑ v, Sg B d t u v * (η u + I * s u * g u) * (η v + I * s v * g v))
        ∂(Measure.pi fun _ => γ)) ^ 2
      = (1 - Am B d t).det * cexp (t * ∑ u, ∑ v, B u v * η u * η v) := by
  set Sm := Sg B d t with hSm
  set M : V → V → ℂ := fun u v => s u * Sm u v * s v with hMd
  set c : V → ℂ := fun v => s v * (Sm *ᵥ η) v with hc
  have sym := R.Sg_sym ht
  have Msym : ∀ u v, M u v = M v u := fun u v => by
    simp only [hMd, hSm, sym u v]; ring
  set Q := ∑ u, ∑ v, Sm u v * η u * η v with hQ
  have e1 : (∫ g : V → ℝ, cexp ((1 / 2) * ∑ u, ∑ v, Sm u v * (η u + I * s u * g u) * (η v + I * s v * g v))
        ∂(Measure.pi fun _ => γ)) = cexp (Q / 2) * gInt M c := by
    unfold gInt
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    have ex : ∀ u v, Sm u v * (η u + I * s u * g u) * (η v + I * s v * g v)
        = Sm u v * η u * η v + I * (Sm u v * η u * (s v * g v)) + I * (Sm u v * η v * (s u * g u))
          - M u v * g u * g v := fun u v => by
      simp only [hMd]
      linear_combination (Sm u v * s u * s v * g u * g v) * I_sq
    have l1 : ∑ u, ∑ v, Sm u v * η v * (s u * g u) = ∑ v, c v * g v := by
      refine sum_congr rfl fun u _ => ?_
      simp only [hc, mulVec, dotProduct, mul_sum, sum_mul]
      exact sum_congr rfl fun v _ => by ring
    have l2 : ∑ u, ∑ v, Sm u v * η u * (s v * g v) = ∑ v, c v * g v := by
      rw [sum_comm, ← l1]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hSm, sym v u]
    simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have l1' : ∑ u, ∑ v, Sm u v * η v * (s u * g u) = ∑ v, c v * g v := l1
    rw [l1', l2, ← hQ]
    ring
  rw [e1, mul_pow]
  have h2 := gInt_complex M Msym hM c
  have dA := R.det_ne ht
  have Sg1 : Sm * (1 - Am B d t) = t • B := by
    rw [hSm]
    unfold Sg
    rw [Matrix.smul_mul, Matrix.mul_assoc, R.inv_mul ht, Matrix.mul_one]
  have eM : Matrix.of M = diagonal s * Sm * diagonal s := by
    ext u v
    simp [hMd, mul_diagonal, diagonal_mul]
  have dd : diagonal s * diagonal s = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext v
    rw [← sq, hs]
  have prod1 : (1 + diagonal d * Sm) * (1 - Am B d t) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Sg1, Am, Matrix.mul_smul]
    abel
  have det1 : (1 + Matrix.of M).det * (1 - Am B d t).det = 1 := by
    have : (1 + Matrix.of M).det = (1 + diagonal d * Sm).det := by
      rw [eM, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, dd, det_one_add_mul_comm]
    rw [this, ← det_mul, prod1, det_one]
  have M0 : (1 + Matrix.of M).det ≠ 0 := left_ne_zero_of_mul_eq_one det1
  set w : V → ℂ := fun v => t * (s v * (B *ᵥ η) v) with hw
  have ew : (1 + Matrix.of M) *ᵥ w = c := by
    have w' : w = t • (diagonal s *ᵥ (B *ᵥ η)) := by
      funext v; rw [Pi.smul_apply, mulVec_diagonal]; rfl
    have c' : c = diagonal s *ᵥ (Sm *ᵥ η) := by
      funext v; rw [mulVec_diagonal]
    have key : Sm = t • B + t • (Sm * (diagonal d * B)) := by
      have := R.Sg_eq ht
      rw [← hSm] at this
      conv_lhs => rw [this]
      rw [Am, Matrix.mul_smul]
    have mat : (1 + Matrix.of M) * (t • (diagonal s * B)) = diagonal s * Sm := by
      have e2 : diagonal s * Sm * diagonal s * (diagonal s * B) = diagonal s * (Sm * (diagonal d * B)) := by
        rw [← dd]
        simp only [Matrix.mul_assoc]
      conv_rhs => rw [key]
      rw [eM, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul (diagonal s * Sm * diagonal s), e2,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    rw [w', c', mulVec_mulVec η, ← smul_mulVec, mulVec_mulVec, mat, mulVec_mulVec]
  have inv : (1 + Matrix.of M)⁻¹ *ᵥ c = w := by
    rw [← ew, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 M0), one_mulVec]
  rw [inv] at h2
  have quad : Q - c ⬝ᵥ w = t * ∑ u, ∑ v, B u v * η u * η v := by
    have e3 : c ⬝ᵥ w = t * ((Sm *ᵥ η) ⬝ᵥ (diagonal d *ᵥ (B *ᵥ η))) := by
      unfold dotProduct
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [hc, hw, mulVec_diagonal, ← hs]
      ring
    have Smt : Smᵀ = Sm := Matrix.ext fun i j => by rw [transpose_apply, hSm, sym]
    have e4 : Q = η ⬝ᵥ (Sm *ᵥ η) := by
      simp only [hQ, dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    have e5 : (Sm *ᵥ η) ⬝ᵥ (diagonal d *ᵥ (B *ᵥ η)) = η ⬝ᵥ ((Sm * (diagonal d * B)) *ᵥ η) := by
      have : Sm *ᵥ η = η ᵥ* Sm := by
        conv_rhs => rw [← Smt]
        rw [vecMul_transpose]
      rw [this, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have e6 : η ⬝ᵥ (Sm *ᵥ η) = t * (η ⬝ᵥ (B *ᵥ η)) + t * (η ⬝ᵥ ((Sm * (diagonal d * B)) *ᵥ η)) := by
      have := R.Sg_eq ht
      rw [← hSm] at this
      conv_lhs => rw [this]
      rw [Am, Matrix.mul_smul, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have e7 : η ⬝ᵥ (B *ᵥ η) = ∑ u, ∑ v, B u v * η u * η v := by
      simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [e4, e3, e5, e6, e7]
    ring
  have E2 : cexp (Q / 2) ^ 2 = cexp Q := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have E3 : cexp (Q - c ⬝ᵥ w) = cexp Q * cexp (-(c ⬝ᵥ w)) := by rw [← Complex.exp_add, ← sub_eq_add_neg]
  rw [E2, ← quad, E3, ← h2]
  linear_combination (-(cexp Q * gInt M c ^ 2)) * det1

end

end BoundedDegree.Local.Core.PLog
