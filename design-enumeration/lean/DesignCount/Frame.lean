module

public import DesignCount.Inverse
public import DesignCount.NormalForm

@[expose] public section

/-!
# The quadratic form of a design and its covariance

The form is `B(u, w) = d⁻¹ ∑_B u_B w_B`, where `u_B` is the sum of `u` over the `t`-sets in the
block `B`. Its inverse is the mean of the products of a random vector of signs with its image. So
the assumptions of the normal form hold with constants which depend on `t, q` only
(`frame_designs`).
-/

namespace DesignCount

open Finset

noncomputable section

/-! ## Random signs -/

section Signs

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sign attached to a truth value. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- Signs are orthonormal on average. -/
theorem signs_orthogonal (i j : κ) :
    ∑ s : κ → Bool, ((2 : ℝ) ^ Fintype.card κ)⁻¹ * (sgn (s i) * sgn (s j)) =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [sgn_sq, mul_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool]
    rw [nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  · let e : (κ → Bool) ≃ (κ → Bool) :=
      { toFun := fun s => Function.update s i (!s i)
        invFun := fun s => Function.update s i (!s i)
        left_inv := fun s => by simp
        right_inv := fun s => by simp }
    have h₁ := Equiv.sum_comp e fun s : κ → Bool =>
      ((2 : ℝ) ^ Fintype.card κ)⁻¹ * (sgn (s i) * sgn (s j))
    have h₂ : ∀ s : κ → Bool, ((2 : ℝ) ^ Fintype.card κ)⁻¹ * (sgn (e s i) * sgn (e s j)) =
        -(((2 : ℝ) ^ Fintype.card κ)⁻¹ * (sgn (s i) * sgn (s j))) := fun s => by
      simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne (Ne.symm h),
        sgn_not]
      ring
    simp only [h₂, sum_neg_distrib] at h₁
    linarith

/-- The mean of a product of two linear expressions in the signs. -/
theorem signs_mean {V : Type*} [AddCommGroup V] [Module ℂ V] (l : V →ₗ[ℂ] ℂ) (x y : κ → V) :
    ∑ s : κ → Bool, ((((2 : ℝ) ^ Fintype.card κ)⁻¹ : ℝ) : ℂ) •
      (l (∑ i, (sgn (s i) : ℂ) • x i) • ∑ j, (sgn (s j) : ℂ) • y j) = ∑ i, l (x i) • y i := by
  have ho : ∀ i j : κ, ∑ s : κ → Bool, ((((2 : ℝ) ^ Fintype.card κ)⁻¹ : ℝ) : ℂ) *
      ((sgn (s i) : ℂ) * sgn (s j)) = if i = j then 1 else 0 := fun i j => by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (signs_orthogonal i j)
    push_cast at h ⊢
    rw [h]; split_ifs <;> simp
  have e : ∀ s : κ → Bool, ((((2 : ℝ) ^ Fintype.card κ)⁻¹ : ℝ) : ℂ) •
      (l (∑ i, (sgn (s i) : ℂ) • x i) • ∑ j, (sgn (s j) : ℂ) • y j) =
      ∑ j, ∑ i, (l (x i) * ((((2 : ℝ) ^ Fintype.card κ)⁻¹ : ℝ) *
        ((sgn (s i) : ℂ) * sgn (s j)))) • y j := fun s => by
    rw [map_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_smul, smul_smul, smul_smul, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  rw [sum_congr rfl fun s _ => e s, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp only [← sum_smul, ← mul_sum, ho]
  simp

end Signs

/-! ## The form -/

variable {t q n : ℕ}

/-- The sum over the `t`-sets in a block, as a continuous linear form. -/
def line (B : Blocks q n) : (Blocks t n → ℂ) →L[ℂ] ℂ :=
  ∑ a, if a.1 ⊆ B.1 then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Blocks t n => ℂ) a else 0

theorem line_apply (B : Blocks q n) (u : Blocks t n → ℂ) : line B u = lineSum u B := by
  simp only [line, lineSum, ContinuousLinearMap.sum_apply]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

/-- The quadratic form `d⁻¹ ∑_B u_B w_B`. -/
def form (t q n : ℕ) : (Blocks t n → ℂ) →L[ℂ] (Blocks t n → ℂ) →L[ℂ] ℂ :=
  (topIndex t q n : ℂ)⁻¹ • ∑ B : Blocks q n, (line (t := t) B).smulRight (line (t := t) B)

theorem form_apply (u w : Blocks t n → ℂ) :
    form t q n u w = (topIndex t q n : ℂ)⁻¹ * ∑ B : Blocks q n, lineSum u B * lineSum w B := by
  simp [form, ContinuousLinearMap.sum_apply, line_apply]

/-- Summation by parts. -/
theorem sum_lines (f : Blocks q n → ℂ) (w : Blocks t n → ℂ) :
    ∑ B : Blocks q n, f B * lineSum w B = ∑ a, w a * ∑ B : Blocks q n, if a.1 ⊆ B.1 then f B else 0 := by
  simp only [lineSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

theorem topIndex_pos (htq : t < q) (hn : q ≤ n) : 0 < topIndex t q n :=
  Nat.choose_pos (by omega)

theorem topIndex_le (t q n : ℕ) : (topIndex t q n : ℝ) ≤ (n : ℝ) ^ (q - t) := by
  have := (Nat.choose_le_pow (n - t) (q - t)).trans (Nat.pow_le_pow_left (Nat.sub_le n t) _)
  exact_mod_cast this

theorem inverseConst_nonneg (t q i : ℕ) : 0 ≤ inverseConst t q i := by
  unfold inverseConst; positivity

/-- The inverse in the sup norm, scaled by `d`. -/
theorem inverse_scaled (htq : t < q) (hn : 4 * q ≤ n) {u : Blocks t n → ℂ} {F : ℝ} (hF : 0 ≤ F)
    (hu : ∀ a, ‖gramApply q u a‖ ≤ topIndex t q n * F) (a : Blocks t n) :
    ‖u a‖ ≤ inverseConst t q t * F := by
  have h := inverse_bound htq hn (by positivity) hu a
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (q - t) := pow_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hc := inverseConst_nonneg t q t
  refine le_of_mul_le_mul_right (h.trans ?_) hn0
  calc inverseConst t q t * (topIndex t q n * F)
      ≤ inverseConst t q t * ((n : ℝ) ^ (q - t) * F) := by gcongr; exact topIndex_le t q n
    _ = _ := by ring

theorem gramApply_add (u w : Blocks t n → ℂ) :
    gramApply q (u + w) = gramApply q u + gramApply q w := by
  funext a
  simp only [gramApply, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  have : lineSum (u + w) B = lineSum u B + lineSum w B := by
    rw [← line_apply, map_add, line_apply, line_apply]
  split_ifs <;> simp [this]

theorem gramApply_smul (c : ℂ) (u : Blocks t n → ℂ) : gramApply q (c • u) = c • gramApply q u := by
  funext a
  simp only [gramApply, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have : lineSum (c • u) B = c * lineSum u B := by
    rw [← line_apply, map_smul, line_apply, smul_eq_mul]
  split_ifs <;> simp [this]

/-- The product `Aᵀ A` as a linear map. -/
def gramMap (t q n : ℕ) : (Blocks t n → ℂ) →ₗ[ℂ] Blocks t n → ℂ where
  toFun := gramApply q
  map_add' := gramApply_add
  map_smul' := gramApply_smul

theorem gramMap_injective (htq : t < q) (hn : 4 * q ≤ n) :
    Function.Injective (gramMap t q n) := by
  refine (injective_iff_map_eq_zero (gramMap t q n)).mpr fun u hu => ?_
  exact gram_injective htq hn fun a => congrFun hu a

theorem gramMap_surjective (htq : t < q) (hn : 4 * q ≤ n) :
    Function.Surjective (gramMap t q n) :=
  LinearMap.injective_iff_surjective.mp (gramMap_injective htq hn)

/-- The solution of `Aᵀ A u = d e_b`, where `e_b` is a coordinate vector. -/
def column (q : ℕ) (b : Blocks t n) : Blocks t n → ℂ :=
  Function.invFun (gramMap t q n) ((topIndex t q n : ℂ) • unit b)

theorem gram_column (htq : t < q) (hn : 4 * q ≤ n) (b : Blocks t n) :
    gramApply q (column q b) = (topIndex t q n : ℂ) • unit b :=
  Function.invFun_eq (gramMap_surjective htq hn _)

theorem gram_columns (htq : t < q) (hn : 4 * q ≤ n) (f : Blocks t n → ℂ) :
    gramApply q (∑ b, f b • column q b) = (topIndex t q n : ℂ) • f := by
  have h : gramApply q (∑ b, f b • column q b) = ∑ b, f b • gramApply q (column q b) := by
    change gramMap t q n _ = _
    rw [map_sum]
    exact sum_congr rfl fun b _ => map_smul _ _ _
  rw [h]
  conv_rhs => rw [sum_unit f, smul_sum]
  exact sum_congr rfl fun b _ => by rw [gram_column htq hn, smul_comm]

/-- Number of blocks above a `t`-set. -/
theorem card_star (htq : t ≤ q) (a : Blocks t n) :
    ((univ : Finset (Blocks q n)).filter fun B => a.1 ⊆ B.1).card = topIndex t q n :=
  degree_univ htq a

theorem columns_bound (htq : t < q) (hn : 4 * q ≤ n) (f : Blocks t n → ℂ) (hf : ∀ b, ‖f b‖ ≤ 1)
    (a : Blocks t n) : ‖(∑ b, f b • column q b) a‖ ≤ inverseConst t q t := by
  have h := inverse_scaled htq hn zero_le_one (u := ∑ b, f b • column q b) (fun a => by
    rw [gram_columns htq hn, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hf a) (Nat.cast_nonneg _)) a
  rwa [mul_one] at h

/-- The inverse is symmetric. -/
theorem column_symm (htq : t < q) (hn : 4 * q ≤ n) (a b : Blocks t n) :
    column q a b = column q b a := by
  have hd0 : (topIndex t q n : ℂ) ≠ 0 := by
    exact_mod_cast (topIndex_pos (n := n) htq (by omega)).ne'
  have h : ∀ a b : Blocks t n, ∑ B : Blocks q n, lineSum (column q a) B * lineSum (column q b) B =
      topIndex t q n * column q b a := by
    intro a b
    rw [sum_lines (lineSum (column q a)) (column q b)]
    have h₁ := gram_column htq hn a
    have h₂ : ∀ c, (∑ B : Blocks q n, if c.1 ⊆ B.1 then lineSum (column q a) B else 0) =
        topIndex t q n * (unit a : Blocks t n → ℂ) c := fun c => congrFun h₁ c
    simp only [h₂]
    rw [sum_eq_single a (fun c _ hc => by simp [unit, hc]) (by simp)]
    simp [unit]; ring
  have h₁ := h a b
  rw [sum_congr rfl fun B _ => mul_comm _ _, h b a] at h₁
  exact mul_left_cancel₀ hd0 h₁

/-- A unit complex number which turns `z` into its absolute value. -/
theorem exists_phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨0, by simp, by simp [h]⟩
  · have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using h
    refine ⟨(starRingEnd ℂ) z / ‖z‖, by simp [h], ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hn, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring

/-- The vector of signs. -/
def signVector (s : Blocks t n → Bool) : Blocks t n → ℂ := ∑ b, (sgn (s b) : ℂ) • unit b

/-- The image of a vector of signs by the inverse of the form. -/
def signImage (q : ℕ) (s : Blocks t n → Bool) : Blocks t n → ℂ := ∑ b, (sgn (s b) : ℂ) • column q b

/-- The vectors of the covariance: a vector of signs plus or minus its image. -/
def vector (t q n : ℕ) (m : (Blocks t n → Bool) × Bool) : Blocks t n → ℂ :=
  signVector m.1 + (sgn m.2 : ℂ) • signImage q m.1

/-- The weights. Half of them are negative. -/
def signWeight (t n : ℕ) (m : (Blocks t n → Bool) × Bool) : ℝ :=
  sgn m.2 * (((2 : ℝ) ^ Fintype.card (Blocks t n))⁻¹ / 4)

/-- **The covariance is the inverse of the form.** No logarithm is lost, as the inverse is the mean
of the products of a vector of signs with its image. -/
theorem cov_vector (htq : t < q) (hn : 4 * q ≤ n) (l : (Blocks t n → ℂ) →L[ℂ] ℂ) :
    cov (signWeight t n) (vector t q n) l = ∑ b, l (unit b) • column q b := by
  set w : ℂ := ((((2 : ℝ) ^ Fintype.card (Blocks t n))⁻¹ : ℝ) : ℂ) with hw
  have h₁ := signs_mean (l : (Blocks t n → ℂ) →ₗ[ℂ] ℂ) (unit : Blocks t n → _) (column q)
  have h₂ := signs_mean (l : (Blocks t n → ℂ) →ₗ[ℂ] ℂ) (column q) (unit : Blocks t n → _)
  have h₃ : ∑ b, l (column q b) • (unit b : Blocks t n → ℂ) = ∑ b, l (unit b) • column q b := by
    funext a
    have e₁ : (∑ b, l (column q b) • (unit b : Blocks t n → ℂ)) a = l (column q a) := by
      rw [Finset.sum_apply, sum_eq_single a (fun c _ hc => by simp [unit, Ne.symm hc]) (by simp)]
      simp [unit]
    rw [e₁, Finset.sum_apply]
    conv_lhs => rw [sum_unit (column q a), map_sum]
    exact sum_congr rfl fun b _ => by
      rw [map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, column_symm htq hn a b, mul_comm]
  have e : ∀ s : Blocks t n → Bool, ∑ ε : Bool, ((signWeight t n (s, ε) : ℂ) *
      l (vector t q n (s, ε))) • vector t q n (s, ε) =
      (1 / 2 : ℂ) • (w • (l (signVector s) • signImage q s)) +
        (1 / 2 : ℂ) • (w • (l (signImage q s) • signVector s)) := by
    intro s
    rw [Fintype.sum_bool]
    funext a
    simp only [signWeight, vector, sgn, if_true, Bool.false_eq_true, if_false, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw]
    push_cast
    ring
  have h₁' : ∑ s : Blocks t n → Bool, w • (l (signVector s) • signImage q s) =
      ∑ b, l (unit b) • column q b := h₁
  have h₂' : ∑ s : Blocks t n → Bool, w • (l (signImage q s) • signVector s) =
      ∑ b, l (column q b) • (unit b : Blocks t n → ℂ) := h₂
  calc cov (signWeight t n) (vector t q n) l =
        ∑ s : Blocks t n → Bool, ((1 / 2 : ℂ) • (w • (l (signVector s) • signImage q s)) +
          (1 / 2 : ℂ) • (w • (l (signImage q s) • signVector s))) := by
        rw [cov_apply, Fintype.sum_prod_type]
        exact sum_congr rfl fun s _ => e s
    _ = (1 / 2 : ℂ) • (∑ s : Blocks t n → Bool, w • (l (signVector s) • signImage q s)) +
        (1 / 2 : ℂ) • ∑ s : Blocks t n → Bool, w • (l (signImage q s) • signVector s) := by
        rw [sum_add_distrib, smul_sum, smul_sum]
    _ = _ := by
        rw [h₁', h₂', h₃, ← add_smul]
        norm_num

/-- The covariance solves the linear system. -/
theorem gram_cov (htq : t < q) (hn : 4 * q ≤ n) (l : (Blocks t n → ℂ) →L[ℂ] ℂ) (a : Blocks t n) :
    gramApply q (cov (signWeight t n) (vector t q n) l) a = topIndex t q n * l (unit a) := by
  rw [cov_vector htq hn, gram_columns htq hn (fun b => l (unit b))]
  rfl

theorem cov_symm (htq : t < q) (hn : 4 * q ≤ n) (l m : (Blocks t n → ℂ) →L[ℂ] ℂ) :
    m (cov (signWeight t n) (vector t q n) l) = l (cov (signWeight t n) (vector t q n) m) := by
  have h : ∀ l m : (Blocks t n → ℂ) →L[ℂ] ℂ, m (cov (signWeight t n) (vector t q n) l) =
      ∑ b, ∑ c, l (unit b) * (column q b c * m (unit c)) := by
    intro l m
    rw [cov_vector htq hn, map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, ← mul_sum]
    congr 1
    conv_lhs => rw [sum_unit (column q b), map_sum]
    exact sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]
  rw [h, h, sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by rw [column_symm htq hn b c]; ring

/-- The bound of the spread. It does not depend on the number of points. -/
def spreadBound (t q : ℕ) : ℝ := (1 + inverseConst t q t) ^ 2 / 2

theorem spreadBound_nonneg (t q : ℕ) : 0 ≤ spreadBound t q := by
  unfold spreadBound; positivity

theorem sgn_norm (b : Bool) : ‖(sgn b : ℂ)‖ = 1 := by cases b <;> simp [sgn]

theorem vector_norm (htq : t < q) (hn : 4 * q ≤ n) (m : (Blocks t n → Bool) × Bool) :
    ‖vector t q n m‖ ≤ 1 + inverseConst t q t := by
  have hK := inverseConst_nonneg t q t
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have : signVector m.1 a = (sgn (m.1 a) : ℂ) := by
      rw [signVector, ← congrFun (sum_unit fun b => (sgn (m.1 b) : ℂ)) a]
    rw [this, sgn_norm]
  · rw [norm_mul, sgn_norm, one_mul]
    exact columns_bound htq hn _ (fun b => (sgn_norm _).le) a

theorem sum_lineSum_norm (htq : t ≤ q) (u : Blocks t n → ℂ) :
    ∑ B : Blocks q n, ‖lineSum u B‖ ≤ topIndex t q n * ∑ a, ‖u a‖ := by
  calc ∑ B : Blocks q n, ‖lineSum u B‖
      ≤ ∑ B : Blocks q n, ∑ a : Blocks t n, if a.1 ⊆ B.1 then ‖u a‖ else 0 := by
        refine sum_le_sum fun B _ => (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
        split_ifs <;> simp
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, sum_const, card_star htq, nsmul_eq_mul]

/-- Number of `t`-sets in a block. -/
theorem card_inside (B : Blocks q n) :
    ((univ : Finset (Blocks t n)).filter fun a => a.1 ⊆ B.1).card = q.choose t := by
  rw [card_subtype_filter (fun a => a ⊆ B.1)]
  have h := card_powersetCard t B.1
  rw [B.2] at h
  rw [← h]
  congr 1
  ext a
  simp [mem_powersetCard, and_comm]

theorem lineSum_norm (u : Blocks t n → ℂ) (B : Blocks q n) :
    ‖lineSum u B‖ ≤ q.choose t * ‖u‖ := by
  rw [lineSum, ← sum_filter]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => norm_le_pi_norm u a).trans ?_)
  rw [sum_const, card_inside, nsmul_eq_mul]

/-- **The frame of a design.** -/
theorem frame_designs (htq : t < q) (hn : 4 * q ≤ n) :
    Frame (form t q n) (signWeight t n) (vector t q n) (inverseConst t q t) (q.choose t)
      (spreadBound t q) := by
  have hd := topIndex_pos (n := n) htq (by omega)
  have hdR : (0 : ℝ) < topIndex t q n := by exact_mod_cast hd
  have hd0 : (topIndex t q n : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hK := inverseConst_nonneg t q t
  have hsup : ∀ (l : (Blocks t n → ℂ) →L[ℂ] ℂ) (ε : ℝ), (∀ a, ‖l (unit a)‖ ≤ ε) →
      ‖cov (signWeight t n) (vector t q n) l‖ ≤ inverseConst t q t * ε := by
    intro l ε hl
    have hne : Nonempty (Blocks t n) := by
      obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := t)
        (by rw [card_univ, Fintype.card_fin]; omega)
      exact ⟨⟨S, hS⟩⟩
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hl hne.some)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a =>
      inverse_scaled htq hn hε (fun b => ?_) a
    rw [gram_cov htq hn, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hl b) hdR.le
  refine ⟨fun u v => ?_, fun l v => ?_, fun u v => ?_, hsup, fun l => ?_, ?_, hK,
    Nat.cast_nonneg _⟩
  · rw [form_apply, form_apply]
    congr 1
    exact sum_congr rfl fun B _ => mul_comm _ _
  · rw [form_apply, sum_lines]
    have h := gram_cov htq hn l
    simp only [gramApply] at h
    simp only [h]
    conv_rhs => rw [sum_unit v, map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    field_simp
  · rw [form_apply, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hdR]
    calc ‖∑ B : Blocks q n, lineSum u B * lineSum v B‖
        ≤ ∑ B : Blocks q n, ‖lineSum u B‖ * (q.choose t * ‖v‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun B _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (lineSum_norm v B) (norm_nonneg _)
      _ ≤ (topIndex t q n * ∑ a, ‖u a‖) * (q.choose t * ‖v‖) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_lineSum_norm htq.le u) (by positivity)
      _ = _ := by ring
  · set w := cov (signWeight t n) (vector t q n) l with hw
    choose c hc hc' using fun a => exists_phase (w a)
    let m : (Blocks t n → ℂ) →L[ℂ] ℂ := ∑ a, c a • ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Blocks t n => ℂ) a
    have hm : ∀ u, m u = ∑ a, c a * u a := fun u => by
      simp [m, ContinuousLinearMap.sum_apply]
    have hmu : ∀ a, ‖m (unit a)‖ ≤ 1 := fun a => by
      rw [hm, sum_eq_single a (fun b _ hb => by simp [unit, hb]) (by simp)]
      simpa [unit] using hc a
    have h₁ : m w = ((∑ a, ‖w a‖ : ℝ) : ℂ) := by
      rw [hm]; push_cast; exact sum_congr rfl fun a _ => hc' a
    have h₂ := hsup m 1 hmu
    have h₃ : ‖m w‖ ≤ ‖l‖ * (inverseConst t q t * 1) := by
      rw [hw, cov_symm htq hn]
      exact (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    rw [h₁, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at h₃
    linarith
  · have hw : ∀ m : (Blocks t n → Bool) × Bool, |signWeight t n m| * ‖vector t q n m‖ ^ 2 ≤
        ((2 : ℝ) ^ Fintype.card (Blocks t n))⁻¹ / 4 * (1 + inverseConst t q t) ^ 2 := by
      intro m
      have h₁ : |signWeight t n m| = ((2 : ℝ) ^ Fintype.card (Blocks t n))⁻¹ / 4 := by
        have : |sgn m.2| = 1 := by cases m.2 <;> simp [sgn]
        rw [signWeight, abs_mul, this, one_mul, abs_of_pos (by positivity)]
      rw [h₁]
      have := vector_norm htq hn m
      gcongr
    refine (sum_le_sum fun m _ => hw m).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      spreadBound]
    push_cast
    field_simp
    norm_num

end

end DesignCount
