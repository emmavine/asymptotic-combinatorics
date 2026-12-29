module

public import Decomp.Large.Statement

@[expose] public section

/-!
# Graphs close to the host

If the walk of `S` is close to the walk of the host as a quadratic form, the block of `S` has nearly the same gap and nearly the same local norms.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Matrix Realization Decomp.Thin Decomp.Extract

variable {V : Type} [Fintype V] [DecidableEq V]

lemma walk_adjM (S : SimpleGraph V) (u : ℕ) (x y : V) : walkMatrix S u x y = adjM S x y / u := by
  unfold walkMatrix adjM ones
  by_cases h : S.Adj x y <;> simp [h]

lemma walk0 (S : SimpleGraph V) (u : ℕ) (x y : V) : 0 ≤ walkMatrix S u x y := by
  rw [walk_adjM]; exact div_nonneg (ones_nonneg _ _ _) (Nat.cast_nonneg _)

/-- The rows of the walk on the other side. -/
lemma walk_row {S : SimpleGraph V} {u : ℕ} {I J : Finset V} (hS : Shape S I J) (hu : IsRegular S u) (u0 : 0 < u) {x : V} (hx : x ∈ I) :
    ∑ y ∈ J, walkMatrix S u x y = 1 := by
  have h1 := Reserve.sum_ones_row S.Adj x
  have h2 : ({y | S.Adj x y} : Set V).ncard = u := hu x
  rw [h2] at h1
  have h3 : ∑ y ∈ J, walkMatrix S u x y = ∑ y, walkMatrix S u x y := sum_subset (subset_univ J) fun y _ hy => by
    unfold walkMatrix; exact if_neg fun c => hy ((hS.side c).1 hx)
  rw [h3]
  simp only [walk_adjM, ← sum_div]
  have h4 : ∑ y, adjM S x y = u := h1
  rw [h4, div_self (by exact_mod_cast u0.ne')]

lemma walk_col {S : SimpleGraph V} {u : ℕ} {I J : Finset V} (hS : Shape S I J) (hu : IsRegular S u) (u0 : 0 < u) {y : V} (hy : y ∈ J) :
    ∑ x ∈ I, walkMatrix S u x y = 1 := by
  have h1 := Reserve.sum_ones_row S.Adj y
  have h2 : ({x | S.Adj y x} : Set V).ncard = u := hu y
  rw [h2] at h1
  have h3 : ∑ x ∈ I, walkMatrix S u x y = ∑ x, walkMatrix S u x y := sum_subset (subset_univ I) fun x _ hx => by
    unfold walkMatrix; exact if_neg fun c => hx ((hS.side c).2 hy)
  rw [h3]
  have h4 : ∀ x, walkMatrix S u x y = adjM S y x / u := fun x => by
    rw [walk_adjM]; congr 1; conv_lhs => rw [← adjM_symm S, transpose_apply]
  simp only [h4, ← sum_div]
  have h5 : ∑ x, adjM S y x = u := h1
  rw [h5, div_self (by exact_mod_cast u0.ne')]

/-- The energy of a block in terms of the bilinear form. -/
lemma block_energy {W : V → V → ℝ} {I J : Finset V} (hr : ∀ x ∈ I, ∑ y ∈ J, W x y = 1) (hc : ∀ y ∈ J, ∑ x ∈ I, W x y = 1) (f g : V → ℝ) :
    ∑ x ∈ I, ∑ y ∈ J, W x y * (f x - g y) ^ 2 = ∑ x ∈ I, f x ^ 2 + ∑ y ∈ J, g y ^ 2 - 2 * ∑ x ∈ I, ∑ y ∈ J, W x y * f x * g y := by
  have e1 : ∑ x ∈ I, ∑ y ∈ J, W x y * f x ^ 2 = ∑ x ∈ I, f x ^ 2 := sum_congr rfl fun x hx => by rw [← sum_mul, hr x hx, one_mul]
  have e2 : ∑ x ∈ I, ∑ y ∈ J, W x y * g y ^ 2 = ∑ y ∈ J, g y ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun y hy => by rw [← sum_mul, hc y hy, one_mul]
  rw [← e1, ← e2, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- Bound of the bilinear form from the quadratic form of a symmetric matrix. -/
lemma bilinear_of_quadratic {X : Matrix V V ℝ} (hX : Xᵀ = X) {δ : ℝ} (h : ∀ f, |qf X f| ≤ δ * ∑ x, f x ^ 2) (S T : Finset V) (f g : V → ℝ) :
    |∑ x ∈ S, ∑ y ∈ T, X x y * f x * g y| ≤ δ / 2 * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  classical
  set F : V → ℝ := fun x => if x ∈ S then f x else 0 with hF
  set H : V → ℝ := fun x => if x ∈ T then g x else 0 with hH
  have ent : ∀ x y, X x y = X y x := fun x y => by conv_lhs => rw [← hX, transpose_apply]
  have e1 : ∑ x ∈ S, ∑ y ∈ T, X x y * f x * g y = ∑ x, ∑ y, X x y * (F x * H y) := by
    rw [← sum_subset (subset_univ S) fun x _ hx => sum_eq_zero fun y _ => by simp [hF, hx]]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset (subset_univ T) fun y _ hy => by simp [hH, hy]]
    exact sum_congr rfl fun y hy => by simp [hF, hH, hx, hy]; ring
  have e2 : ∑ x ∈ S, f x ^ 2 = ∑ x, F x ^ 2 := by simp [hF, ite_pow]
  have e3 : ∑ x ∈ T, g x ^ 2 = ∑ x, H x ^ 2 := by simp [hH, ite_pow]
  have sw : ∑ x, ∑ y, X x y * (H x * F y) = ∑ x, ∑ y, X x y * (F x * H y) := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ent]; ring
  have pol : 4 * ∑ x, ∑ y, X x y * (F x * H y) = qf X (fun x => F x + H x) - qf X fun x => F x - H x := by
    have h1 : qf X (fun x => F x + H x) - qf X (fun x => F x - H x) = 2 * ∑ x, ∑ y, X x y * (F x * H y) + 2 * ∑ x, ∑ y, X x y * (H x * F y) := by
      rw [qf_eq, qf_eq, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [h1, sw]; ring
  have par : ∑ x, (F x + H x) ^ 2 + ∑ x, (F x - H x) ^ 2 = 2 * (∑ x, F x ^ 2 + ∑ x, H x ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have a1 := h fun x => F x + H x
  have a2 := h fun x => F x - H x
  rw [e1, e2, e3]
  have a3 := abs_sub (qf X fun x => F x + H x) (qf X fun x => F x - H x)
  rw [← pol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at a3
  have a4 : δ * ∑ x, (F x + H x) ^ 2 + δ * ∑ x, (F x - H x) ^ 2 = 2 * δ * (∑ x, F x ^ 2 + ∑ x, H x ^ 2) := by rw [← mul_add, par]; ring
  linarith

/-- From the sum form to the product form of a norm bound. -/
lemma localNorm_of_sum {W : V → V → ℝ} {S T : Finset V} {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ f g : V → ℝ, |∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y| ≤ β / 2 * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2)) : LocalNormLE W S T β := by
  intro f g
  set A := ∑ x ∈ S, f x ^ 2 with hA
  set B := ∑ y ∈ T, g y ^ 2 with hB
  set Z := ∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y with hZ
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  -- scaling
  have key : ∀ s : ℝ, 0 < s → |Z| ≤ β / 2 * (s ^ 2 * A + (s⁻¹) ^ 2 * B) := by
    intro s hs
    have h1 := h (fun x => s * f x) fun y => s⁻¹ * g y
    have e1 : ∑ x ∈ S, ∑ y ∈ T, W x y * (s * f x) * (s⁻¹ * g y) = Z :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => by field_simp
    simp only [mul_pow, ← mul_sum] at h1
    rwa [e1] at h1
  have z0 : Z ^ 2 = |Z| ^ 2 := (sq_abs _).symm
  rcases A0.eq_or_lt with hA0 | hA0
  · -- `f = 0` on `S`
    have : ∀ x ∈ S, f x = 0 := fun x hx => by
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hA0.symm x hx
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hz : Z = 0 := sum_eq_zero fun x hx => sum_eq_zero fun y _ => by rw [this x hx]; ring
    rw [hz, ← hA0]; simp
  rcases B0.eq_or_lt with hB0 | hB0
  · have : ∀ x ∈ T, g x = 0 := fun x hx => by
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hB0.symm x hx
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hz : Z = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y hy => by rw [this y hy]; ring
    rw [hz, ← hB0]; simp
  · set r := √(√B / √A) with hr
    have sA := Real.sqrt_pos.2 hA0
    have sB := Real.sqrt_pos.2 hB0
    have r0 : 0 < r := Real.sqrt_pos.2 (div_pos sB sA)
    have h1 := key r r0
    have r2 : r ^ 2 = √B / √A := Real.sq_sqrt (div_pos sB sA).le
    have a1 : √A * √A = A := Real.mul_self_sqrt A0
    have b1 : √B * √B = B := Real.mul_self_sqrt B0
    have e2 : r ^ 2 * A + (r⁻¹) ^ 2 * B = 2 * (√A * √B) := by
      rw [inv_pow, r2]
      nth_rw 2 [← a1]
      nth_rw 3 [← b1]
      field_simp; ring
    rw [e2] at h1
    have h2 : |Z| ≤ β * (√A * √B) := by linarith
    rw [z0]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (le_of_eq ?_)
    calc (β * (√A * √B)) ^ 2 = β ^ 2 * (√A * √A) * (√B * √B) := by ring
      _ = _ := by rw [a1, b1]

/-- From the product form to the sum form. -/
lemma sum_of_localNorm {W : V → V → ℝ} {S T : Finset V} {β : ℝ} (hβ : 0 ≤ β) (h : LocalNormLE W S T β) (f g : V → ℝ) :
    |∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y| ≤ β / 2 * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  have h1 := h f g
  have A0 : 0 ≤ ∑ x ∈ S, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have B0 : 0 ≤ ∑ y ∈ T, g y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq (h1.trans ?_) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg (∑ x ∈ S, f x ^ 2 - ∑ y ∈ T, g y ^ 2))]

section Close

variable {G S : SimpleGraph V} {d u : ℕ} {I J : Finset V} {δ : ℝ}

/-- The difference of the walks. -/
lemma near_bilinear (h : IsNear G d S u δ) (A B : Finset V) (f g : V → ℝ) :
    |∑ x ∈ A, ∑ y ∈ B, walkMatrix S u x y * f x * g y - ∑ x ∈ A, ∑ y ∈ B, walkMatrix G d x y * f x * g y| ≤
      δ / 2 * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2) := by
  set X : Matrix V V ℝ := (u : ℝ)⁻¹ • adjM S - (d : ℝ)⁻¹ • adjM G with hX
  have sX : Xᵀ = X := by rw [hX, transpose_sub, transpose_smul, transpose_smul, adjM_symm, adjM_symm]
  have h1 := bilinear_of_quadratic sX (δ := δ) (fun f => by
    rw [hX, qf_sub, qf_smul, qf_smul, inv_mul_eq_div, inv_mul_eq_div]; exact h f) A B f g
  convert h1 using 2
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [walk_adjM, walk_adjM, hX, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring

lemma near_gap (h : IsNear G d S u δ) (hG : Shape G I J) (hGr : IsRegular G d) (d0 : 0 < d) (hS : Shape S I J) (hSr : IsRegular S u) (u0 : 0 < u) {γ : ℝ}
    (hγ : HasBlockGap (walkMatrix G d) I J γ) : HasBlockGap (walkMatrix S u) I J (γ - δ) := by
  intro f g
  obtain ⟨m, hm⟩ := hγ f g
  refine ⟨m, ?_⟩
  have shift : ∀ W : V → V → ℝ, ∑ x ∈ I, ∑ y ∈ J, W x y * (f x - g y) ^ 2 = ∑ x ∈ I, ∑ y ∈ J, W x y * ((f x - m) - (g y - m)) ^ 2 := fun W =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [shift] at hm ⊢
  rw [block_energy (fun x hx => walk_row hG hGr d0 hx) (fun y hy => walk_col hG hGr d0 hy)] at hm
  rw [block_energy (fun x hx => walk_row hS hSr u0 hx) (fun y hy => walk_col hS hSr u0 hy)]
  have h1 := (abs_le.1 (near_bilinear h I J (fun x => f x - m) fun y => g y - m)).2
  rw [sub_mul]
  linarith

lemma near_local (h : IsNear G d S u δ) (hδ : 0 ≤ δ) {A B : Finset V} {β : ℝ} (hβ : 0 ≤ β) (hl : LocalNormLE (walkMatrix G d) A B β) :
    LocalNormLE (walkMatrix S u) A B (β + δ) := by
  refine localNorm_of_sum (add_nonneg hβ hδ) fun f g => ?_
  have h1 := near_bilinear h A B f g
  have h2 := sum_of_localNorm hβ hl f g
  have h3 := abs_sub_abs_le_abs_sub (∑ x ∈ A, ∑ y ∈ B, walkMatrix S u x y * f x * g y) (∑ x ∈ A, ∑ y ∈ B, walkMatrix G d x y * f x * g y)
  have : (β + δ) / 2 * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2) = β / 2 * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2) + δ / 2 * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2) := by ring
  linarith

end Close

end Decomp.Large
