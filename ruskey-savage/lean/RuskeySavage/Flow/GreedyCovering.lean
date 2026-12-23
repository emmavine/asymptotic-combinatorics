module

public import Mathlib

@[expose] public section

/-!
# Representatives: the covering argument, and functions of a symmetric matrix
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Successive corrections: all points reachable from `0` in at most `k` steps of size `s` along
`± a v`. -/
noncomputable def reach (a : ι → ι → ℝ) (s : ℝ) : ℕ → Finset (ι → ℝ)
  | 0 => {0}
  | k + 1 => reach a s k ∪ Finset.image
      (fun p : (ι → ℝ) × ι × Bool => fun u => p.1 u + (if p.2.2 then s else -s) * a p.2.1 u)
      (reach a s k ×ˢ (univ : Finset (ι × Bool)))

lemma card_reach (a : ι → ι → ℝ) (s : ℝ) (k : ℕ) :
    (reach a s k).card ≤ (2 * Fintype.card ι + 1) ^ k := by
  classical
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach, pow_succ]
    refine (card_union_le _ _).trans ?_
    refine le_trans (Nat.add_le_add le_rfl card_image_le) ?_
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
    have := Nat.mul_le_mul_right (2 * Fintype.card ι + 1) ih
    refine le_trans (le_of_eq (by ring)) this

/-- **Covering.** All evaluations `⟨a v, f⟩` of a vector of norm at most `R` are approximated within `ε`
by a member of a set of size `(2 |ι| + 1) ^ ⌊R² l / ε²⌋`, of norm at most `2R`. -/
theorem covering (a : ι → ι → ℝ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε)
    (ha : ∀ v, ∑ u, a v u ^ 2 ≤ l) (R2 : ℝ) (f : ι → ℝ) (hf : ∑ u, f u ^ 2 ≤ R2) :
    ∃ φ ∈ reach a (ε / l) ⌊R2 * l / ε ^ 2⌋₊,
      (∀ v, |∑ u, a v u * φ u - ∑ u, a v u * f u| ≤ ε) ∧ ∑ u, φ u ^ 2 ≤ 4 * R2 := by
  classical
  set m := ⌊R2 * l / ε ^ 2⌋₊ with hm
  set d : (ι → ℝ) → ℝ := fun φ => ∑ u, (φ u - f u) ^ 2 with hd
  set good : (ι → ℝ) → Prop := fun φ => ∀ v, |∑ u, a v u * φ u - ∑ u, a v u * f u| ≤ ε with hgood
  have key : ∀ k, ∃ φ ∈ reach a (ε / l) k,
      (good φ ∧ d φ ≤ d 0) ∨ d φ ≤ d 0 - k * (ε ^ 2 / l) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [reach], Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨φ, hφ, h⟩ := ih
      have hsub : reach a (ε / l) k ⊆ reach a (ε / l) (k + 1) := by
        rw [reach]; exact subset_union_left
      by_cases hg : good φ
      · refine ⟨φ, hsub hφ, Or.inl ⟨hg, ?_⟩⟩
        rcases h with h | h
        · exact h.2
        · have : 0 ≤ (k : ℝ) * (ε ^ 2 / l) := by positivity
          linarith
      have hdk : d φ ≤ d 0 - k * (ε ^ 2 / l) := by
        rcases h with h | h
        exacts [absurd h.1 hg, h]
      simp only [hgood, not_forall, not_le] at hg
      obtain ⟨v, hv⟩ := hg
      set e := ∑ u, a v u * φ u - ∑ u, a v u * f u with he
      obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then ε / l else -(ε / l)) * e = -(ε / l * |e|) := by
        rcases le_total 0 e with h0 | h0
        · exact ⟨false, by rw [abs_of_nonneg h0]; simp⟩
        · exact ⟨true, by rw [abs_of_nonpos h0]; simp⟩
      set σ : ℝ := if b then ε / l else -(ε / l) with hσ
      have hσ2 : σ ^ 2 = (ε / l) ^ 2 := by rw [hσ]; split_ifs <;> ring
      refine ⟨fun u => φ u + σ * a v u, ?_, Or.inr ?_⟩
      · rw [reach]
        refine mem_union_right _ (mem_image.2 ⟨(φ, v, b), mem_product.2 ⟨hφ, mem_univ _⟩, rfl⟩)
      have h1 : d (fun u => φ u + σ * a v u) = d φ + 2 * (σ * e) + σ ^ 2 * ∑ u, a v u ^ 2 := by
        have : e = ∑ u, a v u * (φ u - f u) := by
          rw [he, ← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring
        rw [this]
        simp only [hd, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => by ring
      have h2 : σ ^ 2 * ∑ u, a v u ^ 2 ≤ ε ^ 2 / l := by
        rw [hσ2]
        refine (mul_le_mul_of_nonneg_left (ha v) (sq_nonneg _)).trans_eq ?_
        field_simp
      have h3 : ε ^ 2 / l ≤ ε / l * |e| := by
        rw [div_mul_eq_mul_div, sq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv.le hε.le) hl.le
      rw [h1, hb]
      push_cast
      linarith
  have hd0 : d 0 ≤ R2 := by simpa [hd] using hf
  have hfin : ∃ φ ∈ reach a (ε / l) m, good φ ∧ d φ ≤ d 0 := by
    obtain ⟨φ, hφ, h⟩ := key m
    rcases h with h | h
    · exact ⟨φ, hφ, h⟩
    by_cases hg : good φ
    · refine ⟨φ, hφ, hg, le_trans h ?_⟩
      have : 0 ≤ (m : ℝ) * (ε ^ 2 / l) := by positivity
      linarith
    -- one more correction would give a negative distance
    exfalso
    simp only [hgood, not_forall, not_le] at hg
    obtain ⟨v, hv⟩ := hg
    have h1 : (∑ u, a v u * (φ u - f u)) ^ 2 ≤ (∑ u, a v u ^ 2) * d φ :=
      sum_mul_sq_le_sq_mul_sq univ (a v) (fun u => φ u - f u)
    have h2 : ∑ u, a v u * (φ u - f u) = ∑ u, a v u * φ u - ∑ u, a v u * f u := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring
    have h3 : ε ^ 2 < (∑ u, a v u * (φ u - f u)) ^ 2 := by
      rw [h2, ← sq_abs (_ - _)]
      exact pow_lt_pow_left₀ hv hε.le two_ne_zero
    have hdφ : 0 ≤ d φ := sum_nonneg fun _ _ => sq_nonneg _
    have h4 : ε ^ 2 < l * d φ := h3.trans_le (h1.trans (mul_le_mul_of_nonneg_right (ha v) hdφ))
    have h5 : R2 * l / ε ^ 2 < m + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at h5
    have h6 : l * d φ ≤ l * (R2 - m * (ε ^ 2 / l)) :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    have h7 : l * (R2 - m * (ε ^ 2 / l)) = l * R2 - m * ε ^ 2 := by field_simp
    nlinarith
  obtain ⟨φ, hφ, hg, hdφ⟩ := hfin
  refine ⟨φ, hφ, hg, ?_⟩
  have h1 : ∑ u, φ u ^ 2 ≤ 2 * d φ + 2 * ∑ u, f u ^ 2 := by
    simp only [hd, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun u _ => by nlinarith [sq_nonneg (φ u - 2 * f u)]
  linarith

/-! ## Functions of a symmetric matrix, through an orthogonal diagonalisation -/

variable {U : Matrix ι ι ℝ}

/-- `U diag(h) Uᵀ`. -/
def Mf (U : Matrix ι ι ℝ) (h : ι → ℝ) : Matrix ι ι ℝ := U * diagonal h * Uᵀ

lemma Mf_mul (hU : Uᵀ * U = 1) (h g : ι → ℝ) : Mf U h * Mf U g = Mf U (fun i => h i * g i) := by
  unfold Mf
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

lemma Mf_one (hU : U * Uᵀ = 1) : Mf U (fun _ => 1) = 1 := by
  unfold Mf; rw [diagonal_one, Matrix.mul_one, hU]

lemma Mf_pow (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (h : ι → ℝ) (j : ℕ) :
    Mf U h ^ j = Mf U (fun i => h i ^ j) := by
  induction j with
  | zero => simp [Mf_one hU']
  | succ j ih => rw [pow_succ, ih, Mf_mul hU]; simp only [← pow_succ]

lemma Mf_transpose (h : ι → ℝ) : (Mf U h)ᵀ = Mf U h := by
  unfold Mf
  rw [transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

lemma sum_mulVec_mul (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    ∑ i, (B *ᵥ x) i * y i = ∑ i, x i * (Bᵀ *ᵥ y) i := by
  have h := dotProduct_mulVec x Bᵀ y
  rw [vecMul_transpose] at h
  exact h.symm

/-- `‖B x‖² = ⟨x, Bᵀ B x⟩`. -/
lemma sum_mulVec_sq (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, (B *ᵥ x) i ^ 2 = ∑ i, x i * ((Bᵀ * B) *ᵥ x) i := by
  simp only [sq]
  rw [sum_mulVec_mul, mulVec_mulVec]

/-- Coordinates of `x` in the eigenbasis. -/
lemma sum_Mf_form (h : ι → ℝ) (x : ι → ℝ) :
    ∑ i, x i * (Mf U h *ᵥ x) i = ∑ i, h i * (Uᵀ *ᵥ x) i ^ 2 := by
  have e : Mf U h *ᵥ x = U *ᵥ (diagonal h *ᵥ (Uᵀ *ᵥ x)) := by
    unfold Mf; rw [mulVec_mulVec, mulVec_mulVec]
  rw [e]
  have := sum_mulVec_mul Uᵀ x (diagonal h *ᵥ (Uᵀ *ᵥ x))
  rw [transpose_transpose] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

lemma sum_Mf_sq (hU : Uᵀ * U = 1) (h : ι → ℝ) (x : ι → ℝ) :
    ∑ i, (Mf U h *ᵥ x) i ^ 2 = ∑ i, h i ^ 2 * (Uᵀ *ᵥ x) i ^ 2 := by
  rw [sum_mulVec_sq, Mf_transpose, Mf_mul hU, sum_Mf_form]
  simp only [← sq]

lemma sum_sq_coord (hU : U * Uᵀ = 1) (x : ι → ℝ) : ∑ i, (Uᵀ *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  rw [sum_mulVec_sq, transpose_transpose, hU, one_mulVec]
  simp only [sq]

lemma sum_Mf_sq_le (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (h : ι → ℝ) {c : ℝ}
    (hh : ∀ i, h i ^ 2 ≤ c) (x : ι → ℝ) :
    ∑ i, (Mf U h *ᵥ x) i ^ 2 ≤ c * ∑ i, x i ^ 2 := by
  rw [sum_Mf_sq hU, ← sum_sq_coord hU' x, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh i) (sq_nonneg _)

/-- A real symmetric matrix is `U diag(λ) Uᵀ` with `U` orthogonal. -/
lemma exists_diag (A : Matrix ι ι ℝ) (hA : Aᵀ = A) :
    ∃ (U : Matrix ι ι ℝ) (lam : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = Mf U lam := by
  have h : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, hA]
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := Unitary.coe_mul_star_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Mf, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using this

end Combined.Flow
