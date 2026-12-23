module

public import Mathlib

@[expose] public section

/-!
# Two facts of linear algebra used in the lemma on deficit and concentration

* `frobenius_le_rank`: `‖C‖² - ‖C Cᵀ‖² / 4 ≤ rank C`.
* `rank_add_le`: the ranks of three blocks with pairwise orthogonal columns add up.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Reserve

open Finset Matrix

variable {m p q r : Type*} [Fintype m] [Fintype p] [Fintype q] [Fintype r] [DecidableEq m]
  [DecidableEq p] [DecidableEq q] [DecidableEq r]

theorem frobenius_le_rank (C : Matrix m p ℝ) :
    ∑ y, ∑ w, C y w ^ 2 - (∑ y, ∑ y', (∑ w, C y w * C y' w) ^ 2) / 4 ≤ (C.rank : ℝ) := by
  set Q := C * Cᵀ with hQ
  have hH : Q.IsHermitian := by
    rw [hQ, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_conjTranspose_self C
  have h1 : ∑ y, ∑ w, C y w ^ 2 = ∑ i, hH.eigenvalues i := by
    have h := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h
    rw [← h]
    simp only [trace, Matrix.diag_apply, sq]
    rfl
  have h2 : ∑ y, ∑ y', (∑ w, C y w * C y' w) ^ 2 = ∑ i, hH.eigenvalues i ^ 2 := by
    have e1 : ∑ y, ∑ y', (∑ w, C y w * C y' w) ^ 2 = trace (Q * Q) := by
      have hsym : ∀ y y', Q y' y = Q y y' := fun y y' => by
        change ∑ k, C y' k * C y k = ∑ k, C y k * C y' k
        exact sum_congr rfl fun k _ => mul_comm _ _
      simp only [trace, Matrix.diag_apply]
      refine sum_congr rfl fun y _ => ?_
      change _ = ∑ y', Q y y' * Q y' y
      refine sum_congr rfl fun y' _ => ?_
      rw [hsym y y', sq]
      rfl
    rw [e1]
    set U := hH.eigenvectorUnitary with hU
    set D : Matrix m m ℝ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
    have hs : Q = Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U D := hH.spectral_theorem
    have htr : ∀ X : Matrix m m ℝ, trace (Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U X) = trace X := by
      intro X
      rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    conv_lhs => rw [hs, ← map_mul, htr, hD, diagonal_mul_diagonal, trace_diagonal]
    exact sum_congr rfl fun i _ => by simp [sq]
  have h3 : (C.rank : ℝ) = ∑ i, if hH.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    rw [sum_boole, ← rank_self_mul_transpose C, ← hQ, hH.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
  rw [h1, h2, h3, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · nlinarith [sq_nonneg (hH.eigenvalues i - 2)]
  · rw [not_not] at h; rw [h]; norm_num

lemma dot_range_eq_zero {A : Matrix m p ℝ} {B : Matrix m q ℝ} (h : Aᵀ * B = 0) (x : p → ℝ)
    (y : q → ℝ) : (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
  have : Bᵀ * A = 0 := by
    have := congrArg Matrix.transpose h
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  rw [this, zero_mulVec, zero_dotProduct]

theorem rank_add_le (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix m r ℝ) (hAB : Aᵀ * B = 0)
    (hAC : Aᵀ * C = 0) (hBC : Bᵀ * C = 0) :
    A.rank + B.rank + C.rank ≤ Fintype.card m := by
  set RA := LinearMap.range A.mulVecLin with hRA
  set RB := LinearMap.range B.mulVecLin with hRB
  set RC := LinearMap.range C.mulVecLin with hRC
  have h1 : RA ⊓ RB = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [mulVecLin_apply] at hx hy
    have := dot_range_eq_zero hAB x y
    rw [hx, hy] at this
    exact dotProduct_self_eq_zero.1 this
  have h2 : (RA ⊔ RB) ⊓ RC = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv, ⟨z, hz⟩⟩
    obtain ⟨a, ⟨x, hx⟩, b, ⟨y, hy⟩, hab⟩ := Submodule.mem_sup.1 hv
    rw [mulVecLin_apply] at hx hy hz
    have e1 := dot_range_eq_zero hAC x z
    have e2 := dot_range_eq_zero hBC y z
    rw [hx, hz] at e1
    rw [hy, hz] at e2
    have : v ⬝ᵥ v = 0 := by
      conv_lhs => arg 1; rw [← hab]
      rw [add_dotProduct, e1, e2, add_zero]
    exact dotProduct_self_eq_zero.1 this
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq RA RB
  have d2 := Submodule.finrank_sup_add_finrank_inf_eq (RA ⊔ RB) RC
  rw [h1, finrank_bot, add_zero] at d1
  rw [h2, finrank_bot, add_zero] at d2
  have d3 := Submodule.finrank_le (RA ⊔ RB ⊔ RC)
  rw [Module.finrank_pi] at d3
  change Module.finrank ℝ RA + Module.finrank ℝ RB + Module.finrank ℝ RC ≤ Fintype.card m
  omega

end Combined.Reserve

namespace Combined.Reserve

open Finset

/-- The sign rule bounds the Frobenius norm of `C Cᵀ`. -/
theorem gram_le {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (C : Matrix m p ℝ) (hrow : ∀ y, ∑ w, C y w ^ 2 ≤ 1)
    (hsign : ∀ y y' w w', y ≠ y' → w ≠ w' → C y w * C y' w * (C y w' * C y' w') ≤ 0) :
    ∑ y, ∑ y', (∑ w, C y w * C y' w) ^ 2 ≤
      (∑ y, ∑ w, C y w ^ 2) + ∑ w, (∑ y, C y w ^ 2) ^ 2 - ∑ y, ∑ w, C y w ^ 4 := by
  have key : ∀ y, ∑ y', (∑ w, C y w * C y' w) ^ 2 ≤
      (∑ w, C y w ^ 2) + (∑ y', ∑ w, C y w ^ 2 * C y' w ^ 2) - ∑ w, C y w ^ 4 := by
    intro y
    have hdiag : (∑ w, C y w * C y w) ^ 2 ≤ ∑ w, C y w ^ 2 := by
      have e : ∑ w, C y w * C y w = ∑ w, C y w ^ 2 := sum_congr rfl fun w _ => (sq _).symm
      have h0 : 0 ≤ ∑ w, C y w ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      rw [e, sq]
      exact mul_le_of_le_one_left h0 (hrow y)
    have hoff : ∀ y' ∈ univ.erase y, (∑ w, C y w * C y' w) ^ 2 ≤ ∑ w, C y w ^ 2 * C y' w ^ 2 := by
      intro y' hy'
      have hne : y ≠ y' := (ne_of_mem_erase hy').symm
      rw [sq, sum_mul_sum]
      refine sum_le_sum fun w _ => ?_
      rw [← sum_erase_add _ _ (mem_univ w)]
      have : ∑ w' ∈ univ.erase w, C y w * C y' w * (C y w' * C y' w') ≤ 0 :=
        sum_nonpos fun w' hw' => hsign y y' w w' hne (ne_of_mem_erase hw').symm
      have e : C y w * C y' w * (C y w * C y' w) = C y w ^ 2 * C y' w ^ 2 := by ring
      linarith
    have e4 : ∑ w, C y w ^ 2 * C y w ^ 2 = ∑ w, C y w ^ 4 := sum_congr rfl fun w _ => by ring
    rw [← sum_erase_add univ (fun y' => (∑ w, C y w * C y' w) ^ 2) (mem_univ y),
      ← sum_erase_add univ (fun y' => ∑ w, C y w ^ 2 * C y' w ^ 2) (mem_univ y), e4]
    have := sum_le_sum hoff
    linarith
  refine (sum_le_sum fun y _ => key y).trans (le_of_eq ?_)
  rw [sum_sub_distrib, sum_add_distrib]
  congr 2
  have : ∀ w, (∑ y, C y w ^ 2) ^ 2 = ∑ y, ∑ y', C y w ^ 2 * C y' w ^ 2 := fun w => by
    rw [sq, sum_mul_sum]
  simp only [this]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]

end Combined.Reserve
