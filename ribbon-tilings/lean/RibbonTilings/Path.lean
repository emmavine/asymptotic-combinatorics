module

public import RibbonTilings.OpBound

/-!
# Particles on a path

`S` particles sit on distinct sites of the path `{1, …, N}`, all on sites of the same parity, and
each of them moves to a neighbouring site. Slater determinants of sines give a positive
eigenvector, hence a bound on the operator norm.
-/

@[expose] public section

open scoped Real
open Finset Matrix

namespace RibbonTilings

variable {N S : ℕ}

/-- Increasing configurations of `S` particles on `{1, …, N}`, all of parity `p`. -/
def confSet (N S : ℕ) (p : ℤ) : Finset (Fin S → ℤ) :=
  (Fintype.piFinset fun _ => Icc (1 : ℤ) N).filter fun x => StrictMono x ∧ ∀ i, x i % 2 = p

abbrev Conf (N S : ℕ) (p : ℤ) := {x // x ∈ confSet N S p}

lemma mem_confSet {p : ℤ} {x : Fin S → ℤ} :
    x ∈ confSet N S p ↔ (∀ i, 1 ≤ x i ∧ x i ≤ N) ∧ StrictMono x ∧ ∀ i, x i % 2 = p := by
  simp [confSet, Fintype.mem_piFinset]

/-- Every particle moves by one site. -/
def Adj (x y : Fin S → ℤ) : Prop := ∀ i, y i = x i + 1 ∨ y i = x i - 1

instance : DecidableRel (Adj (S := S)) := fun _ _ => by unfold Adj; infer_instance

lemma Adj.symm {x y : Fin S → ℤ} (h : Adj x y) : Adj y x := fun i => by
  rcases h i with e | e <;> omega

/-- The adjacency matrix of the particle system. -/
def pathMatrix (N S : ℕ) (x : Conf N S 1) (y : Conf N S 0) : ℝ := if Adj x.1 y.1 then 1 else 0

lemma pathMatrix_nonneg (x : Conf N S 1) (y : Conf N S 0) : 0 ≤ pathMatrix N S x y := by
  unfold pathMatrix; split_ifs <;> norm_num

noncomputable def angle (N : ℕ) : ℝ := π / (N + 1)

noncomputable def sineMatrix (N S : ℕ) (y : Fin S → ℤ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j => Real.sin (((j : ℕ) + 1) * angle N * y i)

/-- The eigenvalue. -/
noncomputable def lam (N S : ℕ) : ℝ := ∏ j : Fin S, 2 * Real.cos (((j : ℕ) + 1) * angle N)

lemma lam_pos (h : 2 * S ≤ N) : 0 < lam N S := by
  refine prod_pos fun j _ => mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · refine lt_of_lt_of_le (neg_lt_zero.2 (by positivity)) ?_
    unfold angle; positivity
  · have hj : (j : ℕ) + 1 ≤ S := j.isLt
    have h1 : (((j : ℕ) : ℝ) + 1) * 2 < N + 1 := by
      have : ((j : ℕ) + 1) * 2 < N + 1 := by omega
      exact_mod_cast this
    unfold angle
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

private lemma sine_step (a b c : ℝ) :
    Real.sin (a * (b + 1)) + Real.sin (a * (b - 1)) = 2 * Real.cos a * Real.sin (a * b) := by
  rw [mul_add, mul_sub, mul_one, Real.sin_add, Real.sin_sub]; ring

private lemma sin_boundary (m : ℕ) : Real.sin ((m : ℝ) * angle N * ((N : ℤ) + 1 : ℤ)) = 0 := by
  have h : (N : ℝ) + 1 ≠ 0 := by positivity
  have : (m : ℝ) * angle N * ((N : ℤ) + 1 : ℤ) = m * π := by
    unfold angle; push_cast; field_simp
  rw [this, Real.sin_nat_mul_pi]

/-- The eigenvector identity: summing the determinant over all moves multiplies it by `lam`. -/
lemma sum_det_moves {p q : ℤ} (hpq : p = 1 ∧ q = 0 ∨ p = 0 ∧ q = 1) (x : Conf N S p) :
    ∑ y : Conf N S q, (if Adj x.1 y.1 then (sineMatrix N S y.1).det else 0)
      = lam N S * (sineMatrix N S x.1).det := by
  classical
  obtain ⟨x, hx⟩ := x
  obtain ⟨hxI, hxm, hxp⟩ := mem_confSet.1 hx
  simp only
  -- the move encoded by `e`
  set mv : (Fin S → Bool) → (Fin S → ℤ) := fun e i => x i + if e i then 1 else -1 with hmv
  have expand : lam N S * (sineMatrix N S x).det = ∑ e : Fin S → Bool, (sineMatrix N S (mv e)).det := by
    have h1 : lam N S * (sineMatrix N S x).det
        = (Matrix.of fun (i j : Fin S) => ∑ b : Bool,
            Real.sin (((j : ℕ) + 1) * angle N * ((x i + if b then 1 else -1 : ℤ) : ℝ))).det := by
      unfold lam
      rw [← det_mul_row]
      congr 1
      ext i j
      simp only [sineMatrix, Matrix.of_apply, Fintype.sum_bool, if_true, Bool.false_eq_true,
        if_false]
      push_cast
      rw [← sub_eq_add_neg, sine_step _ _ 0]
    rw [h1]
    have h2 := (Matrix.detRowAlternating (R := ℝ) (n := Fin S)).toMultilinearMap.map_sum
      (fun (i : Fin S) (b : Bool) (j : Fin S) =>
        Real.sin (((j : ℕ) + 1) * angle N * ((x i + if b then 1 else -1 : ℤ) : ℝ)))
    have e1 : (fun i : Fin S => ∑ b : Bool, fun j : Fin S =>
          Real.sin (((j : ℕ) + 1) * angle N * ((x i + if b then 1 else -1 : ℤ) : ℝ)))
        = Matrix.of fun (i j : Fin S) => ∑ b : Bool,
          Real.sin (((j : ℕ) + 1) * angle N * ((x i + if b then 1 else -1 : ℤ) : ℝ)) := by
      funext i j
      simp [Finset.sum_apply]
    rw [e1] at h2
    exact h2
  rw [expand]
  have hgap : ∀ i j : Fin S, i < j → x i + 2 ≤ x j := by
    intro i j hij
    have h1 := hxm hij
    have h2 := hxp i
    have h3 := hxp j
    omega
  have mv_step : ∀ e i, mv e i = x i + 1 ∨ mv e i = x i - 1 := by
    intro e i
    simp only [hmv]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (by ring)
  -- moves leaving the set of configurations contribute zero
  have vanish : ∀ e, mv e ∉ confSet N S q → (sineMatrix N S (mv e)).det = 0 := by
    intro e he
    by_cases hbd : ∀ i, 1 ≤ mv e i ∧ mv e i ≤ N
    · have hpar : ∀ i, mv e i % 2 = q := by
        intro i
        have h1 := hxp i
        rcases mv_step e i with h | h <;> omega
      have hns : ¬ StrictMono (mv e) := fun h => he (mem_confSet.2 ⟨hbd, h, hpar⟩)
      have hmono : Monotone (mv e) := by
        intro i j hij
        rcases hij.lt_or_eq with h | h
        · have := hgap i j h
          rcases mv_step e i with h1 | h1 <;> rcases mv_step e j with h2 | h2 <;> omega
        · rw [h]
      have : ¬ Function.Injective (mv e) := fun h => hns (hmono.strictMono_of_injective h)
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 this
      refine det_zero_of_row_eq hne (funext fun k => ?_)
      simp only [sineMatrix, Matrix.of_apply, hij]
    · push Not at hbd
      obtain ⟨i, hi⟩ := hbd
      have h1 := hxI i
      have : mv e i = 0 ∨ mv e i = (N : ℤ) + 1 := by
        rcases mv_step e i with h | h <;>
          · by_cases h0 : 1 ≤ mv e i
            · have := hi h0; omega
            · omega
      refine det_eq_zero_of_row_eq_zero i fun j => ?_
      simp only [sineMatrix, Matrix.of_apply]
      rcases this with h | h <;> rw [h]
      · simp
      · have := sin_boundary (N := N) ((j : ℕ) + 1)
        push_cast at this ⊢
        exact this
  have inj : Function.Injective mv := by
    intro e e' h
    funext i
    have := congrFun h i
    simp only [hmv, add_right_inj] at this
    cases h1 : e i <;> cases h2 : e' i <;> simp [h1, h2] at this ⊢
  rw [← sum_filter_of_ne (s := univ) (p := fun e => mv e ∈ confSet N S q)
    (fun e _ h => by_contra fun hc => h (vanish e hc))]
  rw [← sum_filter]
  symm
  refine sum_bij' (fun e he => (⟨mv e, (mem_filter.1 he).2⟩ : Conf N S q))
    (fun y _ => fun i => decide (y.1 i = x i + 1)) (fun e he => ?_) (fun y hy => ?_)
    (fun e he => ?_) (fun y hy => ?_) (fun e he => rfl)
  · exact mem_filter.2 ⟨mem_univ _, fun i => mv_step e i⟩
  · have hA : Adj x y.1 := (mem_filter.1 hy).2
    have : mv (fun i => decide (y.1 i = x i + 1)) = y.1 := by
      funext i
      simp only [hmv, decide_eq_true_eq]
      split_ifs with h
      · exact h.symm
      · rcases hA i with h' | h'
        · exact absurd h' h
        · omega
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [this]; exact y.2
  · funext i
    have key : ∀ b : Bool, decide ((x i + if b then (1 : ℤ) else -1) = x i + 1) = b := by
      intro b; cases b <;> simp
    exact key (e i)
  · have hA : Adj x y.1 := (mem_filter.1 hy).2
    apply Subtype.ext
    funext i
    simp only [hmv, decide_eq_true_eq]
    split_ifs with h
    · exact h.symm
    · rcases hA i with h' | h'
      · exact absurd h' h
      · omega

/-- The determinant of sines has a sign which does not depend on the configuration. -/
lemma exists_sign (N S : ℕ) : ∃ σ : ℝ, ∀ (p : ℤ) (y : Conf N S p),
    0 < σ * (sineMatrix N S y.1).det := by
  classical
  set P : Fin S → Polynomial ℝ := fun j => Polynomial.Chebyshev.U ℝ ((j : ℕ) : ℤ) with hP
  set C : Matrix (Fin S) (Fin S) ℝ := Matrix.of fun i j => (P j).coeff i with hC
  have hdeg : ∀ j : Fin S, (P j).natDegree = j := by
    intro j
    simp [hP]
  have hCdet : C.det ≠ 0 := by
    rw [det_of_upperTriangular]
    · refine prod_ne_zero_iff.2 fun i _ => ?_
      have h1 : C i i = (P i).leadingCoeff := by
        simp only [hC, Matrix.of_apply, Polynomial.leadingCoeff, hdeg]
      rw [h1]
      simp [hP]
    · intro i j hij
      simp only [hC, Matrix.of_apply]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [hdeg]
      exact_mod_cast hij
  set s : ℝ := ∏ i : Fin S, ∏ _j ∈ Ioi i, (-1 : ℝ) with hs
  refine ⟨C.det * s, fun p y => ?_⟩
  obtain ⟨y, hy⟩ := y
  obtain ⟨hyI, hym, -⟩ := mem_confSet.1 hy
  simp only
  have hang : 0 < angle N := by unfold angle; positivity
  have hrange : ∀ i, angle N * y i ∈ Set.Ioo 0 π := by
    intro i
    obtain ⟨h1, h2⟩ := hyI i
    have h1' : (1 : ℝ) ≤ y i := by exact_mod_cast h1
    have h2' : (y i : ℝ) ≤ N := by exact_mod_cast h2
    refine ⟨mul_pos hang (by linarith), ?_⟩
    have h3 : angle N * ((N : ℝ) + 1) = π := by
      unfold angle; field_simp
    nlinarith
  set v : Fin S → ℝ := fun i => Real.cos (angle N * y i) with hv
  have hM : sineMatrix N S y
      = Matrix.of fun i j => Real.sin (angle N * y i) * (Matrix.of fun i j => (P j).eval (v i)) i j := by
    ext i j
    simp only [sineMatrix, Matrix.of_apply, hP, hv]
    rw [mul_comm (Real.sin _), Polynomial.Chebyshev.U_real_cos]
    push_cast
    ring_nf
  have hdet : (sineMatrix N S y).det
      = (∏ i, Real.sin (angle N * y i)) * ((vandermonde v).det * C.det) := by
    rw [hM, det_mul_column,
      eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v P
        (fun j => (hdeg j).le), det_mul]
  have hV : 0 < s * (vandermonde v).det := by
    rw [det_vandermonde, hs, ← prod_mul_distrib]
    refine prod_pos fun i _ => ?_
    rw [← prod_mul_distrib]
    refine prod_pos fun j hj => ?_
    have hij : y i < y j := hym (mem_Ioi.1 hj)
    have hij' : angle N * y i < angle N * y j :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hij) hang
    have : v j < v i := Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self (hrange i))
      (Set.Ioo_subset_Icc_self (hrange j)) hij'
    linarith
  have hsin : 0 < ∏ i, Real.sin (angle N * y i) :=
    prod_pos fun i _ => Real.sin_pos_of_mem_Ioo (hrange i)
  have hC2 : 0 < C.det * C.det := mul_self_pos.2 hCdet
  rw [hdet]
  have : C.det * s * ((∏ i, Real.sin (angle N * y i)) * ((vandermonde v).det * C.det))
      = (C.det * C.det) * (∏ i, Real.sin (angle N * y i)) * (s * (vandermonde v).det) := by ring
  rw [this]
  exact mul_pos (mul_pos hC2 hsin) hV

/-- The operator norm of the particle system on a path is at most the product of the `S`
largest numbers `2 cos (π j / (N + 1))`. -/
theorem opBound_pathMatrix (h : 2 * S ≤ N) : OpBound (pathMatrix N S) (lam N S) := by
  obtain ⟨σ, hσ⟩ := exists_sign N S
  have eig : ∀ {p q : ℤ} (_ : p = 1 ∧ q = 0 ∨ p = 0 ∧ q = 1) (x : Conf N S p),
      ∑ y : Conf N S q, (if Adj x.1 y.1 then (1 : ℝ) else 0) * (σ * (sineMatrix N S y.1).det)
        = lam N S * (σ * (sineMatrix N S x.1).det) := by
    intro p q hpq x
    rw [mul_left_comm, ← sum_det_moves hpq x, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  refine opBound_of_schur _ pathMatrix_nonneg (fun x => σ * (sineMatrix N S x.1).det)
    (fun y => σ * (sineMatrix N S y.1).det) (hσ 1) (hσ 0) _ (lam_pos h).le
    (fun x => (eig (Or.inl ⟨rfl, rfl⟩) x).le) (fun y => ?_)
  refine le_trans (le_of_eq ?_) (eig (Or.inr ⟨rfl, rfl⟩) y).le
  refine sum_congr rfl fun x _ => ?_
  unfold pathMatrix
  by_cases hA : Adj x.1 y.1
  · rw [if_pos hA, if_pos hA.symm]
  · rw [if_neg hA, if_neg fun h => hA h.symm]

end RibbonTilings
