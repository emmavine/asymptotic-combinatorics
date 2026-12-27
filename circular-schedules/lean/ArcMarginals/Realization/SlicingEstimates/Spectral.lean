module

public import ArcMarginals.Realization.SlicingEstimates.Walk

@[expose] public section

/-!
# The slow space of the walk
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {W : α → β → ℝ}

/-- Dirichlet form of the walk. -/
noncomputable def Q1 (W : α → β → ℝ) (g : α ⊕ β → ℝ) : ℝ := Qf (placeWalk W) 1 g

lemma Q1_eq (W : α → β → ℝ) (g : α ⊕ β → ℝ) :
    Q1 W g = (∑ u, ∑ v, placeWalk W u v * (g u - g v) ^ 2) / 2 := by
  unfold Q1 Qf
  simp only [Pi.one_apply, mul_one]

lemma Q1_nonneg (hW : Bistochastic₂ W) (g : α ⊕ β → ℝ) : 0 ≤ Q1 W g := by
  rw [Q1_eq]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (pw_nonneg hW _ _) (sq_nonneg _)) zero_le_two

lemma Q1_quad (hW : Bistochastic₂ W) (g : α ⊕ β → ℝ) :
    Q1 W g = g ⬝ᵥ g - g ⬝ᵥ (Mw W *ᵥ g) := by
  have h1 : ∑ u, ∑ v, placeWalk W u v * g u ^ 2 = ∑ u, g u ^ 2 :=
    sum_congr rfl fun u _ => by rw [← sum_mul, pw_sum hW, one_mul]
  have h2 : ∑ u, ∑ v, placeWalk W u v * g v ^ 2 = ∑ u, g u ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by rw [← sum_mul, pw_sum' hW, one_mul]
  have h3 : ∑ u, ∑ v, placeWalk W u v * (g u - g v) ^ 2
      = ∑ u, ∑ v, placeWalk W u v * g u ^ 2 + ∑ u, ∑ v, placeWalk W u v * g v ^ 2
        - 2 * ∑ u, g u * ∑ v, placeWalk W u v * g v := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have h4 : g ⬝ᵥ g = ∑ u, g u ^ 2 := sum_congr rfl fun u _ => (sq _).symm
  have h5 : g ⬝ᵥ (Mw W *ᵥ g) = ∑ u, g u * ∑ v, placeWalk W u v * g v := rfl
  rw [Q1_eq, h3, h1, h2, h4, h5]; ring

lemma Q1_shift (g h : α ⊕ β → ℝ) (m : ℝ) (e : ∀ u, g u = h u + m) : Q1 W g = Q1 W h := by
  simp only [Q1_eq, e, add_sub_add_right_eq_sub]

/-- Facts on an orthonormal eigenbasis of the walk. -/
structure Basis (W : α → β → ℝ) where
  U : Matrix (α ⊕ β) (α ⊕ β) ℝ
  lam : α ⊕ β → ℝ
  left : star U * U = 1
  right : U * star U = 1
  eig : Mw W * U = U * diagonal lam
  slow : ∀ β' : ℝ, slowSpace (placeWalk W) β' = Submodule.span ℝ ((fun i => fun x => U x i) '' {i | β' ≤ |lam i|})

lemma exists_basis (W : α → β → ℝ) : Nonempty (Basis W) := by
  have e : Mw W = Matrix.of (placeWalk W) := rfl
  have hH : (Matrix.of (placeWalk W)).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    simp only [Matrix.of_apply, star_trivial]; exact pw_symm j i
  refine ⟨{ U := hH.eigenvectorUnitary, lam := hH.eigenvalues, left := star_mul_U hH,
            right := U_mul_star hH, eig := ?_, slow := fun β' => ?_ }⟩
  · rw [e]
    have hdec := (specFun_eigen hH).symm
    refine (congrArg (fun X => X * (hH.eigenvectorUnitary : Matrix (α ⊕ β) (α ⊕ β) ℝ)) hdec).trans ?_
    unfold specFun
    rw [Matrix.mul_assoc, star_mul_U hH, Matrix.mul_one]
  · unfold slowSpace
    rw [dif_pos hH]

namespace Basis

variable (E : Basis W)

lemma dot (a b : α ⊕ β → ℝ) : (E.U *ᵥ a) ⬝ᵥ (E.U *ᵥ b) = a ⬝ᵥ b := by
  have h : (E.U)ᵀ * E.U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]; exact E.left
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

lemma walk (a : α ⊕ β → ℝ) : Mw W *ᵥ (E.U *ᵥ a) = E.U *ᵥ fun i => E.lam i * a i := by
  rw [mulVec_mulVec, E.eig, ← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal]

lemma walk_pow (J : ℕ) (a : α ⊕ β → ℝ) :
    (Mw W ^ J) *ᵥ (E.U *ᵥ a) = E.U *ᵥ fun i => E.lam i ^ J * a i := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, E.walk]
    congr 1
    funext i
    rw [pow_succ']; ring

lemma norm (a : α ⊕ β → ℝ) : ∑ x, (E.U *ᵥ a) x ^ 2 = ∑ i, a i ^ 2 := by
  have h := E.dot a a
  simp only [dotProduct, ← sq] at h
  exact h

lemma quad (hW : Bistochastic₂ W) (a : α ⊕ β → ℝ) :
    Q1 W (E.U *ᵥ a) = ∑ i, (1 - E.lam i) * a i ^ 2 := by
  rw [Q1_quad hW, E.walk, E.dot, E.dot]
  simp only [dotProduct, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma lam_le_one (hW : Bistochastic₂ W) (i : α ⊕ β) : E.lam i ≤ 1 := by
  have h := Q1_nonneg hW (E.U *ᵥ Pi.single i 1)
  rw [E.quad hW, sum_eq_single i] at h
  · simp only [Pi.single_eq_same] at h; linarith
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro c; exact absurd (mem_univ _) c

lemma col_mem (β' : ℝ) {i : α ⊕ β} (hi : β' ≤ |E.lam i|) :
    (fun x => E.U x i) ∈ slowSpace (placeWalk W) β' := by
  rw [E.slow]; exact Submodule.subset_span ⟨i, hi, rfl⟩

lemma mem_of_coords (β' : ℝ) (a : α ⊕ β → ℝ) (ha : ∀ i, ¬ β' ≤ |E.lam i| → a i = 0) :
    E.U *ᵥ a ∈ slowSpace (placeWalk W) β' := by
  have e : E.U *ᵥ a = ∑ i, a i • fun x => E.U x i := by
    funext x
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases c : β' ≤ |E.lam i|
  · exact Submodule.smul_mem _ _ (E.col_mem β' c)
  · rw [ha i c, zero_smul]; exact Submodule.zero_mem _

include E in
lemma coords (β' : ℝ) {g : α ⊕ β → ℝ} (hg : g ∈ slowSpace (placeWalk W) β') :
    ∃ a : α ⊕ β → ℝ, (∀ i, ¬ β' ≤ |E.lam i| → a i = 0) ∧ g = E.U *ᵥ a := by
  rw [E.slow] at hg
  induction hg using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · exact Pi.single_eq_of_ne (fun c : j = i => hj (by rw [c]; exact hi)) _
    · funext x
      rw [mulVec_single_one]; rfl
  | zero => exact ⟨0, fun _ _ => rfl, (mulVec_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, a0, rfl⟩ := hx
    obtain ⟨b, b0, rfl⟩ := hy
    exact ⟨a + b, fun i hi => by simp [a0 i hi, b0 i hi], (mulVec_add _ _ _).symm⟩
  | smul c x _ hx =>
    obtain ⟨a, a0, rfl⟩ := hx
    exact ⟨c • a, fun i hi => by simp [a0 i hi], (mulVec_smul _ _ _).symm⟩

include E in
lemma const_mem (hW : Bistochastic₂ W) {β' : ℝ} (hβ : β' ≤ 1) (m : ℝ) :
    (fun _ => m : α ⊕ β → ℝ) ∈ slowSpace (placeWalk W) β' := by
  set c : α ⊕ β → ℝ := fun _ => m with hc
  set a := star E.U *ᵥ c with ha
  have hcu : E.U *ᵥ a = c := by rw [ha, mulVec_mulVec, E.right, one_mulVec]
  have fix : Mw W *ᵥ c = c := by
    funext u
    change ∑ v, placeWalk W u v * m = m
    rw [← sum_mul, pw_sum hW, one_mul]
  have la : (fun i => E.lam i * a i) = a := by
    have h := E.walk a
    rw [hcu, fix] at h
    have h2 := congrArg (fun z => star E.U *ᵥ z) h
    simp only [mulVec_mulVec, E.left, one_mulVec] at h2
    rw [← h2]
  rw [← hcu]
  refine E.mem_of_coords β' a fun i hi => ?_
  have h := congrFun la i
  have ne : E.lam i ≠ 1 := fun c1 => hi (by rw [c1, abs_one]; exact hβ)
  have : (E.lam i - 1) * a i = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)

include E in
/-- Every slow function is `P^J v` with `v` not much larger. -/
lemma invert {β' : ℝ} (hβ : 0 < β') (J : ℕ) {g : α ⊕ β → ℝ} (hg : g ∈ slowSpace (placeWalk W) β') :
    ∃ v, (Mw W ^ J) *ᵥ v = g ∧ ∑ x, v x ^ 2 ≤ (β'⁻¹ ^ J) ^ 2 * ∑ x, g x ^ 2 := by
  obtain ⟨a, a0, rfl⟩ := E.coords β' hg
  set b : α ⊕ β → ℝ := fun i => a i / E.lam i ^ J with hb
  have ne : ∀ i, β' ≤ |E.lam i| → E.lam i ^ J ≠ 0 := fun i hi =>
    pow_ne_zero _ (abs_pos.1 (hβ.trans_le hi))
  refine ⟨E.U *ᵥ b, ?_, ?_⟩
  · rw [E.walk_pow]
    congr 1
    funext i
    by_cases c : β' ≤ |E.lam i|
    · simp only [hb]; rw [mul_div_cancel₀ _ (ne i c)]
    · simp [hb, a0 i c]
  · rw [E.norm, E.norm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases c : β' ≤ |E.lam i|
    · have h1 : |b i| ≤ β'⁻¹ ^ J * |a i| := by
        simp only [hb, abs_div, abs_pow, inv_pow]
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hβ _) (pow_le_pow_left₀ hβ.le c _))
          (abs_nonneg _)
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [mul_pow, sq_abs, sq_abs] at this
    · simp [hb, a0 i c]

/-- A slow function is, up to a constant, `∑ c_i w_i` with `∑ c_i² = Q(g)`. -/
lemma basis_Q (hW : Bistochastic₂ W) {β' l : ℝ} (hβ : β' ≤ 1) (l0 : 0 < l)
    (hgap : ∀ h : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Q1 W h) :
    ∃ w : {i : α ⊕ β // β' ≤ |E.lam i|} → α ⊕ β → ℝ,
      (∀ d : {i : α ⊕ β // β' ≤ |E.lam i|} → ℝ, (fun x => ∑ i, d i * w i x) ∈ slowSpace (placeWalk W) β') ∧
      (∀ d : {i : α ⊕ β // β' ≤ |E.lam i|} → ℝ, Q1 W (fun x => ∑ i, d i * w i x) ≤ ∑ i, d i ^ 2) ∧
      ∀ g ∈ slowSpace (placeWalk W) β', ∃ d : {i : α ⊕ β // β' ≤ |E.lam i|} → ℝ, ∑ i, d i ^ 2 = Q1 W g ∧
        ∀ x y, g x - g y = (∑ i, d i * w i x) - ∑ i, d i * w i y := by
  set s : α ⊕ β → ℝ := fun i => (Real.sqrt (1 - E.lam i))⁻¹ with hs
  have gap0 : ∀ i, 0 ≤ 1 - E.lam i := fun i => by linarith [E.lam_le_one hW i]
  have s2 : ∀ i, (1 - E.lam i) * s i ^ 2 = if E.lam i = 1 then 0 else 1 := by
    intro i
    simp only [hs, inv_pow, Real.sq_sqrt (gap0 i)]
    split_ifs with c
    · rw [c, sub_self, zero_mul]
    · exact mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm c))
  set w : {i : α ⊕ β // β' ≤ |E.lam i|} → α ⊕ β → ℝ := fun i x => E.U x i.1 * s i.1 with hw
  have sub : ∀ (F : α ⊕ β → ℝ), (∀ i, ¬ β' ≤ |E.lam i| → F i = 0) →
      ∑ i : {i : α ⊕ β // β' ≤ |E.lam i|}, F i.1 = ∑ i, F i := by
    intro F hF
    rw [← sum_subtype (univ.filter fun i => β' ≤ |E.lam i|) (fun i => by simp) F]
    exact sum_filter_of_ne fun i _ hi => by
      exact Classical.byContradiction fun c => hi (hF i c)
  have rep : ∀ d : {i : α ⊕ β // β' ≤ |E.lam i|} → ℝ, ∃ e : α ⊕ β → ℝ,
      (∀ i, ¬ β' ≤ |E.lam i| → e i = 0) ∧ (∀ i, e i.1 = d i) ∧
      (fun x => ∑ i, d i * w i x) = E.U *ᵥ fun i => e i * s i := by
    intro d
    set e : α ⊕ β → ℝ := fun i => if h : β' ≤ |E.lam i| then d ⟨i, h⟩ else 0 with he
    have e0 : ∀ i, ¬ β' ≤ |E.lam i| → e i = 0 := fun i hi => dif_neg hi
    have ed : ∀ i : {i : α ⊕ β // β' ≤ |E.lam i|}, e i.1 = d i := fun i => dif_pos i.2
    refine ⟨e, e0, ed, funext fun x => ?_⟩
    change _ = ∑ i, E.U x i * (e i * s i)
    rw [← sub (fun i => E.U x i * (e i * s i)) fun i hi => by rw [e0 i hi]; ring]
    refine sum_congr rfl fun i _ => ?_
    rw [ed]; simp only [hw]; ring
  refine ⟨w, fun d => ?_, fun d => ?_, fun g hg => ?_⟩
  · obtain ⟨e, e0, _, r⟩ := rep d
    rw [r]
    exact E.mem_of_coords β' _ fun i hi => by rw [e0 i hi, zero_mul]
  · obtain ⟨e, e0, ed, r⟩ := rep d
    have h2 : ∑ i, d i ^ 2 = ∑ i, e i ^ 2 := by
      rw [← sub (fun i => e i ^ 2) fun i hi => by rw [e0 i hi]; ring]
      exact sum_congr rfl fun i _ => by rw [ed]
    rw [r, E.quad hW, h2]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow, mul_left_comm, s2]
    split_ifs
    · rw [mul_zero]; exact sq_nonneg _
    · rw [mul_one]
  · obtain ⟨a, a0, ga⟩ := E.coords β' hg
    set d : {i : α ⊕ β // β' ≤ |E.lam i|} → ℝ := fun i => a i.1 * Real.sqrt (1 - E.lam i.1) with hd
    obtain ⟨e, e0, ed, r⟩ := rep d
    have ee : ∀ i, e i = a i * Real.sqrt (1 - E.lam i) := by
      intro i
      by_cases c : β' ≤ |E.lam i|
      · exact ed ⟨i, c⟩
      · rw [e0 i c, a0 i c, zero_mul]
    set z : α ⊕ β → ℝ := fun i => if E.lam i = 1 then a i else 0 with hz
    have split : a = (fun i => e i * s i) + z := by
      funext i
      simp only [Pi.add_apply, hz, ee, hs]
      split_ifs with c
      · rw [c, sub_self, Real.sqrt_zero]; simp
      · have : Real.sqrt (1 - E.lam i) ≠ 0 :=
          (Real.sqrt_pos.2 (lt_of_le_of_ne (gap0 i) (sub_ne_zero.2 (Ne.symm c)).symm)).ne'
        rw [mul_assoc, mul_inv_cancel₀ this, mul_one, add_zero]
    have Qz : Q1 W (E.U *ᵥ z) = 0 := by
      rw [E.quad hW]
      refine sum_eq_zero fun i _ => ?_
      simp only [hz]
      split_ifs with c
      · rw [c, sub_self, zero_mul]
      · ring
    obtain ⟨m, hm⟩ := hgap (E.U *ᵥ z)
    rw [Qz] at hm
    have S0 : ∑ x, ((E.U *ᵥ z) x - m) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hm l0) (sum_nonneg fun _ _ => sq_nonneg _)
    have zc : ∀ x, (E.U *ᵥ z) x = m := by
      intro x
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 S0 x (mem_univ _)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    refine ⟨d, ?_, fun x y => ?_⟩
    · rw [ga, E.quad hW]
      rw [← sub (fun i => (1 - E.lam i) * a i ^ 2) fun i hi => by rw [a0 i hi]; ring]
      refine sum_congr rfl fun i _ => ?_
      simp only [hd]
      rw [mul_pow, Real.sq_sqrt (gap0 _), mul_comm]
    · have g1 : ∀ x, g x = (∑ i, d i * w i x) + m := by
        intro x
        have r' := congrFun r x
        rw [r', ga]
        conv_lhs => rw [split]
        rw [mulVec_add, Pi.add_apply, zc]
      rw [g1 x, g1 y]; ring

end Basis

end Realization.Slicing
