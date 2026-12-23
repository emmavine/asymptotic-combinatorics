module

public import MatchingPositivity.Planted

/-! # Evaluation of the limit by a transfer matrix -/

@[expose] public section


open Finset

namespace MatchingPositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the transfer matrix -/
noncomputable def TM (D u : ℝ) (a b : Fin 3) : ℝ :=
  if a = 2 ∧ b = 1 then 0 else if a = 0 then D ^ 2 * (1 - u) ^ 2 else D ^ 2 * u

/-- the trace set of a type function -/
def ofTy (e : ι → Fin 3) : Finset (ι ⊕ ι) :=
  (univ.filter fun j => e j = 1).disjSum (univ.filter fun j => e j = 2)

lemma inl_mem_ofTy {e : ι → Fin 3} {j : ι} : Sum.inl j ∈ ofTy e ↔ e j = 1 := by
  rw [ofTy, inl_mem_disjSum]; simp

lemma inr_mem_ofTy {e : ι → Fin 3} {j : ι} : Sum.inr j ∈ ofTy e ↔ e j = 2 := by
  rw [ofTy, inr_mem_disjSum]; simp

lemma ty_eq_one {F : Finset (ι ⊕ ι)} {j : ι} : ty F j = 1 ↔ Sum.inl j ∈ F := by
  unfold ty; split_ifs with h1 h2 <;> simp [h1]

lemma ty_eq_two {F : Finset (ι ⊕ ι)} (hF : Tv F) {j : ι} : ty F j = 2 ↔ Sum.inr j ∈ F := by
  have := hF j
  unfold ty; split_ifs with h1 h2
  · simp only [h1, true_and] at this; simp [this]
  · simp [h2]
  · simp [h2]

lemma Tv_ofTy (e : ι → Fin 3) : Tv (ofTy e) := by
  intro j ⟨h1, h2⟩
  rw [inl_mem_ofTy] at h1
  rw [inr_mem_ofTy, h1] at h2; exact absurd h2 (by decide)

lemma ty_ofTy (e : ι → Fin 3) : ty (ofTy e) = e := by
  funext j
  have h1 := ty_eq_one (F := ofTy e) (j := j)
  have h2 := ty_eq_two (Tv_ofTy e) (j := j)
  rw [inl_mem_ofTy] at h1
  rw [inr_mem_ofTy] at h2
  generalize ty (ofTy e) j = a at *
  generalize e j = c at *
  revert a c; decide

lemma ofTy_ty {F : Finset (ι ⊕ ι)} (hF : Tv F) : ofTy (ty F) = F := by
  ext (j | j)
  · rw [inl_mem_ofTy, ty_eq_one]
  · rw [inr_mem_ofTy, ty_eq_two hF]

lemma card_ty {F : Finset (ι ⊕ ι)} (hF : Tv F) : #{j | ty F j ≠ 0} = #F := by
  conv_rhs => rw [← ofTy_ty hF, ofTy, card_disjSum]
  rw [← card_union_of_disjoint, ← filter_or]
  · congr 1; ext j
    simp only [mem_filter, mem_univ, true_and]
    generalize ty F j = a
    revert a; decide
  · rw [disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)

lemma rr_eq {d : ℕ} {p : ℝ} {F : Finset (ι ⊕ ι)} (hF : Tv F) :
    rr d p F = (p / d) ^ #F * (1 - 2 * (p / d)) ^ (Fintype.card ι - #F) := by
  rw [rr, if_pos hF, prod_ite, prod_const, prod_const, mul_comm, ← card_ty hF]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun j => ty F j = 0)
  rw [card_univ] at this
  simp only [ne_eq]; omega

theorem LAM_eq {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : Equiv.Perm ι) :
    LAM d p τ = ∑ e : ι → Fin 3, ∏ j, TM ((d : ℝ) - 1) (up d p) (e j) (e (τ j)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (d : ℝ) - p ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  set m := Fintype.card ι with hm
  have hz : ∀ F ∈ (univ : Finset (Finset (ι ⊕ ι))), (((d : ℝ) * (d - 1)) ^ m) ^ 2 * rr d p F *
      rr d p (F.map (twist τ).toEmbedding) / (p ^ #F * (d - p) ^ (2 * m - #F)) ≠ 0 → Tv F := by
    intro F _ h
    by_contra hF
    apply h; rw [rr, if_neg hF]; simp
  rw [LAM, ← sum_filter_of_ne hz]
  refine sum_bij' (fun F _ => ty F) (fun e _ => ofTy e) (fun _ _ => mem_univ _)
    (fun e _ => mem_filter.2 ⟨mem_univ _, Tv_ofTy e⟩)
    (fun F hF => ofTy_ty (mem_filter.1 hF).2) (fun e _ => ty_ofTy e) ?_
  intro F hF
  have hF := (mem_filter.1 hF).2
  -- admissibility on the right
  have hTv : Tv (F.map (twist τ).toEmbedding) ↔ ∀ j, ¬ (ty F j = 2 ∧ ty F (τ j) = 1) := by
    have a1 : ∀ j, Sum.inl j ∈ F.map (twist τ).toEmbedding ↔ Sum.inl j ∈ F := by
      intro j; rw [mem_map_equiv]; simp [twist]
    have a2 : ∀ j, Sum.inr (τ j) ∈ F.map (twist τ).toEmbedding ↔ Sum.inr j ∈ F := by
      intro j; rw [mem_map_equiv]; simp [twist]
    have b1 : ∀ j, ty F j = 1 ↔ Sum.inl j ∈ F := fun j => ty_eq_one
    have b2 : ∀ j, ty F j = 2 ↔ Sum.inr j ∈ F := fun j => ty_eq_two hF
    constructor
    · intro h j ⟨h1, h2⟩
      exact h (τ j) ⟨(a1 _).2 ((b1 _).1 h2), (a2 _).2 ((b2 _).1 h1)⟩
    · intro h j ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := τ.surjective j
      exact h j ⟨(b2 _).2 ((a2 _).1 h2), (b1 _).2 ((a1 _).1 h1)⟩
  by_cases hT : Tv (F.map (twist τ).toEmbedding)
  swap
  · rw [rr, rr, if_neg hT]
    have : ∃ j, ty F j = 2 ∧ ty F (τ j) = 1 := by
      by_contra h; push Not at h
      exact hT (hTv.2 fun j hj => h j hj.1 hj.2)
    obtain ⟨j, hj⟩ := this
    have h0 : ∏ j, TM ((d : ℝ) - 1) (up d p) (ty F j) (ty F (τ j)) = 0 :=
      prod_eq_zero (mem_univ j) (if_pos hj)
    rw [h0]; simp
  have hj := hTv.1 hT
  have e1 : ∏ j, TM ((d : ℝ) - 1) (up d p) (ty F j) (ty F (τ j)) =
      (((d : ℝ) - 1) ^ 2 * up d p) ^ #F * (((d : ℝ) - 1) ^ 2 * (1 - up d p) ^ 2) ^ (m - #F) := by
    rw [prod_congr rfl fun j _ => show TM ((d : ℝ) - 1) (up d p) (ty F j) (ty F (τ j)) =
      if ty F j = 0 then ((d : ℝ) - 1) ^ 2 * (1 - up d p) ^ 2 else ((d : ℝ) - 1) ^ 2 * up d p by
        unfold TM; rw [if_neg (hj j)], prod_ite, prod_const, prod_const, mul_comm, ← card_ty hF]
    congr 2
    have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun j => ty F j = 0)
    rw [card_univ] at this
    simp only [ne_eq]; omega
  have hFm : #F ≤ m := by
    rw [← card_ty hF]; exact card_le_univ _
  rw [e1, rr_eq hF, rr_eq hT, card_map]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hFm
  rw [← hm, hr, show #F + r - #F = r by omega, show 2 * (#F + r) - #F = #F + r + r by omega]
  have u1 : 1 - up d p = (d - 2 * p) / (d - p) := by rw [up]; field_simp; ring
  have u2 : (1 : ℝ) - 2 * (p / d) = (d - 2 * p) / d := by field_simp
  rw [u1, u2, up]
  have hp' : p ≠ 0 := hp0.ne'
  simp only [mul_pow, div_pow, pow_add]
  field_simp
  simp only [← pow_mul, mul_comm 2 r, mul_comm 2 #F]
  try ring

/-! ### The trace -/

lemma sum_path {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (m : ℕ) :
    ∀ G : X → X → ℝ, ∑ e : Fin (m + 1) → X, G (e 0) (e (Fin.last m)) *
      ∏ j : Fin m, M (e j.castSucc) (e j.succ) = ∑ a, ∑ b, G a b * (M ^ m) a b := by
  induction m with
  | zero =>
    intro G
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ (fun a => G a a) fun e => by simp]
    refine sum_congr rfl fun a _ => ?_
    simp [Matrix.one_apply]
  | succ m ih =>
    intro G
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) => X)).symm _
      (fun x : X × (Fin (m + 1) → X) => G x.1 (x.2 (Fin.last m)) * (M x.1 (x.2 0) *
        ∏ j : Fin m, M (x.2 j.castSucc) (x.2 j.succ))) fun e => ?_]
    · rw [Fintype.sum_prod_type, sum_comm]
      have := ih fun x y => ∑ a, G a y * M a x
      rw [sum_congr rfl fun e _ => show ∑ a, G a (e (Fin.last m)) * (M a (e 0) *
        ∏ j : Fin m, M (e j.castSucc) (e j.succ)) = (∑ a, G a (e (Fin.last m)) * M a (e 0)) *
          ∏ j : Fin m, M (e j.castSucc) (e j.succ) by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring, this]
      simp only [pow_succ', Matrix.mul_apply, mul_sum, sum_mul]
      rw [sum_comm]
      rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset X))
        (f := fun a b => ∑ i, G a b * (M a i * (M ^ m) i b))]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring
    · rw [Fin.prod_univ_succ]; rfl

lemma sum_cycle {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℝ) (m : ℕ) :
    ∑ e : Fin (m + 1) → X, ∏ j, M (e j) (e (finRotate (m + 1) j)) = (M ^ (m + 1)).trace := by
  have h := sum_path M m fun a b => M b a
  have e : ∀ e : Fin (m + 1) → X, ∏ j, M (e j) (e (finRotate (m + 1) j)) =
      M (e (Fin.last m)) (e 0) * ∏ j : Fin m, M (e j.castSucc) (e j.succ) := by
    intro e
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · rw [finRotate_last]
    · refine prod_congr rfl fun j _ => ?_
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
  rw [sum_congr rfl fun x _ => e x, h, Matrix.trace, pow_succ', sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]

lemma trace_TM (D u : ℝ) (m : ℕ) : ((Matrix.of (TM D u)) ^ (m + 1)).trace =
    D ^ (2 * (m + 1)) * (1 + u ^ (2 * (m + 1))) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (TM D u) with hM
  have hM' : M = !![D ^ 2 * (1 - u) ^ 2, D ^ 2 * (1 - u) ^ 2, D ^ 2 * (1 - u) ^ 2;
      D ^ 2 * u, D ^ 2 * u, D ^ 2 * u; D ^ 2 * u, 0, D ^ 2 * u] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hM, TM]
  have hC : M ^ 3 = (D ^ 2 * (1 + u ^ 2)) • M ^ 2 - (D ^ 4 * u ^ 2) • M := by
    rw [hM', pow_succ, pow_two]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have key : ∀ m : ℕ, (M ^ (m + 1)).trace = D ^ (2 * (m + 1)) * (1 + u ^ (2 * (m + 1))) ∧
      (M ^ (m + 2)).trace = D ^ (2 * (m + 2)) * (1 + u ^ (2 * (m + 2))) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rw [hM', zero_add, pow_one, Matrix.trace_fin_three]; simp; ring
      · rw [hM', zero_add, pow_two, Matrix.trace_fin_three]
        simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have : M ^ (m + 1 + 2) = (D ^ 2 * (1 + u ^ 2)) • M ^ (m + 2) - (D ^ 4 * u ^ 2) • M ^ (m + 1) := by
        rw [show m + 1 + 2 = m + 3 by ring, pow_add, hC, mul_sub, mul_smul_comm, mul_smul_comm,
          ← pow_add, ← pow_succ]
      rw [this, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ih.1, ih.2]
      simp only [smul_eq_mul]; ring
  exact (key m).1

/-- the pattern made of disjoint cycles, of `t i + 1` left vertices each -/
def cyc {s : ℕ} (t : Fin s → ℕ) : Equiv.Perm ((i : Fin s) × Fin (t i + 1)) :=
  Equiv.sigmaCongrRight fun i => finRotate (t i + 1)

theorem LAM_cyc {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : ℕ} (t : Fin s → ℕ) :
    LAM d p (cyc t) = ∏ i, ((d : ℝ) - 1) ^ (2 * (t i + 1)) * (1 + up d p ^ (2 * (t i + 1))) := by
  rw [LAM_eq hd hp0 hp1]
  have h1 : ∀ i, ((d : ℝ) - 1) ^ (2 * (t i + 1)) * (1 + up d p ^ (2 * (t i + 1))) =
      ∑ e : Fin (t i + 1) → Fin 3, ∏ j, TM ((d : ℝ) - 1) (up d p) (e j)
        (e (finRotate (t i + 1) j)) := by
    intro i
    rw [← trace_TM, ← sum_cycle]; rfl
  rw [prod_congr rfl fun i _ => h1 i, prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (Equiv.piCurry fun (i : Fin s) (_ : Fin (t i + 1)) => Fin 3) _ _ fun e => ?_
  rw [Fintype.prod_sigma]
  rfl

end MatchingPositivity
