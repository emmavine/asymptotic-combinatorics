module

public import ArcMarginals.Realization.Slicing.Sampling
public import ArcMarginals.Realization.SlicingEstimates.Tools
public import ArcMarginals.Realization.SlicingEstimates.Walk

@[expose] public section

/-!
# Sampling of positive forms with a colouring of the forms
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix ArcMarginals

variable {m : Type} [Fintype m] [DecidableEq m]

lemma quad_smul_vec (c : ℝ) (a d : m → ℝ) : d ⬝ᵥ ((c • vecMulVec a a) *ᵥ d) = c * (a ⬝ᵥ d) ^ 2 := by
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, smul_eq_mul]
  congr 1
  rw [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm d a, sq]

lemma quad_one (η : ℝ) (d : m → ℝ) : d ⬝ᵥ ((η • (1 : Matrix m m ℝ)) *ᵥ d) = η * ∑ i, d i ^ 2 := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  exact sum_congr rfl fun i _ => (sq _).symm

lemma herm_smul_vec (c : ℝ) (a : m → ℝ) : (c • vecMulVec a a).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [vecMulVec_apply, mul_comm]

lemma herm_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix m m ℝ) (h : ∀ i ∈ s, (M i).IsHermitian) :
    (∑ i ∈ s, M i).IsHermitian :=
  Matrix.IsHermitian.ext fun a b => by
    rw [Matrix.sum_apply, Matrix.sum_apply, star_sum]
    exact sum_congr rfl fun i hi => (h i hi).apply a b

lemma psd_of_quad {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ d : m → ℝ, d ⬝ᵥ (B *ᵥ d) ≤ d ⬝ᵥ (A *ᵥ d)) : (A - B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub hB) fun d => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub]
  exact sub_nonneg.2 (h d)

lemma quad_nonneg_of_psd {A : Matrix m m ℝ} (h : A.PosSemidef) (d : m → ℝ) : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
  have := h.dotProduct_mulVec_nonneg d
  rwa [star_trivial] at this

lemma quad_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix m m ℝ) (d : m → ℝ) :
    d ⬝ᵥ ((∑ i ∈ s, M i) *ᵥ d) = ∑ i ∈ s, d ⬝ᵥ (M i *ᵥ d) := by
  rw [sum_mulVec, dotProduct_sum]

lemma prob_exists_le (P : FinProd) {κ : Type*} (s : Finset κ) (B : κ → P.Outcome → Prop) :
    P.prob (fun x => ∃ c ∈ s, B c x) ≤ ∑ c ∈ s, P.prob (B c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    unfold FinProd.prob
    exact (sum_eq_zero fun x _ => if_neg fun ⟨_, h, _⟩ => notMem_empty _ h).le
  | @insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (prob_mono' P fun x h => ?_) ((prob_or_le P (B a) _).trans (add_le_add le_rfl ih))
    obtain ⟨c, hc, hb⟩ := h
    rcases mem_insert.1 hc with rfl | h'
    exacts [Or.inl hb, Or.inr ⟨c, h', hb⟩]

/-- **Sampling of coloured forms.** Forms of the same colour read disjoint sets of variables. -/
lemma forms_sampling (P : FinProd) {F : Type} [Fintype F] [DecidableEq F] (S : F → P.ι → Prop)
    (Y : F → P.Outcome → Matrix m m ℝ) (A : F → Matrix m m ℝ) {η t : ℝ} {q χ : ℕ}
    (dep : ∀ f x y, (∀ i, S f i → x i = y i) → Y f x = Y f y)
    (hY : ∀ f x, (Y f x).PosSemidef) (hYA : ∀ f x, (A f - Y f x).PosSemidef)
    (hAη : ∀ f, (η • (1 : Matrix m m ℝ) - A f).PosSemidef) (hA : (1 - ∑ f, A f).PosSemidef)
    (hη : 0 ≤ η) (ht : 0 ≤ t) (hq : 2 ≤ q) (κ : F → Fin χ)
    (disj : ∀ f f', f ≠ f' → κ f = κ f' → ∀ i, S f i → ¬ S f' i) :
    P.prob (fun x => ¬ ∀ d : m → ℝ,
        |∑ f, (d ⬝ᵥ (Y f x *ᵥ d) - P.expect (fun y => d ⬝ᵥ (Y f y *ᵥ d)))|
          ≤ χ * t * ∑ i, d i ^ 2)
      ≤ χ * (2 * Fintype.card m * ((1 + 4 * q * η) / (1 + t)) ^ q) := by
  classical
  set EY : F → Matrix m m ℝ := fun f => ∑ x, P.weight x • Y f x with hEY
  set Z : Fin χ → P.Outcome → Matrix m m ℝ := fun c x =>
    ∑ f ∈ univ.filter (fun f => κ f = c), (Y f x - EY f) with hZ
  set good : Fin χ → P.Outcome → Prop := fun c x =>
    (t • (1 : Matrix m m ℝ) - Z c x).PosSemidef ∧ (t • (1 : Matrix m m ℝ) + Z c x).PosSemidef with hgood
  -- one colour
  have one : ∀ c, P.prob (fun x => ¬ good c x)
      ≤ 2 * Fintype.card m * ((1 + 4 * q * η) / (1 + t)) ^ q := by
    intro c
    set σ : P.ι → Option F := fun i =>
      if h : ∃ f, κ f = c ∧ S f i then some h.choose else none with hσ
    have σf : ∀ f, κ f = c → ∀ i, S f i → σ i = some f := by
      intro f hf i hi
      have h : ∃ f, κ f = c ∧ S f i := ⟨f, hf, hi⟩
      simp only [hσ, dif_pos h, Option.some.injEq]
      refine Classical.byContradiction fun ne => ?_
      exact disj _ _ ne (h.choose_spec.1.trans hf.symm) i h.choose_spec.2 hi
    set Y' : Option F → P.Outcome → Matrix m m ℝ := fun o x =>
      o.elim 0 fun f => if κ f = c then Y f x else 0 with hY'
    set A' : Option F → Matrix m m ℝ := fun o => o.elim 0 fun f => if κ f = c then A f else 0 with hA'
    have sumA : ∑ o, A' o = ∑ f ∈ univ.filter (fun f => κ f = c), A f := by
      rw [Fintype.sum_option, sum_filter]
      simp only [hA', Option.elim_none, Option.elim_some, zero_add]
    have Apsd : ∀ f, (A f).PosSemidef := by
      intro f
      obtain ⟨x0, -⟩ : ∃ x : P.Outcome, x ∈ (univ : Finset P.Outcome) := by
        refine nonempty_of_sum_ne_zero (f := P.weight) ?_
        rw [P.sum_weight]; exact one_ne_zero
      have := (hYA f x0).add (hY f x0)
      rwa [sub_add_cancel] at this
    have key := matrix_sampling (copies P (Option F)) Y' A' (η := η) (t := t)
      (fun o x => by
        cases o with
        | none => exact PosSemidef.zero
        | some f =>
          simp only [hY', Option.elim_some]
          split_ifs
          exacts [hY f x, PosSemidef.zero])
      (fun o x => by
        cases o with
        | none => simp only [hA', hY', Option.elim_none, sub_zero]; exact PosSemidef.zero
        | some f =>
          simp only [hA', hY', Option.elim_some]
          split_ifs
          exacts [hYA f x, by rw [sub_zero]; exact PosSemidef.zero])
      (by
        have e : (1 : Matrix m m ℝ) - ∑ o, A' o
            = (1 - ∑ f, A f) + ∑ f ∈ univ.filter (fun f => ¬ κ f = c), A f := by
          rw [sumA, ← sum_filter_add_sum_filter_not univ (fun f => κ f = c) A]
          abel
        change (1 - ∑ o : Option F, A' o).PosSemidef
        rw [e]
        exact hA.add (posSemidef_sum _ fun f _ => Apsd f))
      (fun o => by
        cases o with
        | none =>
          simp only [hA', Option.elim_none, sub_zero]; exact PosSemidef.one.smul hη
        | some f =>
          simp only [hA', Option.elim_some]
          split_ifs
          exacts [hAη f, by rw [sub_zero]; exact PosSemidef.one.smul hη])
      hη ht q hq
    refine le_trans ?_ key
    rw [← prob_glue P σ]
    refine prob_mono' (copies P (Option F)) fun ω h => ?_
    have eZ : Z c (fun i => ω (σ i) i) = centered (copies P (Option F)) Y' ω := by
      have r : centered (copies P (Option F)) Y' ω
          = ∑ o : Option F, (Y' o (ω o) - ∑ a, P.weight a • Y' o a) := rfl
      rw [r, Fintype.sum_option]
      have n0 : Y' none (ω none) - ∑ a, P.weight a • Y' none a = 0 := by
        simp only [hY', Option.elim_none, smul_zero, sum_const_zero, sub_self]
      rw [n0, zero_add]
      simp only [hZ, sum_filter]
      refine sum_congr rfl fun f _ => ?_
      by_cases hf : κ f = c
      · simp only [hY', Option.elim_some, if_pos hf, hEY]
        congr 1
        refine dep f _ _ fun i hi => ?_
        rw [σf f hf i hi]
      · simp only [hY', Option.elim_some, if_neg hf, smul_zero, sum_const_zero, sub_self]
    simp only [hgood, eZ] at h
    exact h
  have union : P.prob (fun x => ∃ c, ¬ good c x) ≤ ∑ c, P.prob (fun x => ¬ good c x) :=
    (prob_mono' P fun x ⟨c, hc⟩ => ⟨c, mem_univ c, hc⟩).trans (prob_exists_le P univ _)
  have incl : P.prob (fun x => ¬ ∀ d : m → ℝ,
        |∑ f, (d ⬝ᵥ (Y f x *ᵥ d) - P.expect (fun y => d ⬝ᵥ (Y f y *ᵥ d)))|
          ≤ χ * t * ∑ i, d i ^ 2) ≤ P.prob (fun x => ∃ c, ¬ good c x) := by
    refine prob_mono' P fun x h => ?_
    refine Classical.byContradiction fun c => h fun d => ?_
    push Not at c
    have qE : ∀ f, d ⬝ᵥ (EY f *ᵥ d) = P.expect (fun y => d ⬝ᵥ (Y f y *ᵥ d)) := by
      intro f
      simp only [hEY, quad_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rfl
    have split : ∑ f, (d ⬝ᵥ (Y f x *ᵥ d) - P.expect (fun y => d ⬝ᵥ (Y f y *ᵥ d)))
        = ∑ c, d ⬝ᵥ (Z c x *ᵥ d) := by
      rw [← sum_fiberwise_of_maps_to (s := (univ : Finset F)) (t := (univ : Finset (Fin χ))) (g := κ)
        fun _ _ => mem_univ _]
      refine sum_congr rfl fun c _ => ?_
      simp only [hZ, quad_sum, sub_mulVec, dotProduct_sub, qE]
    have each : ∀ c', |d ⬝ᵥ (Z c' x *ᵥ d)| ≤ t * ∑ i, d i ^ 2 := by
      intro c'
      obtain ⟨g1, g2⟩ := c c'
      have h1 := quad_nonneg_of_psd g1 d
      have h2 := quad_nonneg_of_psd g2 d
      rw [sub_mulVec, dotProduct_sub, quad_one] at h1
      rw [add_mulVec, dotProduct_add, quad_one] at h2
      rw [abs_le]; constructor <;> linarith
    rw [split]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => each c).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine incl.trans (union.trans ((sum_le_sum fun c _ => one c).trans_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Realization.Slicing
