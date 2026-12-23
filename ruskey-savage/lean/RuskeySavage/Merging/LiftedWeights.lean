module

public import RuskeySavage.Statements.Landmarks

@[expose] public section

/-!
# Weights on places lifted from a matrix on pieces, and positivity of walks

* `liftW inn out w`: the weight on pairs of places given by `w x y` on the link from the exit of `x` to the
  entry of `y`.
* `iterP_pos`, `iterP_pos_ge`: positivity of the iterates of a nonnegative matrix along explicit paths.
* `PieceSystem.reindex`: change of index type.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Realize

open Finset SimpleGraph RuskeySavage Combined

variable {n : ℕ} {ι : Type} [Fintype ι]

open Classical in
/-- The weight `w x y` on the link from the exit of `x` to the entry of `y`. -/
noncomputable def liftW (inn out : ι → Place n) (w : ι → ι → ℝ) (e : Sym2 (Place n)) : ℝ :=
  ∑ x, ∑ y, if e = s(out x, inn y) then w x y else 0

section Lift

variable {inn out : ι → Place n} {w : ι → ι → ℝ}

lemma liftW_nonneg (h : ∀ x y, 0 ≤ w x y) (e : Sym2 (Place n)) : 0 ≤ liftW inn out w e :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> [exact h x y; exact le_rfl]

lemma exists_of_liftW_ne {e : Sym2 (Place n)} (h : liftW inn out w e ≠ 0) :
    ∃ x y, e = s(out x, inn y) ∧ w x y ≠ 0 := by
  classical
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  by_cases he : e = s(out x, inn y)
  · rw [if_pos he] at hy; exact ⟨x, y, he, hy⟩
  · rw [if_neg he] at hy; exact absurd rfl hy

variable (hi : Function.Injective inn) (ho : Function.Injective out) (hio : ∀ x y, inn x ≠ out y)
include hi ho hio

lemma link_eq_iff {x y x' y' : ι} : s(out x, inn y) = s(out x', inn y') ↔ x = x' ∧ y = y' := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact ⟨ho h1, hi h2⟩
    · exact absurd h1.symm (hio _ _)
  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩

lemma liftW_mk (x y : ι) : liftW inn out w s(out x, inn y) = w x y := by
  classical
  unfold liftW
  rw [sum_eq_single x, sum_eq_single y]
  · rw [if_pos rfl]
  · intro y' _ hy; rw [if_neg]; rw [link_eq_iff hi ho hio]; exact fun h => hy h.2.symm
  · exact fun h => absurd (mem_univ y) h
  · intro x' _ hx
    refine sum_eq_zero fun y' _ => if_neg ?_
    rw [link_eq_iff hi ho hio]; exact fun h => hx h.1.symm
  · exact fun h => absurd (mem_univ x) h

lemma liftW_row (x : ι) : wdeg (liftW inn out w) (out x) = ∑ y, w x y := by
  classical
  unfold wdeg
  rw [← sum_subset (subset_univ (univ.image inn)), sum_image (fun a _ b _ h => hi h)]
  · exact sum_congr rfl fun y _ => liftW_mk hi ho hio x y
  · intro q _ hq
    by_contra h
    obtain ⟨x', y', he, -⟩ := exists_of_liftW_ne h
    rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hq (h2 ▸ mem_image_of_mem _ (mem_univ _))
    · exact hio _ _ h1.symm

lemma liftW_col (y : ι) : wdeg (liftW inn out w) (inn y) = ∑ x, w x y := by
  classical
  unfold wdeg
  rw [← sum_subset (subset_univ (univ.image out)), sum_image (fun a _ b _ h => ho h)]
  · exact sum_congr rfl fun x _ => by rw [Sym2.eq_swap]; exact liftW_mk hi ho hio x y
  · intro q _ hq
    by_contra h
    obtain ⟨x', y', he, -⟩ := exists_of_liftW_ne h
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hio _ _ h1
    · exact hq (h2 ▸ mem_image_of_mem _ (mem_univ _))

end Lift

section Iter

variable [DecidableEq ι] {T : ι → ι → ℝ}

lemma iterP_nonneg (hT : ∀ x y, 0 ≤ T x y) (A : Finset ι) (j : ℕ) (v : ι) :
    0 ≤ iterP T j (indS A) v := by
  induction j generalizing v with
  | zero => unfold iterP indS; split_ifs <;> norm_num
  | succ j ih => exact sum_nonneg fun u _ => mul_nonneg (hT v u) (ih u)

lemma iterP_le_one (hT : ∀ x y, 0 ≤ T x y) (h1 : ∀ x, ∑ y, T x y ≤ 1) (A : Finset ι) (j : ℕ) (v : ι) :
    iterP T j (indS A) v ≤ 1 := by
  induction j generalizing v with
  | zero => unfold iterP indS; split_ifs <;> norm_num
  | succ j ih =>
    refine le_trans (sum_le_sum fun u _ => ?_) (h1 v)
    calc T v u * iterP T j (indS A) u ≤ T v u * 1 := mul_le_mul_of_nonneg_left (ih u) (hT v u)
      _ = T v u := mul_one _

lemma iterP_step (hT : ∀ x y, 0 ≤ T x y) {A : Finset ι} {j : ℕ} {v u : ι} (h : 0 < T v u)
    (h' : 0 < iterP T j (indS A) u) : 0 < iterP T (j + 1) (indS A) v :=
  (mul_pos h h').trans_le (single_le_sum (f := fun u => T v u * iterP T j (indS A) u)
    (fun u _ => mul_nonneg (hT v u) (iterP_nonneg hT A j u)) (mem_univ u))

/-- Positivity along a table of reachable sets. -/
lemma iterP_pos (hT : ∀ x y, 0 ≤ T x y) {A : Finset ι} {S : ℕ → ι → Prop} (h0 : ∀ v, S 0 v → v ∈ A)
    {t₀ : ℕ} (hs : ∀ j < t₀, ∀ v, S (j + 1) v → ∃ u, 0 < T v u ∧ S j u) :
    ∀ j ≤ t₀, ∀ v, S j v → 0 < iterP T j (indS A) v := by
  intro j
  induction j with
  | zero => intro _ v hv; unfold iterP indS; rw [if_pos (h0 v hv)]; norm_num
  | succ j ih =>
    intro hj v hv
    obtain ⟨u, h1, h2⟩ := hs j hj v hv
    exact iterP_step hT h1 (ih (by omega) u h2)

/-- If every free state has a free successor, positivity at time `t₀` extends to all later times. -/
lemma iterP_pos_ge (hT : ∀ x y, 0 ≤ T x y) {A : Finset ι} {Fr : ι → Prop}
    (hf : ∀ v, Fr v → ∃ u, 0 < T v u ∧ Fr u) {t₀ : ℕ}
    (h : ∀ v, Fr v → 0 < iterP T t₀ (indS A) v) :
    ∀ t ≥ t₀, ∀ v, Fr v → 0 < iterP T t (indS A) v := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    intro v hv
    obtain ⟨u, h1, h2⟩ := hf v hv
    exact iterP_step hT h1 (ih u h2)

/-- A positive function on a finite set has a positive lower bound. -/
lemma exists_lower {f : ι → ℝ} {Fr : ι → Prop} (h : ∀ v, Fr v → 0 < f v) :
    ∃ m : ℝ, 0 < m ∧ ∀ v, Fr v → m ≤ f v := by
  classical
  by_cases hne : (univ.filter Fr).Nonempty
  · refine ⟨(univ.filter Fr).inf' hne f, (Finset.lt_inf'_iff _).2 fun v hv => h v (mem_filter.1 hv).2,
      fun v hv => Finset.inf'_le _ (mem_filter.2 ⟨mem_univ v, hv⟩)⟩
  · refine ⟨1, one_pos, fun v hv => absurd ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩ hne⟩

end Iter

lemma _root_.Combined.PieceSystem.reindex {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
    {P : Finset (Sym2 (V n))} {Lk : Finset (Sym2 (Place n))} {ι ι' : Type} {inn out : ι → Place n}
    (h : PieceSystem M o P Lk inn out) (e : ι' ≃ ι) :
    PieceSystem M o P Lk (fun x => inn (e x)) (fun x => out (e x)) where
  sub := h.sub
  le := h.le
  forest := h.forest
  inn_inj := h.inn_inj.comp e.injective
  out_inj := h.out_inj.comp e.injective
  inn_ne_out := fun x y => h.inn_ne_out _ _
  active := fun p => by
    rw [h.active, e.surjective.exists, e.surjective.exists]
  same := fun x => h.same _
  link := h.link

end Combined.Realize
