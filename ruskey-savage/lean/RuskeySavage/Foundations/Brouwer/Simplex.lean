module

public import RuskeySavage.Foundations.Brouwer.Dominance
public import RuskeySavage.Foundations.Brouwer.Scarf

@[expose] public section

/-!
# Brouwer's theorem on a simplex
-/

open Finset Sum

noncomputable section

namespace RuskeySavage.Brouwer

/-- The standard simplex. -/
abbrev Simplex (I : Type) [Fintype I] :=
  {x : I → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

variable {I : Type} [Fintype I]

lemma le_one (x : Simplex I) (i : I) : x.val i ≤ 1 :=
  (single_le_sum (f := x.val) (fun j _ => x.2.1 j) (mem_univ i)).trans_eq x.2.2

instance compact : CompactSpace (Simplex I) := by
  change CompactSpace (↥{x : I → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1})
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed {x : I → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    refine IsClosed.inter (s₁ := {x : I → ℝ | ∀ i, 0 ≤ x i}) (s₂ := {x : I → ℝ | ∑ i, x i = 1})
      ?_ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset hc
    (fun x hx => ⟨hx.1, le_one ⟨x, hx⟩⟩)

instance nonempty [Nonempty I] : Nonempty (Simplex I) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨⟨fun j => if i = j then 1 else 0, fun j => by dsimp; split <;> simp, by simp⟩⟩

section Rank

variable {T : Type} [Fintype T] [DecidableEq I] (p : T → Simplex I)

def score (i : I) : I ⊕ T → ℝ
  | inl j => if j = i then -1 else 2
  | inr t => (p t).val i

def rank (i : I) (x : I ⊕ T) : ℝ ×ₗ Fin (Fintype.card (I ⊕ T)) :=
  toLex (score p i x, Fintype.equivFin _ x)

lemma orders : Scarf.Orders (rank p) := by
  constructor
  · intro i x y h
    exact (Fintype.equivFin _).injective (congrArg (fun z => (ofLex z).2) h)
  · intro i t
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    simp only [score, ↓reduceIte]
    exact lt_of_lt_of_le (by norm_num) ((p t).2.1 i)
  · intro i j h t
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    simp only [score, ite_eq_right h]
    exact (le_one _ _).trans_lt (by norm_num)

lemma rank_mono {i : I} {s t : T} (h : rank p i (inr s) ≤ rank p i (inr t)) :
    (p s).val i ≤ (p t).val i :=
  (Prod.Lex.toLex_le_toLex.mp h).elim LT.lt.le (fun he => le_of_eq he.1)

end Rank

variable [Nonempty I] (f : Simplex I → Simplex I)

def Test (z : Simplex I) (y : I → Simplex I) : Prop :=
  ∃ i, z.val i ≤ (f (y i)).val i ∧ ∀ j, z.val i ≤ (y j).val i

theorem finite_tests {T : Type} [Fintype T] [Nonempty T] (p : T → Simplex I) :
    ∃ y, ∀ t, Test f (p t) y := by
  classical
  have hc (t : T) : ∃ i, (p t).val i ≤ (f (p t)).val i := by
    obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (f := (p t).val) (g := (f (p t)).val)
      univ_nonempty (by rw [(p t).2.2, (f (p t)).2.2])
    exact ⟨i, hi⟩
  choose col hcol using hc
  obtain ⟨U, hU, _, hu⟩ := Scarf.ordinal _ (orders p) col
  have hlabel (t : T) :
      ∃ i, Dominance.first (rank p) U i (inr t) ∧ ∃ s, inr s ∈ U ∧ col s = i := by
    obtain ⟨i, hi⟩ := hU (inr t)
    refine ⟨i, hi, ?_⟩
    have him : i ∈ U.image (Sum.elim id col) := by rw [hu]; exact mem_univ _
    obtain ⟨x, hx, hc'⟩ := mem_image.mp him
    cases x with
    | inl j =>
      change j = i at hc'
      subst j
      exact ((orders p).low i t |>.not_ge (hi _ hx)).elim
    | inr s => exact ⟨s, hx, hc'⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨_, _, u, hu', _⟩ := hlabel t₀
  have hpick (i : I) : ∃ s, inr s ∈ U ∧ ((∃ t, inr t ∈ U ∧ col t = i) → col s = i) := by
    by_cases h : ∃ t, inr t ∈ U ∧ col t = i
    · obtain ⟨s, hs, hc⟩ := h
      exact ⟨s, hs, fun _ => hc⟩
    · exact ⟨u, hu', fun hh => (h hh).elim⟩
  choose a ha hcolor using hpick
  refine ⟨fun i => p (a i), fun t => ?_⟩
  obtain ⟨i, hi, hl⟩ := hlabel t
  have hle (j : I) := rank_mono p (hi _ (ha j))
  refine ⟨i, (hle i).trans ?_, hle⟩
  simpa only [hcolor i hl] using hcol (a i)

omit [Nonempty I] in
lemma closed_test (hf : Continuous f) (z : Simplex I) : IsClosed {y | Test f z y} := by
  unfold Test
  simp only [Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun i => ?_
  refine IsClosed.inter (s₁ := {y : I → Simplex I | z.val i ≤ (f (y i)).val i})
    (s₂ := {y : I → Simplex I | ∀ j, z.val i ≤ (y j).val i}) ?_ ?_
  · exact isClosed_le continuous_const ((continuous_apply i).comp
      (hf.comp (continuous_apply i)).subtype_val)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_apply i).comp (continuous_apply j).subtype_val)

theorem all_tests (hf : Continuous f) : ∃ y, ∀ z, Test f z y := by
  classical
  have h (S : Finset (Simplex I)) :
      (Set.univ ∩ ⋂ z ∈ S, {y | Test f z y}).Nonempty := by
    obtain ⟨z₀⟩ := (inferInstance : Nonempty (Simplex I))
    let T := insert z₀ S
    have : Nonempty ↥T := ⟨⟨z₀, mem_insert_self _ _⟩⟩
    obtain ⟨y, hy⟩ := finite_tests f (fun t : ↥T => t.val)
    exact ⟨y, Set.mem_univ _, Set.mem_iInter₂.mpr fun z hz => hy ⟨z, mem_insert_of_mem hz⟩⟩
  obtain ⟨y, _, hy⟩ := isCompact_univ.inter_iInter_nonempty _ (closed_test f hf) h
  exact ⟨y, fun z => Set.mem_iInter.mp hy z⟩

lemma mass {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (ht : ∀ z : Simplex I, ∃ i, z.val i ≤ m i) : 1 ≤ ∑ i, m i := by
  by_contra! h
  let d := (1 - ∑ i, m i) / Fintype.card I
  have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hd : 0 < d := div_pos (sub_pos.mpr h) hp
  have hs : ∑ i, (m i + d) = 1 := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    unfold d
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  obtain ⟨i, hi⟩ := ht ⟨fun i => m i + d, fun i => add_nonneg (hm i) hd.le, hs⟩
  exact (not_le_of_gt (lt_add_of_pos_right (m i) hd)) hi

omit [Nonempty I] in
lemma simplex_eq {x y : Simplex I} (h : ∀ i, x.val i ≤ y.val i) : x = y := by
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i)).mp (x.2.2.trans y.2.2.symm)
  exact Subtype.ext (funext fun i => he i (mem_univ _))

/-- **Brouwer's fixed point theorem** on a simplex. -/
theorem simplex (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨y, hy⟩ := all_tests f hf
  let m := fun i => min ((f (y i)).val i) (univ.inf' univ_nonempty fun j => (y j).val i)
  have hm (i : I) : 0 ≤ m i :=
    le_min ((f (y i)).2.1 i) (le_inf' _ _ fun j _ => (y j).2.1 i)
  have hle (j i : I) : m i ≤ (y j).val i :=
    (min_le_right _ _).trans (inf'_le _ (mem_univ j))
  have hs : 1 ≤ ∑ i, m i := by
    refine mass hm fun z => ?_
    obtain ⟨i, h, h'⟩ := hy z
    exact ⟨i, le_min h (le_inf' _ _ fun j _ => h' j)⟩
  obtain ⟨j⟩ := ‹Nonempty I›
  let x : Simplex I := ⟨m, hm, le_antisymm
    ((sum_le_sum (fun i _ => hle j i)).trans_eq (y j).2.2) hs⟩
  have he (i : I) : x = y i := simplex_eq (hle i)
  refine ⟨x, (simplex_eq (x := x) (y := f x) fun i => ?_).symm⟩
  have h : m i ≤ (f (y i)).val i := min_le_left _ _
  rwa [← he i] at h

end RuskeySavage.Brouwer
