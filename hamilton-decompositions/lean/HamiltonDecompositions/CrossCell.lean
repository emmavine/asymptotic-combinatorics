module

public import HamiltonDecompositions.CrossPsi

/-!
# One cell: the probability of avoiding a set of edges

`G` is uniform among the matchings of `S`, `#S = K`, such that `M₁ ∪ G` and `M₂ ∪ G` are one cycle. Let `E` be a set of
edges of bounded degree with few edges in `M₁` and `M₂`. The factorial moments of `#(G ∩ E)` are computed by the removal
of one edge (`edge_ratio`); the Bonferroni inequalities give `P(G ∩ E = ∅) = exp(-#E / K) + (small)`. Nothing is assumed
on the number of the common edges of `M₁` and `M₂`.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff swap_mul_mem swap_mul_mem' card_mOn)
open scoped Classical

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M M₁ M₂ G : Perm α} {E : Finset (α × α)} {e : α × α}

/-- `E` is an oriented set of edges. -/
def Orient (E : Finset (α × α)) : Prop := ∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

/-- The edges of `E` in `S`. -/
def Ein (E : Finset (α × α)) (S : Finset α) : Finset (α × α) := E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

/-- The number of the edges of `E` in `G`. -/
def Xe (E : Finset (α × α)) (S : Finset α) (G : Perm α) : ℕ := (E.filter fun e => e.1 ∈ S ∧ G e.1 = e.2).card

/-- The matchings which close `M₁` and `M₂`. -/
def HH (S : Finset α) (M₁ M₂ : Perm α) : Finset (Perm α) := (mOn S).filter fun G => One S M₁ G ∧ One S M₂ G

theorem mem_HH : G ∈ HH S M₁ M₂ ↔ G ∈ mOn S ∧ One S M₁ G ∧ One S M₂ G := by rw [HH, mem_filter]

theorem card_HH : (HH S M₁ M₂).card = Q S M₁ M₂ := rfl

/-! ## Factorial moments -/

/-- `(X)_{r+1} = ∑_{e ∈ G ∩ E} (X - 1)_r`. -/
theorem desc_sum (𝒢 : Finset (Perm α)) (h𝒢 : 𝒢 ⊆ mOn S) (r : ℕ) :
    ∑ G ∈ 𝒢, (Xe E S G).descFactorial (r + 1) =
      ∑ e ∈ Ein E S, ∑ G ∈ 𝒢.filter (fun G => G e.1 = e.2), (Xe E S G - 1).descFactorial r := by
  have h1 : ∀ G ∈ 𝒢, (Xe E S G).descFactorial (r + 1) =
      ∑ e ∈ Ein E S, if G e.1 = e.2 then (Xe E S G - 1).descFactorial r else 0 := by
    intro G hG
    have hX : Xe E S G = ((Ein E S).filter fun e => G e.1 = e.2).card := by
      unfold Xe Ein
      rw [filter_filter]
      refine congrArg card (filter_congr fun e _ => ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩)
      rw [← h.2]; exact mOn_apply_mem (h𝒢 hG) h.1
    rw [← sum_filter, sum_const, ← hX, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (Xe E S G) with h | h
    · rw [h]; simp
    · obtain ⟨x, hx⟩ : ∃ x, Xe E S G = x + 1 := ⟨Xe E S G - 1, by omega⟩
      rw [hx, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
  rw [sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun e _ => (sum_filter _ _).symm

/-- The count after the removal of an edge of `E`. -/
theorem Xe_del (hE : Orient E) (hG : G ∈ mOn S) (he : e ∈ E) (he1 : e.1 ∈ S) (hGe : G e.1 = e.2) :
    Xe E S G - 1 = Xe E (S \ {e.1, e.2}) (swap e.1 e.2 * G) := by
  unfold Xe
  have hr := rest_apply hG hGe
  have h2 : (E.filter fun f => f.1 ∈ S ∧ G f.1 = f.2) =
      insert e (E.filter fun f => f.1 ∈ S \ {e.1, e.2} ∧ (swap e.1 e.2 * G) f.1 = f.2) := by
    ext f
    rw [mem_insert, mem_filter, mem_filter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases a1 : f.1 = e.1
      · left; exact Prod.ext a1 (by rw [← h3, a1, hGe])
      by_cases a2 : f.1 = e.2
      · exfalso
        have : f = (e.2, e.1) := Prod.ext a2 (by rw [← h3, a2]; exact (mOn_eq_iff hG).1 hGe)
        exact (hE e he).2 (this ▸ h1)
      · right
        refine ⟨h1, ⟨h2, not_or.2 ⟨a1, a2⟩⟩, ?_⟩
        rw [hr, if_neg (not_or.2 ⟨a1, a2⟩)]; exact h3
    · rintro (rfl | ⟨h1, ⟨h2, h3⟩, h4⟩)
      · exact ⟨he, he1, hGe⟩
      · rw [hr, if_neg h3] at h4
        exact ⟨h1, h2, h4⟩
  rw [h2, card_insert_of_notMem, Nat.add_sub_cancel]
  rw [mem_filter, mem_sdiff]
  rintro ⟨_, ⟨_, h⟩, _⟩
  exact h (by simp)

/-- The edges of `E` in `S` which are in no `M_i`. -/
def Eok (E : Finset (α × α)) (S : Finset α) (M₁ M₂ : Perm α) : Finset (α × α) :=
  (Ein E S).filter fun e => M₁ e.1 ≠ e.2 ∧ M₂ e.1 ≠ e.2

/-- The sum of the factorial moments. -/
def Wr (E : Finset (α × α)) (r : ℕ) (S : Finset α) (M₁ M₂ : Perm α) : ℝ :=
  ∑ G ∈ HH S M₁ M₂, ((Xe E S G).descFactorial r : ℝ)

theorem Wr_zero : Wr E 0 S M₁ M₂ = Q S M₁ M₂ := by
  unfold Wr; simp [card_HH]

/-- **The recursion on the moments.** -/
theorem Wr_succ (hE : Orient E) (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hS : 2 < S.card) (r : ℕ) :
    Wr E (r + 1) S M₁ M₂ =
      ∑ e ∈ Eok E S M₁ M₂, Wr E r (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) := by
  have h := desc_sum (E := E) (HH S M₁ M₂) (filter_subset _ _) r
  unfold Wr
  rw [← Nat.cast_sum, h, Nat.cast_sum]
  unfold Eok
  rw [sum_filter]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨heE, he1, he2⟩ := mem_filter.1 he
  have hne := (hE e heE).1
  split_ifs with hM
  · rw [Nat.cast_sum]
    refine sum_bij' (fun σ _ => swap e.1 e.2 * σ) (fun τ _ => swap e.1 e.2 * τ) (fun σ hσ => ?_) (fun τ hτ => ?_)
      (fun σ _ => swap_mul_self_mul _ _ σ) (fun τ _ => swap_mul_self_mul _ _ τ) (fun σ hσ => ?_)
    · obtain ⟨h, hσv⟩ := mem_filter.1 hσ
      obtain ⟨hσ, o1, o2⟩ := mem_HH.1 h
      exact mem_HH.2 ⟨swap_mul_mem hσ hne he1 hσv, (one_del h₁ hσ he1 hσv hM.1).1 o1, (one_del h₂ hσ he1 hσv hM.2).1 o2⟩
    · obtain ⟨hτ, o1, o2⟩ := mem_HH.1 hτ
      obtain ⟨hσ, hσv⟩ := swap_mul_mem' hne he1 he2 hτ
      have e' : swap e.1 e.2 * (swap e.1 e.2 * τ) = τ := swap_mul_self_mul _ _ τ
      refine mem_filter.2 ⟨mem_HH.2 ⟨hσ, (one_del h₁ hσ he1 hσv hM.1).2 ?_, (one_del h₂ hσ he1 hσv hM.2).2 ?_⟩, hσv⟩
      · rw [e']; exact o1
      · rw [e']; exact o2
    · obtain ⟨h, hσv⟩ := mem_filter.1 hσ
      rw [Xe_del hE (mem_HH.1 h).1 heE he1 hσv]
  · rw [Nat.cast_eq_zero]
    refine sum_eq_zero fun G hG => ?_
    exfalso
    obtain ⟨h, hGv⟩ := mem_filter.1 hG
    obtain ⟨hG, o1, o2⟩ := mem_HH.1 h
    rw [not_and_or, not_not, not_not] at hM
    rcases hM with hM | hM
    · exact not_one hS h₁ hG he1 (hM.trans hGv.symm) o1
    · exact not_one hS h₂ hG he1 (hM.trans hGv.symm) o2

/-! ## One edge -/

/-- The edges of `E` in `S` which are in some `M_i`. -/
def Ebad (E : Finset (α × α)) (S : Finset α) (M₁ M₂ : Perm α) : Finset (α × α) :=
  (Ein E S).filter fun e => M₁ e.1 = e.2 ∨ M₂ e.1 = e.2

theorem card_ok_bad : (Eok E S M₁ M₂).card + (Ebad E S M₁ M₂).card = (Ein E S).card := by
  have := card_filter_add_card_filter_not (s := Ein E S) (fun e => M₁ e.1 = e.2 ∨ M₂ e.1 = e.2)
  have e : Eok E S M₁ M₂ = (Ein E S).filter fun e => ¬(M₁ e.1 = e.2 ∨ M₂ e.1 = e.2) :=
    filter_congr fun e _ => by rw [not_or]
  rw [e]; unfold Ebad; omega

/-- **The first moment.** The error does not depend on the number of the common edges. -/
theorem first_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α}
    {E : Finset (α × α)} {D j : ℕ}, Orient E → (∀ z, (E.filter fun e => e.1 = z).card ≤ D) → M₁ ∈ mOn S → M₂ ∈ mOn S →
      S.card = 2 * (j + 2) →
      |(2 * (j + 1) : ℝ) * ∑ e ∈ Eok E S M₁ M₂, (Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) : ℝ) -
          (Ein E S).card * Q S M₁ M₂| ≤ (C * D + (Ebad E S M₁ M₂).card) * Q S M₁ M₂ := by
  obtain ⟨C, hC, h⟩ := edge_ratio
  refine ⟨C, hC, ?_⟩
  intro α _ _ S M₁ M₂ E D j hE hD h₁ h₂ hS
  set q : ℝ := ((Q S M₁ M₂ : ℕ) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set U := S.filter fun x => M₁ x ≠ M₂ x with hU
  set f : α × α → ℝ := fun e => (2 * (j + 1) : ℝ) * Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) - q with hf
  have h1 : (2 * (j + 1) : ℝ) * ∑ e ∈ Eok E S M₁ M₂, (Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) : ℝ) -
      (Ein E S).card * q = ∑ e ∈ Eok E S M₁ M₂, f e - (Ebad E S M₁ M₂).card * q := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← card_ok_bad (M₁ := M₁) (M₂ := M₂)]
    push_cast; ring
  rw [h1]
  have h2 : ∀ e ∈ Eok E S M₁ M₂, |f e| ≤ if e.1 ∈ U then C * q / U.card else 0 := by
    intro e he
    obtain ⟨he, n₁, n₂⟩ := mem_filter.1 he
    obtain ⟨heE, he1, he2⟩ := mem_filter.1 he
    obtain ⟨g1, g2⟩ := h h₁ h₂ hS he1 he2 (hE e heE).1 n₁ n₂
    by_cases c1 : M₁ e.1 = M₂ e.1
    · have : f e = 0 := by rw [hf]; exact sub_eq_zero.2 (g1 (Or.inl c1))
      rw [this, abs_zero, if_neg (fun hh => by rw [hU, mem_filter] at hh; exact hh.2 c1)]
    · have hmem : e.1 ∈ U := mem_filter.2 ⟨he1, c1⟩
      have hUpos : (0 : ℝ) < U.card := by exact_mod_cast card_pos.2 ⟨_, hmem⟩
      rw [if_pos hmem]
      by_cases c2 : M₁ e.2 = M₂ e.2
      · have : f e = 0 := by rw [hf]; exact sub_eq_zero.2 (g1 (Or.inr c2))
        rw [this, abs_zero]; positivity
      · rw [le_div_iff₀ hUpos]
        exact g2 c1 c2
  have h3 : ∑ e ∈ Eok E S M₁ M₂, |f e| ≤ C * D * q := by
    refine (sum_le_sum h2).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · have : (Eok E S M₁ M₂).filter (fun e => e.1 ∈ U) = ∅ := by
        rw [filter_eq_empty_iff]; intro e _ he; rw [card_eq_zero.1 h0] at he; exact notMem_empty _ he
      rw [this, card_empty, Nat.cast_zero, zero_mul]; positivity
    · have hUpos : (0 : ℝ) < U.card := by exact_mod_cast h0
      have h4 : ((Eok E S M₁ M₂).filter fun e => e.1 ∈ U).card ≤ U.card * D := by
        have hmaps : ∀ e ∈ (Eok E S M₁ M₂).filter (fun e => e.1 ∈ U), e.1 ∈ U := fun e he => (mem_filter.1 he).2
        rw [card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun z _ => (card_le_card fun e he => ?_).trans (hD z)
        obtain ⟨he, hz⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 (mem_filter.1 he).1).1).1, hz⟩
      have h5 : ((((Eok E S M₁ M₂).filter fun e => e.1 ∈ U).card : ℕ) : ℝ) ≤ U.card * D := by exact_mod_cast h4
      calc _ ≤ (U.card * D : ℝ) * (C * q / U.card) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = C * D * q := by field_simp
  have h6 : |((Ebad E S M₁ M₂).card : ℝ) * q| = (Ebad E S M₁ M₂).card * q := abs_of_nonneg (by positivity)
  calc _ ≤ |∑ e ∈ Eok E S M₁ M₂, f e| + |((Ebad E S M₁ M₂).card : ℝ) * q| := abs_sub _ _
    _ ≤ C * D * q + (Ebad E S M₁ M₂).card * q := by
        rw [h6]; exact add_le_add ((abs_sum_le_sum_abs _ _).trans h3) le_rfl
    _ = _ := by ring

/-! ## The states of the recursion -/

/-- The state after the removal of `s` edges. -/
structure St (E : Finset (α × α)) (K f D q s : ℕ) (S : Finset α) (M₁ M₂ : Perm α) : Prop where
  h₁ : M₁ ∈ mOn S
  h₂ : M₂ ∈ mOn S
  card : S.card + 2 * s = K
  le : (Ein E S).card ≤ f
  ge : f ≤ (Ein E S).card + 2 * D * s
  bad : (Ebad E S M₁ M₂).card ≤ q + 2 * s

/-- At most one edge of an oriented set becomes an edge of `M` when `x` and `y` are removed. -/
theorem new_edge (hE : Orient E) (hM : M ∈ mOn S) (hx : e.1 ∈ S) (hy : e.2 ∈ S) (hne : e.1 ≠ e.2) (hMe : M e.1 ≠ e.2) :
    ((Ein E (S \ {e.1, e.2})).filter fun f => del M e.1 e.2 f.1 = f.2 ∧ M f.1 ≠ f.2).card ≤ 1 := by
  rw [card_le_one]
  have key : ∀ f ∈ (Ein E (S \ {e.1, e.2})).filter (fun f => del M e.1 e.2 f.1 = f.2 ∧ M f.1 ≠ f.2),
      f ∈ E ∧ (f = (M e.1, M e.2) ∨ f = (M e.2, M e.1)) := by
    intro f hf
    obtain ⟨hf, h1, h2⟩ := mem_filter.1 hf
    obtain ⟨hfE, h3, _⟩ := mem_filter.1 hf
    refine ⟨hfE, ?_⟩
    rw [mem_sdiff, mem_insert, mem_singleton] at h3
    rw [del_apply hM hx hy hne hMe, if_neg h3.2] at h1
    split_ifs at h1 with a1 a2
    · exact Or.inl (Prod.ext a1 h1.symm)
    · exact Or.inr (Prod.ext a2 h1.symm)
    · exact absurd h1 h2
  intro f hf g hg
  obtain ⟨f1, f2⟩ := key f hf
  obtain ⟨g1, g2⟩ := key g hg
  rcases f2 with rfl | rfl <;> rcases g2 with rfl | rfl
  · rfl
  · exact absurd g1 (hE _ f1).2
  · exact absurd g1 (hE _ f1).2
  · rfl

theorem St.next {K f D q s : ℕ} (hE : Orient E) (hD : ∀ z, (E.filter fun e => e.1 = z ∨ e.2 = z).card ≤ D)
    (h : St E K f D q s S M₁ M₂) (he : e ∈ Eok E S M₁ M₂) :
    St E K f D q (s + 1) (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) := by
  obtain ⟨he, n₁, n₂⟩ := mem_filter.1 he
  obtain ⟨heE, he1, he2⟩ := mem_filter.1 he
  have hne := (hE e heE).1
  have hsub : ({e.1, e.2} : Finset α) ⊆ S := by
    intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hcard : (S \ {e.1, e.2}).card + 2 = S.card := by
    have := card_le_card hsub
    rw [card_pair hne] at this
    rw [card_sdiff_of_subset hsub, card_pair hne]; omega
  have hEin : Ein E (S \ {e.1, e.2}) ⊆ Ein E S := fun f hf => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
    exact mem_filter.2 ⟨h1, (mem_sdiff.1 h2).1, (mem_sdiff.1 h3).1⟩
  refine ⟨del_mem h.h₁ he1 he2 hne n₁, del_mem h.h₂ he1 he2 hne n₂, ?_, (card_le_card hEin).trans h.le, ?_, ?_⟩
  · have := h.card; omega
  · have h1 : Ein E S ⊆ Ein E (S \ {e.1, e.2}) ∪ ((E.filter fun f => f.1 = e.1 ∨ f.2 = e.1) ∪
        E.filter fun f => f.1 = e.2 ∨ f.2 = e.2) := by
      intro f hf
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
      rw [mem_union, mem_union, mem_filter, mem_filter]
      by_cases a : (f.1 = e.1 ∨ f.2 = e.1) ∨ f.1 = e.2 ∨ f.2 = e.2
      · rcases a with a | a
        · exact Or.inr (Or.inl ⟨h1, a⟩)
        · exact Or.inr (Or.inr ⟨h1, a⟩)
      · refine Or.inl (mem_filter.2 ⟨h1, ?_, ?_⟩) <;> rw [mem_sdiff, mem_insert, mem_singleton] <;>
          refine ⟨by assumption, ?_⟩ <;> tauto
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h3 := h.ge
    have h4 := hD e.1
    have h5 := hD e.2
    have : 2 * D * (s + 1) = 2 * D * s + 2 * D := by ring
    omega
  · have h1 : Ebad E (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) ⊆ Ebad E S M₁ M₂ ∪
        (((Ein E (S \ {e.1, e.2})).filter fun f => del M₁ e.1 e.2 f.1 = f.2 ∧ M₁ f.1 ≠ f.2) ∪
          (Ein E (S \ {e.1, e.2})).filter fun f => del M₂ e.1 e.2 f.1 = f.2 ∧ M₂ f.1 ≠ f.2) := by
      intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.1 hf
      rw [mem_union, mem_union, mem_filter, mem_filter, Ebad, mem_filter]
      by_cases a : M₁ f.1 = f.2 ∨ M₂ f.1 = f.2
      · exact Or.inl ⟨hEin h1, a⟩
      · rw [not_or] at a
        rcases h2 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2, a.1⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, a.2⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h3 := h.bad
    have h4 := new_edge hE h.h₁ he1 he2 hne n₁
    have h5 := new_edge hE h.h₂ he1 he2 hne n₂
    omega

/-- **The first moment of a state**: `#E / K + η`. -/
theorem state_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α}
    {E : Finset (α × α)} {K f D q s R : ℕ} {B : ℝ}, Orient E → (∀ z, (E.filter fun e => e.1 = z ∨ e.2 = z).card ≤ D) →
      St E K f D q s S M₁ M₂ → s ≤ R → 4 * R + 8 ≤ K → (f : ℝ) ≤ B * K → 0 ≤ B →
      |∑ e ∈ Eok E S M₁ M₂, (Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) : ℝ) - f / K * Q S M₁ M₂| ≤
        (2 * (C * D + q + 2 * R + 2 * D * R + B * (2 * R + 2)) / K) * Q S M₁ M₂ := by
  obtain ⟨C, hC, h⟩ := first_moment
  refine ⟨C, hC, ?_⟩
  intro α _ _ S M₁ M₂ E K f D q s R B hE hD hst hsR hK hfB hB
  obtain ⟨j', hj'⟩ : ∃ j', S.card = 2 * (j' + 2) := by
    have := card_even hst.h₁
    obtain ⟨m, hm⟩ := this
    have := hst.card
    exact ⟨m - 2, by omega⟩
  have hD' : ∀ z, (E.filter fun e => e.1 = z).card ≤ D := fun z =>
    (card_le_card fun e he => by rw [mem_filter] at he ⊢; exact ⟨he.1, Or.inl he.2⟩).trans (hD z)
  have h1 := h hE hD' hst.h₁ hst.h₂ hj'
  set Sg : ℝ := ∑ e ∈ Eok E S M₁ M₂, (Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) : ℝ) with hSg
  set Qv : ℝ := ((Q S M₁ M₂ : ℕ) : ℝ) with hQv
  have hQ0 : 0 ≤ Qv := Nat.cast_nonneg _
  have c1 : ((Ein E S).card : ℝ) ≤ f := by exact_mod_cast hst.le
  have c2 : (f : ℝ) ≤ (Ein E S).card + 2 * D * s := by exact_mod_cast hst.ge
  have c3 : ((Ebad E S M₁ M₂).card : ℝ) ≤ q + 2 * s := by exact_mod_cast hst.bad
  have c4 : (s : ℝ) ≤ R := by exact_mod_cast hsR
  have c5 : (4 * R + 8 : ℝ) ≤ K := by exact_mod_cast hK
  have c6 : 2 * ((j' : ℝ) + 1) + 2 * s + 2 = K := by
    have := hst.card
    rw [hj'] at this
    exact_mod_cast (by omega : 2 * (j' + 1) + 2 * s + 2 = K)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) < K := by linarith
  set L : ℝ := 2 * ((j' : ℝ) + 1) with hL
  have hLK : (K : ℝ) / 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hDs : 2 * (D : ℝ) * s ≤ 2 * D * R := mul_le_mul_of_nonneg_left c4 (by positivity)
  -- the two errors
  have g1 : |L * Sg - f * Qv| ≤ (C * D + q + 2 * R + 2 * D * R) * Qv := by
    have e : L * Sg - f * Qv = (L * Sg - (Ein E S).card * Qv) - (f - (Ein E S).card) * Qv := by ring
    have h2 : |(f - (Ein E S).card : ℝ) * Qv| ≤ 2 * D * R * Qv := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) hQ0)]
      exact mul_le_mul_of_nonneg_right (by linarith) hQ0
    have h3 : (C * D + (Ebad E S M₁ M₂).card) * Qv ≤ (C * D + q + 2 * R) * Qv :=
      mul_le_mul_of_nonneg_right (by linarith) hQ0
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (h1.trans h3) h2).trans_eq (by ring))
  have g2 : |(f : ℝ) * Qv - L * (f / K * Qv)| ≤ B * (2 * R + 2) * Qv := by
    have e : (f : ℝ) * Qv - L * (f / K * Qv) = f / K * (K - L) * Qv := by field_simp
    have h2 : (f : ℝ) / K ≤ B := by rw [div_le_iff₀ hK0]; exact hfB
    have h3 : 0 ≤ (f : ℝ) / K := by positivity
    rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg h3 (by linarith)) hQ0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 (by linarith) (by linarith) hB) hQ0
  have g3 : L * |Sg - f / K * Qv| ≤ (C * D + q + 2 * R + 2 * D * R + B * (2 * R + 2)) * Qv := by
    have e0 : L * |Sg - f / K * Qv| = |L * (Sg - f / K * Qv)| := by rw [abs_mul, abs_of_pos hL0]
    rw [e0]
    have e : L * (Sg - f / K * Qv) = (L * Sg - f * Qv) + (f * Qv - L * (f / K * Qv)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add g1 g2).trans_eq (by ring))
  set Z := C * D + q + 2 * R + 2 * D * R + B * (2 * R + 2) with hZ
  obtain ⟨A, hA⟩ : ∃ A, A = |Sg - f / K * Qv| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ abs_nonneg _
  rw [← hA] at g3 ⊢
  have e : 2 * Z / K * Qv = 2 * Z * Qv / K := by ring
  rw [e, le_div_iff₀ hK0]
  nlinarith [mul_le_mul_of_nonneg_right hLK hA0]

/-! ## All the moments -/

theorem moments {K f D q R : ℕ} {η B : ℝ} (hE : Orient E)
    (hD : ∀ z, (E.filter fun e => e.1 = z ∨ e.2 = z).card ≤ D) (hK : 4 * R + 8 ≤ K) (hη : 0 ≤ η)
    (hB : (f : ℝ) / K + η ≤ B)
    (hone : ∀ (s : ℕ) (S : Finset α) (M₁ M₂ : Perm α), s ≤ R → St E K f D q s S M₁ M₂ →
      |∑ e ∈ Eok E S M₁ M₂, (Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) : ℝ) - f / K * Q S M₁ M₂| ≤
        η * Q S M₁ M₂) :
    ∀ (r s : ℕ) (S : Finset α) (M₁ M₂ : Perm α), s + r ≤ R → St E K f D q s S M₁ M₂ →
      |Wr E r S M₁ M₂ - (f / K) ^ r * Q S M₁ M₂| ≤ r * η * B ^ (r - 1) * Q S M₁ M₂ := by
  have hμ : (0 : ℝ) ≤ f / K := by positivity
  have hB0 : 0 ≤ B := by linarith
  intro r
  induction r with
  | zero => intro s S M₁ M₂ _ _; rw [Wr_zero]; simp
  | succ r ih =>
    intro s S M₁ M₂ hs hst
    have h1 := hone s S M₁ M₂ (by omega) hst
    have hcard := hst.card
    rw [Wr_succ hE hst.h₁ hst.h₂ (by omega)]
    set μ : ℝ := f / K with hμd
    set P : α × α → ℝ := fun e => Q (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) with hP
    set q0 : ℝ := ((Q S M₁ M₂ : ℕ) : ℝ) with hq0
    have hq : 0 ≤ q0 := Nat.cast_nonneg _
    have h2 : |∑ e ∈ Eok E S M₁ M₂, Wr E r (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) -
        μ ^ r * ∑ e ∈ Eok E S M₁ M₂, P e| ≤ r * η * B ^ (r - 1) * ∑ e ∈ Eok E S M₁ M₂, P e := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ih (s + 1) _ _ _ (by omega) (hst.next hE hD he))
    have h3 : ∑ e ∈ Eok E S M₁ M₂, P e ≤ B * q0 := by
      have := (abs_le.1 h1).2
      nlinarith
    have hμB : μ ≤ B := by linarith
    have h4 : μ ^ r ≤ B ^ r := pow_le_pow_left₀ hμ hμB r
    have e : ∑ e ∈ Eok E S M₁ M₂, Wr E r (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) - μ ^ (r + 1) * q0 =
        (∑ e ∈ Eok E S M₁ M₂, Wr E r (S \ {e.1, e.2}) (del M₁ e.1 e.2) (del M₂ e.1 e.2) -
          μ ^ r * ∑ e ∈ Eok E S M₁ M₂, P e) + μ ^ r * (∑ e ∈ Eok E S M₁ M₂, P e - μ * q0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hμ r)]
    have h5 : (r : ℝ) * η * B ^ (r - 1) * ∑ e ∈ Eok E S M₁ M₂, P e ≤ r * η * B ^ r * q0 := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp
      · have h6 : B ^ r = B ^ (r - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel h0]
        rw [h6]
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (r : ℝ) * η * B ^ (r - 1))
        refine this.trans_eq (by ring)
    have h7 : μ ^ r * |∑ e ∈ Eok E S M₁ M₂, P e - μ * q0| ≤ B ^ r * (η * q0) :=
      mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
    refine (add_le_add (h2.trans h5) h7).trans_eq ?_
    rw [Nat.add_sub_cancel]; push_cast; ring

/-! ## Bonferroni -/

/-- The truncated inclusion-exclusion. -/
theorem bonferroni (X R : ℕ) :
    |(if X = 0 then (1 : ℝ) else 0) - ∑ r ∈ range R, (-1 : ℝ) ^ r * ((X.descFactorial r : ℝ) / r.factorial)| ≤
      (X.descFactorial R : ℝ) / R.factorial := by
  have hc : ∀ r, ((X.descFactorial r : ℝ) / r.factorial) = (X.choose r : ℝ) := by
    intro r
    have : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  simp only [hc]
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simp only [range_zero, sum_empty, sub_zero, Nat.choose_zero_right, Nat.cast_one]
    split_ifs <;> simp
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    rw [if_pos rfl, sum_eq_single 0]
    · simp
    · intro r _ hr; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro h; simp at h
  · obtain ⟨X, rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
    have h := Int.alternating_sum_range_choose_eq_choose (n := X) (m := R)
    have h' : ∑ r ∈ range (R + 1), (-1 : ℝ) ^ r * ((X + 1).choose r : ℝ) = (-1) ^ R * (X.choose R : ℝ) := by
      exact_mod_cast h
    rw [if_neg (by omega), h', zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    exact_mod_cast (Nat.choose_succ_succ X R ▸ Nat.le_add_right _ _)

/-- **One cell.** The number of the matchings which close `M₁` and `M₂` and avoid `E`. -/
theorem avoid : ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] {S : Finset α} {M₁ M₂ : Perm α}
    {E : Finset (α × α)} {D q R : ℕ} {B η : ℝ}, Orient E → (∀ z, (E.filter fun e => e.1 = z ∨ e.2 = z).card ≤ D) →
      M₁ ∈ mOn S → M₂ ∈ mOn S → (Ebad E S M₁ M₂).card ≤ q → 4 * R + 8 ≤ S.card → 2 * B ≤ R →
      2 * (C * D + q + 2 * R + 2 * D * R + B * (2 * R + 2)) / S.card ≤ η →
      ((Ein E S).card : ℝ) / S.card + η ≤ B → 0 ≤ B →
      |(((HH S M₁ M₂).filter fun G => ∀ e ∈ Ein E S, G e.1 ≠ e.2).card : ℝ) -
          Real.exp (-((Ein E S).card / S.card)) * Q S M₁ M₂| ≤
        (2 * η * Real.exp B + 3 * (B ^ R / R.factorial)) * Q S M₁ M₂ := by
  obtain ⟨C, hC, h⟩ := state_moment
  refine ⟨C, hC, ?_⟩
  intro α _ _ S M₁ M₂ E D q R B η hE hD h₁ h₂ hq hK hBR hη hB hB0
  have hK0 : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  set K := S.card with hKd
  set f := (Ein E S).card with hf
  set μ : ℝ := (f : ℝ) / K with hμd
  have hμ : 0 ≤ μ := by positivity
  have hst : St E K f D q 0 S M₁ M₂ := ⟨h₁, h₂, by omega, le_rfl, by omega, by omega⟩
  -- signs
  have hBf : (f : ℝ) ≤ (μ : ℝ) * K := by rw [hμd]; field_simp; exact le_rfl
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  set Qv : ℝ := ((Q S M₁ M₂ : ℕ) : ℝ) with hQv
  have hQ0 : 0 ≤ Qv := Nat.cast_nonneg _
  have hμB : μ ≤ B := by linarith
  have hone : ∀ (s : ℕ) (S' : Finset α) (N₁ N₂ : Perm α), s ≤ R → St E K f D q s S' N₁ N₂ →
      |∑ e ∈ Eok E S' N₁ N₂, (Q (S' \ {e.1, e.2}) (del N₁ e.1 e.2) (del N₂ e.1 e.2) : ℝ) - f / K * Q S' N₁ N₂| ≤
        η * Q S' N₁ N₂ := fun s S' N₁ N₂ hs hst' =>
    (h hE hD hst' hs hK (hBf.trans (mul_le_mul_of_nonneg_right hμB hK0.le)) hB0).trans
      (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))
  have hmom : ∀ r ≤ R, |Wr E r S M₁ M₂ - μ ^ r * Qv| ≤ r * η * B ^ (r - 1) * Qv := fun r hr =>
    moments hE hD hK hη0 hB hone r 0 S M₁ M₂ (by omega) hst
  -- the count
  have hcount : (((HH S M₁ M₂).filter fun G => ∀ e ∈ Ein E S, G e.1 ≠ e.2).card : ℝ) =
      ∑ G ∈ HH S M₁ M₂, if Xe E S G = 0 then (1 : ℝ) else 0 := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun G hG => ?_
    refine if_congr ?_ rfl rfl
    unfold Xe
    rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h1 e he h2
      exact h1 e (mem_filter.2 ⟨he, h2.1, h2.2 ▸ mOn_apply_mem (mem_HH.1 hG).1 h2.1⟩) h2.2
    · intro h1 e he h2
      obtain ⟨he, h3, _⟩ := mem_filter.1 he
      exact h1 he ⟨h3, h2⟩
  -- the three errors
  have hfac : ∀ r : ℕ, (0 : ℝ) < r.factorial := fun r => by exact_mod_cast r.factorial_pos
  have e1 : |∑ G ∈ HH S M₁ M₂, (if Xe E S G = 0 then (1 : ℝ) else 0) -
      ∑ r ∈ range R, (-1 : ℝ) ^ r * (Wr E r S M₁ M₂ / r.factorial)| ≤ Wr E R S M₁ M₂ / R.factorial := by
    have : ∑ r ∈ range R, (-1 : ℝ) ^ r * (Wr E r S M₁ M₂ / r.factorial) =
        ∑ G ∈ HH S M₁ M₂, ∑ r ∈ range R, (-1 : ℝ) ^ r * (((Xe E S G).descFactorial r : ℝ) / r.factorial) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      unfold Wr
      rw [sum_div, mul_sum]
    rw [this, ← sum_sub_distrib]
    unfold Wr
    rw [sum_div]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun G _ => bonferroni _ _)
  have hw : ∀ r ≤ R, |Wr E r S M₁ M₂ / r.factorial - μ ^ r / r.factorial * Qv| ≤
      r * η * B ^ (r - 1) / r.factorial * Qv := by
    intro r hr
    have : Wr E r S M₁ M₂ / r.factorial - μ ^ r / r.factorial * Qv = (Wr E r S M₁ M₂ - μ ^ r * Qv) / r.factorial := by ring
    rw [this, abs_div, abs_of_pos (hfac r), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hmom r hr) (hfac r).le
  have hs : ∀ n : ℕ, ∑ r ∈ range n, (r : ℝ) * η * B ^ (r - 1) / r.factorial ≤ η * Real.exp B := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp; positivity
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
    have : ∑ r ∈ range n, ((r + 1 : ℕ) : ℝ) * η * B ^ r / (r + 1).factorial = η * ∑ r ∈ range n, B ^ r / r.factorial := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have := (hfac r).ne'
      rw [Nat.factorial_succ]; push_cast
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hB0 n) hη0
  have e2 : |∑ r ∈ range R, (-1 : ℝ) ^ r * (Wr E r S M₁ M₂ / r.factorial) - (∑ r ∈ range R, (-μ) ^ r / r.factorial) * Qv| ≤
      η * Real.exp B * Qv := by
    rw [sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun r : ℕ => (r : ℝ) * η * B ^ (r - 1) / r.factorial * Qv) fun r hr => ?_).trans ?_
    · have : (-1 : ℝ) ^ r * (Wr E r S M₁ M₂ / r.factorial) - (-μ) ^ r / r.factorial * Qv =
          (-1) ^ r * (Wr E r S M₁ M₂ / r.factorial - μ ^ r / r.factorial * Qv) := by
        rw [neg_pow μ r]; ring
      rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hw r (mem_range.1 hr).le
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hs R) hQ0
  have hpow : μ ^ R / R.factorial ≤ B ^ R / R.factorial :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hμ hμB R) (hfac R).le
  have e3 : Wr E R S M₁ M₂ / R.factorial ≤ (B ^ R / R.factorial + η * Real.exp B) * Qv := by
    have h1 := (abs_le.1 (hw R le_rfl)).2
    have h2 : (R : ℝ) * η * B ^ (R - 1) / R.factorial ≤ η * Real.exp B := by
      refine le_trans ?_ (hs (R + 1))
      exact single_le_sum (f := fun r : ℕ => (r : ℝ) * η * B ^ (r - 1) / r.factorial) (fun r _ => by positivity)
        (mem_range.2 (Nat.lt_succ_self R))
    have h3 := mul_le_mul_of_nonneg_right h2 hQ0
    have h4 := mul_le_mul_of_nonneg_right hpow hQ0
    nlinarith
  have e4 : |(∑ r ∈ range R, (-μ) ^ r / r.factorial) * Qv - Real.exp (-μ) * Qv| ≤ 2 * (B ^ R / R.factorial) * Qv := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hQ0]
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have h1 := Complex.exp_bound' (x := ((-μ : ℝ) : ℂ)) (n := R) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hμ, div_le_iff₀ (by positivity)]
      push_cast; linarith)
    have h2 : Complex.exp ((-μ : ℝ) : ℂ) - ∑ m ∈ range R, ((-μ : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
        ((Real.exp (-μ) - ∑ r ∈ range R, (-μ) ^ r / r.factorial : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hμ,
      abs_sub_comm] at h1
    linarith
  rw [hcount]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ G ∈ HH S M₁ M₂, (if Xe E S G = 0 then (1 : ℝ) else 0) := ⟨_, rfl⟩
  rw [← hA] at e1 ⊢
  have e5 := e1.trans e3
  rw [abs_le] at e5 e2 e4 ⊢
  constructor <;> nlinarith [e5.1, e5.2, e2.1, e2.2, e4.1, e4.2]

end

end HamiltonDecompositions.LH
