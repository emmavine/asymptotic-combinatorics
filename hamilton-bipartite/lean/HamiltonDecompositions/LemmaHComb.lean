module

public import HamiltonDecompositions.Steps

/-!
# Lemma H, combinatorial part: the removal of an edge of `G`

A perfect matching of a finite set `S` is an involution which moves exactly the points of `S` (`mOn S`). `M ∪ G` is one
cycle when no proper non-empty part of `S` is stable by `M` and `G` (`One`). For a random `G` and a vertex `v`, the edge
`v u` of `G` is removed: `M v` and `M u` are joined in `M` (`del`), and the condition becomes the same one on
`S ∖ {v, u}`.
-/

@[expose] public section

namespace HamiltonDecompositions.LH

open Finset Equiv
open OneFactorizations.Common (mOn mem_mOn mOn_apply_mem mOn_eq_iff swap_mul_mem swap_mul_mem' card_mOn_edge card_mOn
  mOn_empty)
open scoped Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {S T : Finset α} {M M₁ M₂ G : Perm α} {u v x y : α}

/-- `T` is stable by `M`. -/
def Cl (M : Perm α) (T : Finset α) : Prop := ∀ x ∈ T, M x ∈ T

/-- `M ∪ G` is one cycle on `S`. -/
def One (S : Finset α) (M G : Perm α) : Prop := ∀ T ⊆ S, T.Nonempty → Cl M T → Cl G T → T = S

/-- `M` without the points `v` and `u`: their partners are joined. -/
def del (M : Perm α) (v u : α) : Perm α := swap v u * (swap (M v) u * M * swap (M v) u)

theorem inv_of_mem (h : M ∈ mOn S) (x : α) : M (M x) = x := (mem_mOn.1 h).1 x

theorem ne_of_mem (h : M ∈ mOn S) (hx : x ∈ S) : M x ≠ x := ((mem_mOn.1 h).2 x).2 hx

theorem eq_of_notMem (h : M ∈ mOn S) (hx : x ∉ S) : M x = x := by
  by_contra hc; exact hx (((mem_mOn.1 h).2 x).1 hc)

theorem del_apply (h : M ∈ mOn S) (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hM : M v ≠ u) (x : α) :
    del M v u x = if x = v ∨ x = u then x else if x = M v then M u else if x = M u then M v else M x := by
  have hinv := inv_of_mem h
  have h1 := ne_of_mem h hv
  have h2 := ne_of_mem h hu
  have h3 : M u ≠ v := fun e => hM (by rw [← e, hinv])
  have h4 : M v ≠ M u := fun e => hvu (M.injective e)
  unfold del
  simp only [Perm.mul_apply, swap_apply_def]
  by_cases a1 : x = v
  · subst a1; simp [h1.symm, hvu, hM]
  by_cases a2 : x = u
  · subst a2; simp [hinv, h1, h1.symm, hvu, hM.symm, hvu.symm]
  by_cases a3 : x = M v
  · subst a3; simp [h4.symm, h2, h3, a1, a2]
  by_cases a4 : x = M u
  · subst a4; simp [a2, a3, hinv, a1, h1, hM, hM.symm]
  have b1 : M x ≠ M v := fun e => a1 (M.injective e)
  have b2 : M x ≠ u := fun e => a4 (by rw [← e, hinv])
  have b3 : M x ≠ v := fun e => a3 (by rw [← e, hinv])
  simp [a1, a2, a3, a4, b1, b2, b3]

theorem del_mem (h : M ∈ mOn S) (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hM : M v ≠ u) :
    del M v u ∈ mOn (S \ {v, u}) := by
  have hinv := inv_of_mem h
  have h1 := ne_of_mem h hv
  have h2 := ne_of_mem h hu
  have h3 : M u ≠ v := fun e => hM (by rw [← e, hinv])
  have h4 : M v ≠ M u := fun e => hvu (M.injective e)
  have key := del_apply h hv hu hvu hM
  rw [mem_mOn]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [key x]
    by_cases a1 : x = v ∨ x = u
    · rw [if_pos a1, key x, if_pos a1]
    rw [if_neg a1]
    rw [not_or] at a1
    by_cases a3 : x = M v
    · rw [if_pos a3, key, if_neg (by simp [h3, h2]), if_neg h4.symm, if_pos rfl, a3]
    rw [if_neg a3]
    by_cases a4 : x = M u
    · rw [if_pos a4, key, if_neg (by simp [h1, hM]), if_pos rfl, a4]
    have b1 : M x ≠ M v := fun e => a1.1 (M.injective e)
    have b2 : M x ≠ u := fun e => a4 (by rw [← e, hinv])
    have b3 : M x ≠ v := fun e => a3 (by rw [← e, hinv])
    have b4 : M x ≠ M u := fun e => a1.2 (M.injective e)
    rw [if_neg a4, key, if_neg (by simp [b2, b3]), if_neg b1, if_neg b4, hinv]
  · rw [key x, mem_sdiff, mem_insert, mem_singleton]
    by_cases a1 : x = v ∨ x = u
    · simp [a1]
    rw [if_neg a1]
    by_cases a3 : x = M v
    · rw [if_pos a3]; subst a3
      simp [h4.symm, a1, mOn_apply_mem h hv]
    rw [if_neg a3]
    by_cases a4 : x = M u
    · rw [if_pos a4]; subst a4
      simp [h4, a1, mOn_apply_mem h hu]
    rw [if_neg a4, (mem_mOn.1 h).2 x]
    simp [a1]

/-- The remaining matching. -/
theorem rest_apply (h : G ∈ mOn S) (hG : G v = u) (x : α) :
    (swap v u * G) x = if x = v ∨ x = u then x else G x := by
  have hinv := inv_of_mem h
  have hu : G u = v := by rw [← hG, hinv]
  rw [Perm.mul_apply, swap_apply_def]
  by_cases a1 : x = v
  · subst a1; simp [hG]
  by_cases a2 : x = u
  · subst a2; simp [hu]
  have b1 : G x ≠ v := fun e => a2 (by rw [← hG, ← e, hinv])
  have b2 : G x ≠ u := fun e => a1 (by rw [← hinv x, e, hu])
  simp [a1, a2, b1, b2]

/-- **Contraction.** `M ∪ G` is one cycle if and only if it is still one cycle after the removal of the edge `v u` of
`G`. -/
theorem one_del (hM : M ∈ mOn S) (hG : G ∈ mOn S) (hv : v ∈ S) (hGv : G v = u) (hMv : M v ≠ u) :
    One S M G ↔ One (S \ {v, u}) (del M v u) (swap v u * G) := by
  have hu : u ∈ S := hGv ▸ mOn_apply_mem hG hv
  have hvu : v ≠ u := fun e => ne_of_mem hG hv (hGv.trans e.symm)
  have hinv := inv_of_mem hM
  have hGu : G u = v := by rw [← hGv, inv_of_mem hG]
  have h1 := ne_of_mem hM hv
  have h2 := ne_of_mem hM hu
  have h3 : M u ≠ v := fun e => hMv (by rw [← e, hinv])
  have key := del_apply hM hv hu hvu hMv
  have keyG := rest_apply hG hGv
  have hMvS := mOn_apply_mem hM hv
  have hMuS := mOn_apply_mem hM hu
  constructor
  · intro h T hT hTne c1 c2
    have hvT : v ∉ T := fun e => by have := hT e; simp at this
    have huT : u ∉ T := fun e => by have := hT e; simp at this
    have hTS : T ⊆ S := fun x hx => (mem_sdiff.1 (hT hx)).1
    have hne : ∀ x ∈ T, ¬(x = v ∨ x = u) := by
      rintro x hx (rfl | rfl)
      exacts [hvT hx, huT hx]
    by_cases hc : M v ∈ T
    · have hc' : M u ∈ T := by
        have := c1 _ hc
        rwa [key, if_neg (hne _ hc), if_pos rfl] at this
      have : insert v (insert u T) = S := by
        refine h _ ?_ ⟨v, by simp⟩ ?_ ?_
        · intro x hx
          rw [mem_insert, mem_insert] at hx
          rcases hx with rfl | rfl | hx
          exacts [hv, hu, hTS hx]
        · intro x hx
          rw [mem_insert, mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · simp [hc]
          · simp [hc']
          · have := c1 x hx
            rw [key, if_neg (hne x hx)] at this
            split_ifs at this with e1 e2
            · rw [e1, hinv]; simp
            · rw [e2, hinv]; simp
            · simp [this]
        · intro x hx
          rw [mem_insert, mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · simp [hGv]
          · simp [hGu]
          · have := c2 x hx
            rw [keyG, if_neg (hne x hx)] at this
            simp [this]
      rw [← this]
      ext x
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · intro hx; exact ⟨Or.inr (Or.inr hx), hne x hx⟩
      · rintro ⟨e | e | e, h'⟩
        exacts [absurd (Or.inl e) h', absurd (Or.inr e) h', e]
    · exfalso
      have hc' : M u ∉ T := by
        intro hc'
        have := c1 _ hc'
        rw [key, if_neg (hne _ hc'), if_neg (fun e => hvu (M.injective e).symm), if_pos rfl] at this
        exact hc this
      have : T = S := by
        refine h T hTS hTne ?_ ?_
        · intro x hx
          have := c1 x hx
          rwa [key, if_neg (hne x hx), if_neg (fun e : x = M v => hc (by rw [← e]; exact hx)),
            if_neg (fun e : x = M u => hc' (by rw [← e]; exact hx))] at this
        · intro x hx
          have := c2 x hx
          rwa [keyG, if_neg (hne x hx)] at this
      exact hvT (this ▸ hv)
  · intro h T hT hTne c1 c2
    have hinvG := inv_of_mem hG
    have huv : v ∈ T ↔ u ∈ T :=
      ⟨fun e => by have := c2 v e; rwa [hGv] at this, fun e => by have := c2 u e; rwa [hGu] at this⟩
    have hMm : ∀ x, x ∈ T ↔ M x ∈ T := fun x => ⟨c1 x, fun e => by have := c1 _ e; rwa [hinv] at this⟩
    have hT' : T \ {v, u} ⊆ S \ {v, u} := sdiff_subset_sdiff hT (Subset.refl _)
    have c1' : Cl (del M v u) (T \ {v, u}) := by
      intro x hx
      rw [mem_sdiff, mem_insert, mem_singleton] at hx
      rw [key, if_neg hx.2]
      split_ifs with e1 e2
      · have : v ∈ T := by rw [hMm, ← e1]; exact hx.1
        rw [mem_sdiff]
        exact ⟨c1 _ (huv.1 this), by simp [h3, h2]⟩
      · have : u ∈ T := by rw [hMm, ← e2]; exact hx.1
        rw [mem_sdiff]
        exact ⟨c1 _ (huv.2 this), by simp [h1, hMv]⟩
      · rw [mem_sdiff, mem_insert, mem_singleton]
        refine ⟨c1 x hx.1, ?_⟩
        rintro (e | e)
        · exact e1 (by rw [← e, hinv])
        · exact e2 (by rw [← e, hinv])
    have c2' : Cl (swap v u * G) (T \ {v, u}) := by
      intro x hx
      rw [mem_sdiff, mem_insert, mem_singleton] at hx
      rw [keyG, if_neg hx.2, mem_sdiff, mem_insert, mem_singleton]
      refine ⟨c2 x hx.1, ?_⟩
      rintro (e | e)
      · exact hx.2 (Or.inr (by rw [← hinvG x, e, hGv]))
      · exact hx.2 (Or.inl (by rw [← hinvG x, e, hGu]))
    have hne : (T \ {v, u}).Nonempty := by
      by_cases hvT : v ∈ T
      · exact ⟨M v, by rw [mem_sdiff]; exact ⟨c1 v hvT, by simp [h1, hMv]⟩⟩
      · obtain ⟨x, hx⟩ := hTne
        refine ⟨x, ?_⟩
        rw [mem_sdiff, mem_insert, mem_singleton]
        refine ⟨hx, ?_⟩
        rintro (rfl | rfl)
        exacts [hvT hx, hvT (huv.2 hx)]
    have he := h _ hT' hne c1' c2'
    have hvT : v ∈ T := by
      have : M v ∈ T \ {v, u} := by rw [he, mem_sdiff]; exact ⟨hMvS, by simp [h1, hMv]⟩
      rw [hMm]; exact (mem_sdiff.1 this).1
    refine Subset.antisymm hT fun x hx => ?_
    by_cases e : x = v ∨ x = u
    · rcases e with rfl | rfl
      exacts [hvT, huv.1 hvT]
    · have : x ∈ T \ {v, u} := by rw [he, mem_sdiff]; exact ⟨hx, by simpa using e⟩
      exact (mem_sdiff.1 this).1

/-- If `v u` is an edge of both matchings, there is a cycle of length two. -/
theorem not_one (hc : 2 < S.card) (hM : M ∈ mOn S) (hG : G ∈ mOn S) (hv : v ∈ S) (e : M v = G v) : ¬One S M G := by
  intro h
  have : ({v, G v} : Finset α) = S := by
    refine h _ ?_ ⟨v, by simp⟩ ?_ ?_
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hv, mOn_apply_mem hG hv]
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [e]
      · rw [← e, inv_of_mem hM]; simp
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp
      · rw [inv_of_mem hG]; simp
  have h2 := card_le_two (a := v) (b := G v)
  rw [this] at h2
  omega

/-- The number of matchings `G` such that `M₁ ∪ G` and `M₂ ∪ G` are both one cycle. -/
def Q (S : Finset α) (M₁ M₂ : Perm α) : ℕ := ((mOn S).filter fun G => One S M₁ G ∧ One S M₂ G).card

/-- **The recursion.** -/
theorem Q_rec (h₁ : M₁ ∈ mOn S) (h₂ : M₂ ∈ mOn S) (hv : v ∈ S) (hc : 2 < S.card) :
    Q S M₁ M₂ = ∑ u ∈ S \ {v, M₁ v, M₂ v}, Q (S \ {v, u}) (del M₁ v u) (del M₂ v u) := by
  unfold Q
  rw [card_eq_sum_card_fiberwise (f := fun G : Perm α => G v) (t := S \ {v, M₁ v, M₂ v})]
  · refine sum_congr rfl fun u hu => ?_
    rw [mem_sdiff, mem_insert, mem_insert, mem_singleton, not_or, not_or] at hu
    obtain ⟨hu, n1, n2, n3⟩ := hu
    refine card_bij' (fun σ _ => swap v u * σ) (fun τ _ => swap v u * τ) (fun σ hσ => ?_)
      (fun τ hτ => ?_) (fun σ _ => swap_mul_self_mul v u σ) (fun τ _ => swap_mul_self_mul v u τ)
    · obtain ⟨h, hσv⟩ := mem_filter.1 hσ
      obtain ⟨hσ, o1, o2⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨swap_mul_mem hσ (Ne.symm n1) hv hσv, (one_del h₁ hσ hv hσv (Ne.symm n2)).1 o1,
        (one_del h₂ hσ hv hσv (Ne.symm n3)).1 o2⟩
    · obtain ⟨hτ, o1, o2⟩ := mem_filter.1 hτ
      obtain ⟨hσ, hσv⟩ := swap_mul_mem' (Ne.symm n1) hv hu hτ
      have e : swap v u * (swap v u * τ) = τ := swap_mul_self_mul v u τ
      refine mem_filter.2 ⟨mem_filter.2 ⟨hσ, (one_del h₁ hσ hv hσv (Ne.symm n2)).2 ?_,
        (one_del h₂ hσ hv hσv (Ne.symm n3)).2 ?_⟩, hσv⟩
      · rw [e]; exact o1
      · rw [e]; exact o2
  · intro G hG
    obtain ⟨hG, o1, o2⟩ := mem_filter.1 (mem_coe.1 hG)
    simp only [coe_sdiff, Set.mem_diff, mem_coe, mem_insert, mem_singleton, not_or]
    exact ⟨mOn_apply_mem hG hv, ne_of_mem hG hv, fun e => not_one hc h₁ hG hv e.symm o1,
      fun e => not_one hc h₂ hG hv e.symm o2⟩

end

end HamiltonDecompositions.LH
