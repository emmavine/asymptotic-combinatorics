module

public import PlexMaximum.Rare.Weighted.Basic

@[expose] public section

/-! Greedy summation with ties, by induction on the rows that remain. -/

namespace PlexMaximum.Rare.Weighted

open Finset
open scoped Classical

noncomputable section

variable {m : ℕ} {w : Weight m} {S : Finset (Matching m)}

/-- Along one branch the already exposed entries are fixed. -/
def Agree (T : Finset (Fin m)) (A : Finset (Matching m)) : Prop :=
  ∀ p ∈ A, ∀ p' ∈ A, ∀ j ∉ T, choice j p = choice j p'

variable {T : Finset (Fin m)} {A : Finset (Matching m)} {i : Fin m}

theorem owner_mem (hi : i ∈ T) (f g : Equiv.Perm (Fin m)) (h : ∀ j ∉ T, f j = g j) :
    f.symm (g i) ∈ T := by
  by_contra ht
  have he : f.symm (g i) = i :=
    g.injective ((h _ ht).symm.trans (f.apply_symm_apply _))
  exact ht (by rw [he]; exact hi)

/-- Every distinct choice offered by the branch is available in every one of its matchings. -/
theorem choices_subset (q : Priorities m) (ha : Agree T A)
    (hi : i ∈ T) (hmax : ∀ j ∈ T, q j ≤ q i) {p : Matching m} (hp : p ∈ A) :
    A.image (choice i) ⊆ available q p i := by
  intro z hz
  obtain ⟨p',hp',rfl⟩ := mem_image.mp hz
  refine mem_filter.mpr ⟨mem_univ _,hmax _ ?_,hmax _ ?_⟩
  · exact owner_mem hi p.1 p'.1 (fun j hj => congrArg Prod.fst (ha p hp p' hp' j hj))
  · exact owner_mem hi p.2 p'.2 (fun j hj => congrArg Prod.snd (ha p hp p' hp' j hj))

theorem agree_fiber (ha : Agree T A) (i : Fin m) (z : Pair m) :
    Agree (T.erase i) (A.filter fun p => choice i p = z) := by
  intro p hp p' hp' j hj
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hp',he'⟩ := mem_filter.mp hp'
  by_cases h : j = i
  · subst j
    exact he.trans he'.symm
  exact ha p hp p' hp' j (fun hj' => hj (mem_erase.mpr ⟨h,hj'⟩))

theorem agree_empty (ha : Agree ∅ A) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp p' hp'
  have he (j) := ha p hp p' hp' j (notMem_empty j)
  exact Prod.ext (Equiv.ext fun j => congrArg Prod.fst (he j))
    (Equiv.ext fun j => congrArg Prod.snd (he j))

theorem greedy_rows (h : Regular w S) (q : Priorities m) (T : Finset (Fin m)) :
    ∀ A ⊆ S, Agree T A → (∑ p ∈ A, ∏ j ∈ T, share w q p j) ≤ 1 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro A hA ha
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst T
      simpa using (Nat.cast_le (α := ℝ)).mpr (agree_empty ha)
    rcases A.eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨i,hi,hmax⟩ := T.exists_max_image q hT
    let Z := A.image (choice i)
    let W := fun z : Pair m => w i z.1 z.2
    let D := ∑ z ∈ Z, W z
    have hD : 0 < D := by
      refine sum_pos (fun z hz => ?_) (he.image _)
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact h.positive p (hA hp) i
    have hd (p) (hp : p ∈ A) : D ≤ pool w q p i :=
      sum_le_sum_of_subset_of_nonneg (choices_subset q ha hi hmax hp)
        (fun z _ _ => h.nonneg _ _ _)
    have hmaps : ∀ p ∈ A, choice i p ∈ Z := fun _ hp => mem_image_of_mem _ hp
    rw [← sum_fiberwise_of_maps_to (g := choice i) hmaps
      (fun p => ∏ j ∈ T, share w q p j)]
    refine le_trans (b := ∑ z ∈ Z, W z / D) ?_ ?_
    · refine sum_le_sum fun z _ => ?_
      let F := A.filter fun p => choice i p = z
      have hF : F ⊆ S := (filter_subset _ _).trans hA
      have hstep := ih (T.erase i) (erase_ssubset hi) F hF (agree_fiber ha i z)
      have hW : 0 ≤ W z / D := div_nonneg (h.nonneg _ _ _) hD.le
      refine le_trans ?_ (mul_le_of_le_one_right hW hstep)
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',hz⟩ := mem_filter.mp hp
      rw [← mul_prod_erase T _ hi]
      refine mul_le_mul_of_nonneg_right ?_
        (prod_nonneg fun j _ => share_nonneg h (hA hp') q j)
      have hw : w i (p.1 i) (p.2 i) = W z := congrArg W hz
      rw [share,hw]
      exact div_le_div_of_nonneg_left (h.nonneg _ _ _) hD (hd p hp')
    rw [← sum_div]
    exact (div_self hD.ne').le

theorem greedy : Greedy := by
  intro m w S h q
  exact greedy_rows h q univ S (Subset.rfl) (fun _ _ _ _ j hj => (hj (mem_univ j)).elim)

end

end PlexMaximum.Rare.Weighted
