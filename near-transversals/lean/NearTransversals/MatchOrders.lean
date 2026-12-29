module

public import NearTransversals.SingleTags
public import NearTransversals.Orderings
public import NearTransversals.PushLaw

@[expose] public section

/-! The support of an ordered triple and the unordered family of disjoint supports. -/

namespace NearTransversals.OneBlock

open Finset Function
open scoped Classical

noncomputable section

variable {n k : ℕ} {E : System n}

/-- Forgetting the orientation of a genuine block collects six equal masses. -/
theorem triple_mass (hE : IsSteiner E) {t : Finset (Fin n)} (ht : t ∈ E) :
    (∑ v : Box n, if unordered v = t then probability (incidence E) v else 0) = 6/(n:ℝ)^2 := by
  let S := univ.filter (fun v : Box n => unordered v = t)
  have hs : S.card = 6 := ordering_count t (hE.1 _ ht)
  have he (v : Box n) (hv : v ∈ S) : probability (incidence E) v = 1/(n:ℝ)^2 := by
    have hm : unordered v ∈ E := (mem_filter.mp hv).2.symm ▸ ht
    rw [unordered_three] at hm
    rw [probability,raw,incidence,if_pos (Or.inr hm)]
  rw [← sum_filter,sum_congr rfl he,sum_const,hs,nsmul_eq_mul]
  push_cast
  ring

def matchFamilies (E : System n) (k : ℕ) :=
  (E.powersetCard k).filter (fun M : System n => (M : Set (Finset (Fin n))).Pairwise Disjoint)

def matchLetter (v : Fin k → Box n) (p : Fin k × Fin 3) := v p.1 p.2

def matchFamily (v : Fin k → Box n) := unordered (fun t => unordered (v t))

theorem mem_matchFamilies {M : System n} :
    M ∈ matchFamilies E k ↔
      (M ⊆ E ∧ M.card = k) ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint := by
  rw [matchFamilies,mem_filter,mem_powersetCard]

theorem row_mem_family (v : Fin k → Box n) (t : Fin k) : unordered (v t) ∈ matchFamily v :=
  mem_image_of_mem (fun j => unordered (v j)) (mem_univ t)

theorem letter_mem_row (v : Fin k → Box n) (t : Fin k) (i : Fin 3) : v t i ∈ unordered (v t) :=
  mem_image_of_mem (v t) (mem_univ i)

theorem distinct_match_letters (hE : IsSteiner E) {v : Fin k → Box n}
    (hv : matchFamily v ∈ matchFamilies E k) : Injective (matchLetter v) := by
  obtain ⟨⟨hs,hc⟩,hd⟩ := mem_matchFamilies.mp hv
  have hi := (unordered_card (fun t => unordered (v t))).mp hc
  rintro ⟨t,i⟩ ⟨r,j⟩ he
  change v t i = v r j at he
  have ht : t = r := by
    by_contra hne
    have hh := hd (row_mem_family v t) (row_mem_family v r) (fun h => hne (hi h))
    exact disjoint_left.mp hh (letter_mem_row v t i) (he.symm ▸ letter_mem_row v r j)
  subst r
  have hj := (unordered_card (v t)).mp (hE.1 _ (hs (row_mem_family v t)))
  exact Prod.ext rfl (hj he)

theorem family_of_distinct {v : Fin k → Box n}
    (hp : (∏ t, probability (incidence E) (v t)) ≠ 0) (hi : Injective (matchLetter v)) :
    matchFamily v ∈ matchFamilies E k := by
  have he (t r : Fin k) (i j : Fin 3) (h : v t i = v r j) : t = r :=
    congrArg Prod.fst (show (t,i) = (r,j) from hi h)
  refine mem_matchFamilies.mpr ⟨⟨?_,(unordered_card _).mpr ?_⟩,?_⟩
  · intro s hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    have ht : probability (incidence E) (v t) ≠ 0 :=
      fun h => hp (prod_eq_zero (mem_univ t) h)
    rcases single_active E ht with hc | hm
    · have h : (t,(1 : Fin 3)) = (t,(0 : Fin 3)) := hi (hc 1)
      exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (congrArg Prod.snd h))
    · exact hm
  · intro t r ht
    change unordered (v t) = unordered (v r) at ht
    have hm : v t 0 ∈ unordered (v r) := ht ▸ letter_mem_row v t 0
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact he t r 0 j hj.symm
  · intro a ha b hb hab
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    obtain ⟨r,_,rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,_,hxi⟩ := mem_image.mp hx
    obtain ⟨j,_,hyj⟩ := mem_image.mp hy
    exact hab (congrArg (fun q => unordered (v q)) (he t r i j (hxi.trans hyj.symm)))

end

end NearTransversals.OneBlock
