module

public import NearTransversals.PrincipalRows

@[expose] public section

/-! Adding one isolated component, described only by its row frequencies. -/

namespace NearTransversals.Reveal

open Finset Words
open scoped BigOperators Classical

noncomputable section

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [DecidableEq L]

def ExtendsBy (A : I → Finset L) (B : J → Finset L) (S : Finset L) :=
  ∀ T, freq B T = (if S = T then needed S else 0) + freq A T

variable {A : I → Finset L} {B : J → Finset L} {S T : Finset L}

theorem ExtendsBy.pos (h : ExtendsBy A B S) : 0 < freq B S := by
  rw [h S,if_pos rfl,needed]
  split <;> omega

theorem ExtendsBy.mono (h : ExtendsBy A B S) (ht : 0 < freq A T) : 0 < freq B T := by
  rw [h T]; omega

theorem ExtendsBy.other (h : ExtendsBy A B S) (ht : T ≠ S) : freq B T = freq A T := by
  rw [h T,if_neg (Ne.symm ht),zero_add]

theorem ExtendsBy.iff (h : ExtendsBy A B S) (hs : ValidSize S) :
    PureRows B ↔ Avoid S A ∧ PureRows A := by
  constructor
  · intro hp
    obtain ⟨_,he,hd⟩ := hp.good S h.pos
    rw [h S,if_pos rfl] at he
    have hu (T : Finset L) (ht : 0 < freq A T) : T ≠ S := by rintro rfl; omega
    refine ⟨avoid_iff.mpr fun T ht => hd _ (h.mono ht) (hu T ht),Good.pure ?_⟩
    intro T ht
    obtain ⟨hv,hf,he'⟩ := hp.good T (h.mono ht)
    exact ⟨hv,(h.other (hu T ht)).symm.trans hf,fun _ hu hn => he' _ (h.mono hu) hn⟩
  · rintro ⟨hd,hp⟩
    have hz : freq A S = 0 := by
      by_contra hn
      have hh := avoid_iff.mp hd S (Nat.pos_of_ne_zero hn)
      exact hs.pos.ne_empty (disjoint_self.mp hh)
    apply Good.pure
    intro T ht
    by_cases hT : T = S
    · subst T
      refine ⟨hs,by rw [h S,if_pos rfl,hz,add_zero],?_⟩
      intro U hu hn
      rw [h.other hn] at hu
      exact avoid_iff.mp hd U hu
    rw [h.other hT] at ht
    obtain ⟨hv,hf,he⟩ := hp.good _ ht
    refine ⟨hv,(h.other hT).trans hf,?_⟩
    intro U hu hn
    by_cases hh : U = S
    · subst U
      exact (avoid_iff.mp hd T ht).symm
    rw [h.other hh] at hu
    exact he U hu hn

variable [Fintype L]

theorem counts_grouped (A : I → Finset L) (x : L) :
    counts A x = ∑ T, freq A T * (if x ∈ T then copies 3 T else 0) := by
  simp only [counts,multiplicity,owners,sum_filter]
  rw [← sum_fiberwise univ A (fun i => if x ∈ A i then copies 3 (A i) else 0)]
  refine sum_congr rfl fun T _ => ?_
  have he (i : I) (hi : i ∈ group A T) :
      (if x ∈ A i then copies 3 (A i) else 0) = (if x ∈ T then copies 3 T else 0) := by
    rw [mem_group.mp hi]
  unfold group at he
  rw [sum_congr rfl he,sum_const,smul_eq_mul]
  rfl

theorem ExtendsBy.counts_eq (h : ExtendsBy A B S) (x : L) :
    counts B x = (if x ∈ S then needed S * copies 3 S else 0) + counts A x := by
  rw [counts_grouped,counts_grouped A]
  simp only [h _,add_mul,ite_mul,zero_mul,sum_add_distrib,Finset.sum_ite_eq,mem_univ,
    if_true]
  rw [mul_ite,mul_zero]

theorem Avoid.zero (hd : Avoid S A) {x : L} (hx : x ∈ S) : counts A x = 0 := by
  rw [counts,multiplicity]
  apply sum_eq_zero
  intro i hi
  exact False.elim (disjoint_left.mp (hd i) hx (mem_owners.mp hi))

theorem ExtendsBy.main (h : ExtendsBy A B S) (hd : Avoid S A) :
    mainTerm (counts B) = value 1 (needed S * copies 3 S) ^ S.card * mainTerm (counts A) := by
  rw [mainTerm_full,mainTerm_full,← prod_const,← prod_ite_mem_eq S,← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [h.counts_eq]
  by_cases hx : x ∈ S
  · simp [hx,hd.zero hx]
  · simp [hx]

theorem ExtendsBy.value (h : ExtendsBy A B S) (hs : ValidSize S) :
    principalValue B = if Avoid S A then
      (if S.card = 1 then 2 else -1) * principalValue A else 0 := by
  by_cases hd : Avoid S A
  · have he := h.main hd
    have hh : Words.value 1 (needed S * copies 3 S) ^ S.card =
        if S.card = 1 then (2:ℂ) else -1 := by
      rcases hs with h1 | h3
      · norm_num [h1,needed,copies,repeated_three]
      · norm_num [h3,needed,copies,repeated_three]
    rw [hh] at he
    simp [principalValue,h.iff hs,hd,he,mul_ite]
  simp [principalValue,h.iff hs,hd]

end

end NearTransversals.Reveal
