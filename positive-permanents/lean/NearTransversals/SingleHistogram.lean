module

public import NearTransversals.SingleTags

@[expose] public section

/-! Multiplicity of a letter in a row of changing arity and in a list of rows. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n : ℕ} {S : Places} {v : Box n}

theorem hist_row (hs : Shape S.card (letters S v)) (x : Fin n) :
    Words.hist S v x = if ((),x) ∈ letters S v then copies S.card (letters S v) else 0 := by
  by_cases hx : ((),x) ∈ letters S v
  · rw [if_pos hx]
    obtain ⟨i,hi,he⟩ := mem_letters.mp hx
    by_cases hr : Repeated S.card (letters S v)
    · rw [copies,if_pos hr,Words.hist,filter_true_of_mem]
      intro j hj
      exact congrArg Prod.snd ((card_le_one.mp hr.2.le) _ (mem_letters.mpr ⟨j,hj,rfl⟩) _ hx)
    have hc := hs.2.2.resolve_right hr
    rw [letters_card] at hc
    have hh := card_image_iff.mp hc
    have hf : S.filter (fun j => v j = x) = {i} := by
      ext j
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => hh h.1 hi (h.2.trans he.symm),by rintro rfl; exact ⟨hi,he⟩⟩
    rw [Words.hist,hf,card_singleton,copies_one.mpr hr]
  · rw [if_neg hx]
    apply Nat.eq_zero_of_not_pos
    rw [Words.hist_pos,mem_image]
    exact fun h => hx (mem_letters.mpr h)

variable {I : Type*} [Fintype I] [DecidableEq I]

def slots (K : I → Kind) : Finset (I × Fin 3) := univ.filter (fun p => p.2 ∈ (K p.1).places)

def readSlot (v : I → Box n) (p : I × Fin 3) := v p.1 p.2

def arity (K : I → Kind) (i : I) := (K i).places.card

def supports (K : I → Kind) (v : I → Box n) (i : I) := letters (K i).places (v i)

theorem slots_card (K : I → Kind) : (slots K).card = ∑ i, arity K i := by
  rw [slots,card_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => by simp [arity]

theorem rows_le_slots (K : I → Kind) : Fintype.card I ≤ (slots K).card := by
  rw [slots_card]
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using sum_le_sum (s := univ)
    (fun i _ => show 1 ≤ arity K i from card_pos.mpr (K i).nonempty)

theorem hist_slots (K : I → Kind) (v : I → Box n) (x : Fin n) :
    Words.hist (slots K) (readSlot v) x = ∑ i, Words.hist (K i).places (v i) x := by
  rw [Words.hist,slots,filter_filter,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Words.hist,card_filter]
  rw [← sum_filter,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  rw [mem_filter,mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

theorem hist_supports (K : I → Kind) (v : I → Box n) (h : Ordinary (arity K) (supports K v)) :
    Words.hist (slots K) (readSlot v) = Reveal.slice (Reveal.multiplicity (arity K) (supports K v)) () := by
  funext x
  rw [hist_slots,Reveal.slice,Reveal.multiplicity,owners,sum_filter]
  exact sum_congr rfl fun i _ => hist_row (h i) x

end

end NearTransversals.OneBlock
