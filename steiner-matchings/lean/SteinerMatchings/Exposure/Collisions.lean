module

public import SteinerMatchings.Exposure.Slots

@[expose] public section

/-! Accounting for internal collisions before averaging over the exposure order. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

variable {s : Finset (Fin d)} {x : Word d n}

/-- A full row without collisions may lose one position, since only its
proper marginals need be uniform. -/
def trim (s : Finset (Fin d)) (x : Word d n) : Finset (Fin d) :=
  if h : s.Nonempty ∧ s = univ ∧ Function.Injective x then s.erase (s.min' h.1) else s

def keep (s : Finset (Fin d)) (x : Word d n) := (trim s x).image x

def ties (s : Finset (Fin d)) (x : Word d n) := s.card - (s.image x).card

theorem trim_sub (s : Finset (Fin d)) (x : Word d n) : trim s x ⊆ s := by
  unfold trim
  split
  · exact erase_subset _ _
  · exact Subset.rfl

theorem keep_sub (s : Finset (Fin d)) (x : Word d n) : keep s x ⊆ s.image x :=
  image_mono x (trim_sub _ _)

theorem keep_eq (h : s ≠ univ) (x : Word d n) : keep s x = s.image x := by
  simp [keep,trim,h]

theorem keep_large (s : Finset (Fin d)) (x : Word d n) :
    (s.image x).card ≤ (keep s x).card + 1 := by
  unfold keep trim
  split
  · rename_i h
    rw [card_image_of_injective _ h.2.2,card_image_of_injective _ h.2.2,
      card_erase_add_one (min'_mem _ _)]
  · omega

theorem ties_sum (s : Finset (Fin d)) (x : Word d n) :
    ties s x + (s.image x).card = s.card :=
  Nat.sub_add_cancel card_image_le

theorem ties_zero (s : Finset (Fin d)) (x : Word d n) :
    ties s x = 0 ↔ Set.InjOn x s := by
  rw [← card_image_iff]
  have h := ties_sum s x
  omega

theorem repeat_bound (s : Finset (Fin d)) (x : Word d n) :
    ((s.image x) \ Words.singles (Words.hist s x)).card ≤ ties s x := by
  let A := s.image x
  let B := A \ Words.singles (Words.hist s x)
  have hc : ∑ i ∈ A, Words.hist s x i = s.card := by
    change (∑ i ∈ s.image x, (s.filter fun j => x j = i).card) = _
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun j hj => mem_image_of_mem x hj)]
  have he : B.card + A.card ≤ ∑ i ∈ A, Words.hist s x i := by
    rw [show B.card = ∑ i ∈ A, if i ∈ B then 1 else 0 by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show B ⊆ A from sdiff_subset)]
      simp,
      show A.card = ∑ _ ∈ A, (1:ℕ) by simp,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp := Words.hist_pos.mpr hi
    split
    · rename_i hu
      have hh := mt ((Words.mem_singles (d := Words.hist s x) (i := i)).mpr) (mem_sdiff.mp hu).2
      omega
    · omega
  rw [hc] at he
  exact Nat.le_sub_of_add_le he

variable (S : I → Finset (Fin d)) (v : I → Word d n) (i : I)

/-- A unique letter that is retained for the conditional estimate. -/
def marked (S : I → Finset (Fin d)) (v : I → Word d n) (i : I) :=
  keep (S i) (v i) ∩ unique S v i

theorem loss_bound :
    (keep (S i) (v i) ∩ lone (supports S v) i).card ≤
    (marked S v i).card + ties (S i) (v i) := by
  let U := keep (S i) (v i) ∩ lone (supports S v) i
  have h : marked S v i = U ∩ Words.singles (Words.hist (S i) (v i)) := by
    rw [marked,unique,← inter_assoc]
  have hh : U \ Words.singles (Words.hist (S i) (v i)) ⊆
      ((S i).image (v i)) \ Words.singles (Words.hist (S i) (v i)) :=
    sdiff_subset_sdiff (inter_subset_left.trans (keep_sub _ _)) Subset.rfl
  have hs := (card_le_card hh).trans (repeat_bound _ _)
  change U.card ≤ _
  rw [h]
  have hu := card_sdiff_add_card_inter U (Words.singles (Words.hist (S i) (v i)))
  omega

end Exposure

end

end SteinerMatchings
