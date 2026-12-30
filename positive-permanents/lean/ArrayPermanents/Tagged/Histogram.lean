module

public import ArrayPermanents.Tagged.Mixed

@[expose] public section

/-! Histograms agree with the separate histograms on each part. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal SteinerMatchings SteinerMatchings.Exposure Real

namespace Tagged

variable {d n N : ℕ} {β H : ℝ} {D : Fin (d*n) → ℝ} {w : Weights d n}
variable {I : Type} [Fintype I] [DecidableEq I] {a : I → ℝ}
    {S : I → Finset (Fin d)} {μ : I → Weights d n}

open Function

def positions (S : I → Finset (Fin d)) (i : Fin d) : Finset I :=
  univ.filter (fun r => i ∈ S r)

theorem sizes (S : I → Finset (Fin d)) :
    ∑ i, (positions S i).card = (slots S).card := by
  simp only [positions,slots,card_filter,Fintype.sum_prod_type]
  rw [sum_comm]

theorem hist_tag (S : I → Finset (Fin d)) (v : I → Cell d n) (i : Fin d) (t : Fin n) :
    Words.hist (slots S) (readSlot (liftWords v)) (tag i t) =
      Words.hist (positions S i) (fun r => v r i) t := by
  rw [hist_slots,Words.hist,positions,filter_filter,card_filter]
  refine sum_congr rfl fun r _ => ?_
  simp only [Words.hist,liftWords,letters,tag,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases hv : v r i = t
  · have he : ((S r).filter fun a => a = i ∧ v r a = t) = (S r).filter (· = i) := by
      ext a
      simp only [mem_filter]
      aesop
    rw [he]
    by_cases hr : i ∈ S r <;> simp [hv,filter_eq',hr]
  · have he : ((S r).filter fun a => a = i ∧ v r a = t) = ∅ := by
      ext a
      simp only [mem_filter,notMem_empty,iff_false]
      aesop
    simp [he,hv]

theorem weight_eq (S : I → Finset (Fin d)) (v : I → Cell d n) :
    Exposure.weight β D S (liftWords v) =
    ∏ i, ∏ t ∈ Words.singles (Words.hist (positions S i) (fun r => v r i)),
      (β + D (tag i t)) := by
  simp only [Exposure.weight,Words.singles,prod_filter]
  rw [← finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro t _
  rw [← hist_tag]
  rfl

end Tagged

end

end ArrayPermanents
