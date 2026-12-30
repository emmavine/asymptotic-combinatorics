module

public import ArrayPermanents.Layers.Expansion
public import SteinerMatchings.Rows.Build

@[expose] public section

/-! The active rows, one extra letter per free place in each part. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Layers Tagged
open NearTransversals (herm)
open NearTransversals.Reveal (width)

namespace Profiles

variable {d n k j p l : ℕ} {w : Weights d n} {u : Bundle d n}

abbrev Index (d j p : ℕ) := Fin j ⊕ Fin d × Fin p
abbrev Choice (d j : ℕ) := Fin j → Mask d

def masks (p : ℕ) (c : Choice d j) : Index d j p → Finset (Fin d) :=
  Sum.elim (fun r => (c r).val) (fun x => {x.1})

def entries (w : Weights d n) (u : Bundle d n) (p : ℕ) (c : Choice d j) :
    Index d j p → Cell d n → ℂ :=
  Sum.elim (fun r => coeff w u (c r).val) (fun _ x => (prob w x:ℂ))

def bonuses (d j p : ℕ) (H : ℝ) : Index d j p → ℝ :=
  Sum.elim (fun _ => H) (fun _ => 1)

theorem bonus_prod (d j p : ℕ) (H : ℝ) :
    ∏ r, bonuses d j p H r = H^j := by
  rw [Fintype.prod_sum_type]
  simp [bonuses]

theorem size (d j p : ℕ) : Fintype.card (Index d j p) = j+d*p := by
  simp [Index]

theorem nonempty (p : ℕ) (c : Choice d j) (r : Index d j p) :
    (masks p c r).Nonempty := by
  cases r with
  | inl r => exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (c r).property)
  | inr x => exact singleton_nonempty _

theorem widths (p : ℕ) (c : Choice d j) :
    ∑ r, width (masks p c r).card = 2*j+d*p := by
  have he (r : Fin j) : (c r).val.card ≠ 1 := by have := (c r).property; omega
  rw [Fintype.sum_sum_type]
  simp [masks,width,he,mul_comm]

def chosen (c : Choice d j) (i : Fin d) : Finset (Fin j) :=
  univ.filter (fun r => i ∈ (c r).val)

theorem block_size (p : ℕ) (c : Choice d j) (i : Fin d) :
    (positions (masks p c) i).card = (chosen c i).card+p := by
  rw [positions,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,chosen,card_filter]
  congr 1
  simp [masks]

theorem block_le (hj : j ≤ k) (hk : k ≤ n) (c : Choice d j) (i : Fin d) :
    (positions (masks (n-k) c) i).card ≤ n := by
  rw [block_size]
  have := (card_le_univ (chosen c i)).trans_eq (Fintype.card_fin _)
  omega

theorem length_le (c : Choice d j) (hc : ∀ i, (positions (masks p c) i).card ≤ l) :
    j+d*p ≤ d*l := by
  have h := Exposure.slots_lower (nonempty p c)
  rw [size,← sizes] at h
  refine h.trans ((sum_le_sum (s := univ) (fun i _ => hc i)).trans_eq ?_)
  simp

end Profiles

end

end ArrayPermanents
