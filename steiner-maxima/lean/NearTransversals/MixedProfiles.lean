module

public import NearTransversals.RowKinds

@[expose] public section

/-! A profile is a choice of one triple or one of three pairs at each active row. -/

namespace NearTransversals

open Finset Reveal Real
open scoped BigOperators Classical

noncomputable section

abbrev Choice3 := Option (Fin 3)

def chosen : Choice3 → Kind
  | none => .triple
  | some i => .pair i

abbrev MixedIndex (j h : ℕ) := Fin j ⊕ Fin 3 × Fin h

variable {j h n k m : ℕ} {a : Point n} {w : Array3 n} {lam R β : ℝ}

def profile (h : ℕ) (r : Fin j → Choice3) : MixedIndex j h → Kind :=
  Sum.elim (fun t => chosen (r t)) (fun p => .free p.1)

def Pass {I : Type*} [Fintype I] (m : ℕ) (K : I → Kind) : Prop :=
  ∀ i, (occurrences (fun t => (K t).places) i).card ≤ m

def mixedItem (w : Array3 n) (a : Point n) (lam : ℝ) (k m : ℕ)
    (j : ℕ) (r : Fin j → Choice3) : ℂ :=
  if Pass m (profile (n-k) r) then
    (k.choose j : ℂ) * (lam:ℂ)^(k-j) * rowMean w a lam (profile (n-k) r)
  else 0

def mixedSum (w : Array3 n) (a : Point n) (lam : ℝ) (k m : ℕ) :=
  ∑ j ∈ range (k+1), ∑ r : Fin j → Choice3, mixedItem w a lam k m j r

@[simp] theorem mixedIndex_card (j h : ℕ) : Fintype.card (MixedIndex j h) = j+3*h := by
  simp [MixedIndex]

theorem choice_card (j : ℕ) : Fintype.card (Fin j → Choice3) = 4^j := by
  simp [Choice3]

theorem chosen_width (r : Choice3) : width (chosen r).places.card = 2 := by
  cases r <;> simp [chosen,width]

theorem chosen_active (r : Choice3) : active (chosen r).places.card = 1 := by
  cases r <;> simp [chosen,active]

theorem profile_width (h : ℕ) (r : Fin j → Choice3) :
    ∑ t, width (profile h r t).places.card = 2*j+3*h := by
  rw [Fintype.sum_sum_type]
  simp only [profile,Sum.elim_inl,Sum.elim_inr,chosen_width,Kind.free_card,
    show width 1 = 1 by rfl]
  simp [mul_comm]

theorem profile_active (h : ℕ) (r : Fin j → Choice3) :
    ∑ t, active (profile h r t).places.card = j := by
  rw [Fintype.sum_sum_type]
  simp only [profile,Sum.elim_inl,Sum.elim_inr,chosen_active,Kind.free_card,
    show active 1 = 0 by rfl]
  simp

theorem Pass.length {I : Type*} [Fintype I] {K : I → Kind} (hp : Pass m K) :
    Fintype.card I ≤ 3*m := by
  have he : ∑ i, (occurrences (fun t => (K t).places) i).card =
      ∑ t, (K t).places.card := by
    simp only [occurrences,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by simp
  have hu := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
  refine le_trans ?_ hu
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun i _ => show 1 ≤ (K i).places.card from card_pos.mpr (K i).nonempty)

theorem Frame.profile_bound (hf : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam)
    (hr : Reserve n (j+3*h) β R (1-lam)) (r : Fin j → Choice3) :
    ‖rowMean w a lam (profile h r)‖ ≤ (2^35:ℝ)^(j+3*h) * exp (3*R*β*n*(1-lam)) *
      β^(2*j+3*h) / exp (log R/6)^j := by
  have he : Reserve n (Fintype.card (MixedIndex j h)) β R (1-lam) := by
    rwa [mixedIndex_card]
  simpa only [mixedIndex_card,profile_width,profile_active] using
    hf.rowMean_bound hw hl he (profile h r)

end

end NearTransversals
