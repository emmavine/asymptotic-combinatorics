module

public import NearTransversals.SingleMean
public import NearTransversals.MixedSum

@[expose] public section

/-! A profile of active cubic and linear factors in one block. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal Real

abbrev Index (j h : ℕ) := Fin j ⊕ Fin h

variable {j h n k m : ℕ} {a : Point n} {E : System n} {lam R β : ℝ}

def singleProfile (h : ℕ) (r : Fin j → Choice3) : Index j h → Kind :=
  Sum.elim (fun t => chosen (r t)) (fun _ => .free 0)

def item (w : Array3 n) (a : Point n) (lam : ℝ) (k m : ℕ)
    (j : ℕ) (r : Fin j → Choice3) : ℂ :=
  if (slots (singleProfile (n-3*k) r)).card ≤ m then
    (k.choose j : ℂ) * (lam:ℂ)^(k-j) * mean w a lam (singleProfile (n-3*k) r)
  else 0

def series (w : Array3 n) (a : Point n) (lam : ℝ) (k m : ℕ) :=
  ∑ j ∈ range (k+1), ∑ r : Fin j → Choice3, item w a lam k m j r

theorem index_card (j h : ℕ) : Fintype.card (Index j h) = j+h := by
  simp [Index]

theorem single_width (h : ℕ) (r : Fin j → Choice3) :
    ∑ t, width (singleProfile h r t).places.card = 2*j+h := by
  rw [Fintype.sum_sum_type]
  simp only [singleProfile,Sum.elim_inl,Sum.elim_inr,chosen_width,Kind.free_card,
    show width 1 = 1 by rfl]
  simp [mul_comm]

theorem single_active_count (h : ℕ) (r : Fin j → Choice3) :
    ∑ t, active (singleProfile h r t).places.card = j := by
  rw [Fintype.sum_sum_type]
  simp only [singleProfile,Sum.elim_inl,Sum.elim_inr,chosen_active,Kind.free_card,
    show active 1 = 0 by rfl]
  simp

theorem single_bound (hE : IsSteiner E) (hf : Frame (incidence E) a lam) (hl : 3/4 ≤ lam)
    (hr : Reserve n (j+h) β R (1-lam)) (r : Fin j → Choice3) :
    ‖mean (incidence E) a lam (singleProfile h r)‖ ≤ (2^35:ℝ)^(j+h) *
      exp (3*R*β*n*(1-lam)) * β^(2*j+h) / exp (log R/6)^j := by
  have he : Reserve n (Fintype.card (Index j h)) β R (1-lam) := by rwa [index_card]
  simpa only [index_card,single_width,single_active_count] using
    mean_bound hE hf hl he (singleProfile h r)

end

end NearTransversals.OneBlock
