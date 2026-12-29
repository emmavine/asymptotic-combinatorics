module

public import NearTransversals.SingleLaw
public import NearTransversals.SingleWord

@[expose] public section

/-! A single-block estimate for the mean contribution of arbitrary active rows. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n : ℕ} {a : Point n} {I : Type*} [Fintype I] [DecidableEq I] {E : System n}
    {lam R β : ℝ} {w : Array3 n}

theorem common_defect (hf : Frame w a lam) (hw : Polystochastic w) (hl : 3/4 ≤ lam) :
    Defect n (1-lam) (defects (common a)) where
  alphabet := by simp [Key]; omega
  nonneg _ := abs_nonneg _
  bounded p := (hf.defect hw hl).bounded (0,p.2)
  total := by
    have hh := hf.defect_sum hw hl 0
    rw [Fintype.sum_prod_type,Fintype.sum_unique]
    change (∑ x, defects a (0,x)) ≤ _
    have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hf.le)
    exact hh.trans (by linarith)

theorem mean_bound (hE : IsSteiner E) (hf : Frame (incidence E) a lam) (hl : 3/4 ≤ lam)
    (hr : Reserve n (Fintype.card I) β R (1-lam)) (K : I → Kind) :
    ‖mean (incidence E) a lam K‖ ≤ (2^35:ℝ)^Fintype.card I * Real.exp (3*R*β*n*(1-lam)) *
      β^(∑ i, width (K i).places.card) / Real.exp (Real.log R/6)^(∑ i, active (K i).places.card) := by
  have hw := incidence_poly hE
  have ha (b : Unit) : Words.Amplitude (Reveal.slice (common a) b) := hf.amplitude hw hl 0
  have he := hr.block_mean ha (common_defect hf hw hl) (fun i => kind_law hE hf hl hr (K i))
  rw [prod_push (fun j v => ‖Kind.weight (incidence E) a lam (K j) v‖)
    (fun j => letters (K j).places)] at he
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) he)
  exact sum_congr rfl fun v _ => by rw [norm_mul,norm_prod]; rfl

end

end NearTransversals.OneBlock
