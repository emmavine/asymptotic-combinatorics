module

public import SpectralFactors.Weights.Coefficients

@[expose] public section

/-! The three kernels for the internal graph, the cut and its negative part. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}

def wH (x y : V) := f.coeff true x y (strength R)
def wF (x y : V) := f.coeff false x y (f.tilt x y)
def wNeg (x y : V) (v w : Bool) := if v then 0 else f.wH x y v w

lemma wH_bound (H : Edges V) : Bounded H f.wH (weight R) :=
  fun x y _ => f.coeff_range (strength_abs f.scale) true x y

lemma wF_bound (H : Edges V) : Bounded H f.wF (weight R) :=
  fun x y _ => f.coeff_range (f.tilt_abs x y) false x y

lemma wNeg_bound (H : Edges V) : Bounded H f.wNeg (weight R) := by
  intro x y he v w
  unfold wNeg
  split
  · exact ⟨le_rfl,f.scale.weight_pos.le⟩
  · exact f.wH_bound H x y he v w

lemma wH_symm (H : Edges V) : SymmetricOn H f.wH := by
  intro x y _ v w
  by_cases hv : w = v
  · subst w
    simp only [wH,coeff,mate,↓reduceIte,gain,mul_comm (side (f.p y) _)]
  · simp [wH,coeff,mate,hv,Ne.symm hv]

lemma wF_symm (H : Edges V) : SymmetricOn H f.wF := by
  intro x y _ v w
  by_cases hv : w = !v
  · subst w
    simp only [wF,coeff,mate,Bool.false_eq_true,↓reduceIte,Bool.not_not,gain]
    rw [f.tilt_neg y x,num_neg,mul_comm (side (f.p y) _)]
  · have hh : v ≠ !w := by intro he; simp [he] at hv
    simp [wF,coeff,mate,hv,hh]

lemma wNeg_symm (H : Edges V) : SymmetricOn H f.wNeg := by
  intro x y he v w
  by_cases hv : w = v
  · subst w
    rw [wNeg,wNeg,f.wH_symm H x y he v v]
  · simp [wNeg,wH,coeff,mate,hv,Ne.symm hv]

lemma wH_first (x y : V) (v : Bool) :
    first (plain f.p) y (f.wH x y v) = num (strength R) v / side (f.p x) v :=
  f.coeff_first _ _ _ _ _

lemma wF_first (x y : V) (v : Bool) :
    first (plain f.p) y (f.wF x y v) = num (f.tilt x y) v / side (f.p x) v :=
  f.coeff_first _ _ _ _ _

lemma wH_second (x y : V) :
    second (plain f.p) x y (f.wH x y) = 1 := f.coeff_second _ _ _ _

lemma wF_second (x y : V) :
    second (plain f.p) x y (f.wF x y) = 1 := f.coeff_second _ _ _ _

lemma wNeg_second (x y : V) :
    second (plain f.p) x y (f.wNeg x y) = Scale.unit R/2 := by
  have hh : f.wNeg x y false = f.wH x y false := by funext w; rfl
  have ht : first (plain f.p) y (f.wNeg x y true) = 0 := by simp [first,wNeg]
  rw [second,Fintype.sum_bool,hh,ht,f.wH_first,mul_zero,zero_add,plain,
    mul_div_cancel₀ _ (f.side_pos x false).ne']
  simp [num,sign,strength]

end Zero.Frame

end

end SpectralFactors
