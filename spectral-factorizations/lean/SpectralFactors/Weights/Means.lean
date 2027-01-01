module

public import SpectralFactors.Weights.Kernels

@[expose] public section

/-! Averages of the kernels over stars and individual edges. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}

def valH (b : V → Bool) := value f.wH b
def valF (b : V → Bool) := value f.wF b
def valNeg (b : V → Bool) := value f.wNeg b

lemma valH_link (he : link x y ∈ f.H) (b : V → Bool) :
    f.valH b (link x y) = f.wH x y (b x) (b y) :=
  (f.wH_symm f.H).link_value f.simpleH he b

lemma valF_link (he : link x y ∈ f.F) (b : V → Bool) :
    f.valF b (link x y) = f.wF x y (b x) (b y) :=
  (f.wF_symm f.F).link_value f.simpleF he b

lemma valNeg_link (he : link x y ∈ f.H) (b : V → Bool) :
    f.valNeg b (link x y) = f.wNeg x y (b x) (b y) :=
  (f.wNeg_symm f.H).link_value f.simpleH he b

lemma idealH (he : e ∈ f.H) : ideal (plain f.p) f.wH e = 1 :=
  ideal_eq f.simpleH (fun x y _ => f.wH_second x y) he

lemma idealF (he : e ∈ f.F) : ideal (plain f.p) f.wF e = 1 :=
  ideal_eq f.simpleF (fun x y _ => f.wF_second x y) he

lemma idealNeg (he : e ∈ f.H) : ideal (plain f.p) f.wNeg e = Scale.unit R/2 :=
  ideal_eq f.simpleH (fun x y _ => f.wNeg_second x y) he

lemma cross_mean (hh : Simple H) (x : V) (v : Bool) :
    (∑ y ∈ nbr H x, first (plain f.p) y (f.wH x y v)) =
      (deg H x:ℝ)*(num (strength R) v / side (f.p x) v) := by
  simp only [f.wH_first,sum_const,nsmul_eq_mul,card_nbr hh]

lemma inner_mean (x : V) (v : Bool) :
    (∑ y ∈ nbr f.F x, first (plain f.p) y (f.wF x y v)) =
      ((deg f.F x:ℝ) + sign v*f.torque x) / (2*side (f.p x) v) := by
  simp only [f.wF_first,num,← sum_div,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,card_nbr f.simpleF,mul_one,div_div,torque]

end Zero.Frame

end

end SpectralFactors
