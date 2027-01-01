module

public import SpectralFactors.Drift.Formula

@[expose] public section

/-! A deterministic sufficiency condition for all weighted degrees in a row. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}

def loadF (b : V → Bool) (x : V) := ∑ e ∈ starAt f.F x, f.valF b e
def loadH (H : Edges V) (b : V → Bool) (x : V) := ∑ e ∈ starAt H x, f.valH b e

/-- Row-wise weighted degree before assigning a single label to each edge. -/
def load (b : V → Bool) (x : V) :=
  f.loadF b x + f.loadH f.D b x + f.z*f.loadH f.J b x

def Accurate (b : V → Bool) :=
  ∀ x, |f.load b x - (1-f.c)*d| ≤ tiny R 100*d

def TestF (b : V → Bool) :=
  ∀ x, |f.loadF b x - f.meanF x (b x)| ≤ precision R*d

def TestH (H : Edges V) (b : V → Bool) :=
  ∀ x, |f.loadH H b x - f.meanH H x (b x)| ≤ precision R*d

lemma deviation (hf : f.TestF b) (hd : f.TestH f.D b) (hj : f.TestH f.J b) (x : V) :
    |f.load b x - f.combined x (b x)| ≤ 3*precision R*d := by
  have hh : |f.z*(f.loadH f.J b x - f.meanH f.J x (b x))| ≤ precision R*d := by
    rw [abs_mul,abs_of_nonneg f.z_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) f.z_one).trans (hj x)
  obtain ⟨hl,hu⟩ := abs_le.mp (hf x)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hd x)
  obtain ⟨he,hg⟩ := abs_le.mp hh
  rw [load,combined,abs_le]
  constructor <;> linarith only [hl,hu,hl',hu',he,hg]

lemma spare (z : Large R d) : 3*precision R + 8*tiny R 101 ≤ tiny R 100 := by
  have h₁ : 6*precision R ≤ tiny R 100 := z.absorb (by norm_num) (by decide)
  have h₂ : 16*tiny R 101 ≤ tiny R 100 := z.absorb (by norm_num) (by decide)
  linarith

lemma accurate (hf : f.TestF b) (hd : f.TestH f.D b) (hj : f.TestH f.J b) :
    f.Accurate b := by
  intro x
  apply (merge (f.deviation hf hd hj x) (f.combined_bound x (b x))).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (spare f.scale) f.scale.dpos.le

end Zero.Frame

end

end SpectralFactors
