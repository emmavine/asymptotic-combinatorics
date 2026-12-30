module

public import SteinerMaxima.Limit.Reading

@[expose] public section

/-! Products with bounded but possibly oscillating phases. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

def axial (p : Sample d α K) (j : ℕ) := ((1-p.τ:ℝ):ℂ)^j

def coeff (p : Sample d α K) (j : ℕ) := (p.k.descFactorial j:ℂ)/(p.size:ℂ)^j

def limitCoeff (d j : ℕ) : ℂ := (((d:ℝ)⁻¹^j:ℝ):ℂ)

def signal (d j : ℕ) := basic d j * limitCoeff d j

def gap (p : Sample d α K) (j : ℕ) :=
  Spectrum.term p.u p.t p.τ p.H p.k ⌊α*p.size⌋₊ j - signal d j * scale p.u p.τ p.H p.k

lemma ax (p : Sample d α K) (j : ℕ) : ‖axial p j‖ ≤ 1 :=
  Decay.unit p.data.pos p.data.height j

lemma small (j : ℕ) :
    Tendsto (fun p : Sample d α K => axial p j) (far d α K) (𝓝 1) := by
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub (defect (d:=d) (α:=α) (K:=K))
  simpa only [axial,Function.comp_def,sub_zero,Complex.ofReal_one,one_pow] using
    ((Complex.continuous_ofReal.tendsto _).comp he).pow j

lemma near (j : ℕ) :
    Tendsto (fun p : Sample d α K => coeff p j - limitCoeff d j * axial p j)
      (far d α K) (𝓝 0) := by
  simpa only [coeff,limitCoeff,mul_one,sub_self] using
    (ratio (d:=d) (α:=α) (K:=K) j).sub ((small j).const_mul (limitCoeff d j))

lemma stable {f g : Sample d α K → ℂ} {M : ℝ} (hf : Tendsto f (far d α K) (𝓝 0))
    (hg : ∀ p, ‖g p‖ ≤ M) :
    Tendsto (fun p => f p * g p) (far d α K) (𝓝 0) :=
  hf.zero_mul_isBoundedUnder_le ⟨M, eventually_map.mpr (Eventually.of_forall hg)⟩

lemma product (ha : 0 < α) (hK : 0 ≤ K) (j : ℕ) :
    Tendsto (fun p : Sample d α K => gap p j) (far d α K) (𝓝 0) := by
  have hx := stable (reading (d:=d) ha hK j) (g:=fun p => coeff p j)
    (fun p => normalized p.data.posn p.data.le j)
  have hy := stable (near (d:=d) (α:=α) (K:=K) j) (g:=fun p => free p.u p.H)
    sample_small
  have hz := hx.add (hy.mul_const (basic d j))
  rw [zero_mul,add_zero] at hz
  refine (stable hz (g:=fun p => axial p (p.k-j)) (fun p => ax p _)).congr' ?_
  filter_upwards [slots.eventually (eventually_ge_atTop j)] with p hp
  have he : axial p j * axial p (p.k-j) = axial p p.k := by
    rw [axial,axial,axial,← pow_add,Nat.add_sub_of_le hp]
  change _ = coeff p j * axial p (p.k-j) * observed p j -
    basic d j * limitCoeff d j * (axial p p.k * free p.u p.H)
  rw [← he]
  ring

end Limit

end

end SteinerMaxima
