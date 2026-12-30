module

public import SteinerMaxima.Limit.Ratio

@[expose] public section

/-! The finite family of degree tests tends uniformly to the constant test. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

def pick (p : Sample d α K) := Spectrum.test p.size (p.size-p.H.card) ⌊α*p.size⌋₊

lemma ratio (j : ℕ) :
    Tendsto (fun p : Sample d α K => (p.k.descFactorial j:ℂ)/(p.size:ℂ)^j) (far d α K)
      (𝓝 (((d:ℝ)⁻¹^j:ℝ):ℂ)) := by
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast,Complex.ofReal_pow]
    using (Complex.continuous_ofReal.tendsto _).comp
      (falling (d:=d) (α:=α) (K:=K) (m:=Sample.k) proportion j)

lemma factor (i : ℕ) :
    Tendsto (fun p : Sample d α K => Read.factor p.size (p.size-p.H.card) i)
      (far d α K) (𝓝 1) := by
  have he := falling (d:=d) (α:=α) (K:=K) (m:=fun p => p.size-p.H.card) kept i
  rw [one_pow] at he
  have hf := (Complex.continuous_ofReal.tendsto _).comp (he.inv₀ one_ne_zero)
  simpa only [Function.comp_def,inv_div,inv_one,Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_pow,Read.factor] using hf

lemma point (ha : 0 < α) (i : ℕ) :
    Tendsto (fun p : Sample d α K => pick p i) (far d α K) (𝓝 1) := by
  refine (factor i).congr' ?_
  have hi : Tendsto (fun p : Sample d α K => ⌊α*p.size⌋₊) (far d α K) atTop :=
    tendsto_nat_floor_atTop.comp (real_sizes.const_mul_atTop ha)
  filter_upwards [hi.eventually (eventually_ge_atTop i)] with p hp
  exact (if_pos hp).symm

lemma test (ha : 0 < α) (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in far d α K, ∀ i, i ≤ 4*j → ‖(pick p - 1) i‖ ≤ δ := by
  refine (eventually_all_finite (Set.finite_Iic (4*j))).mpr ?_
  intro i _
  filter_upwards [(Metric.tendsto_nhds.mp (point ha i)) δ hd] with p hp
  rw [dist_eq_norm] at hp
  exact hp.le

end Limit

end

end SteinerMaxima
