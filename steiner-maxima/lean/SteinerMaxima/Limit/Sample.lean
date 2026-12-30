module

public import SteinerMaxima.Decay.Sum
public import SteinerMaxima.Rank.Vanish
public import SteinerMaxima.Series.Sum

@[expose] public section

/-! Uniformity as a limit over the size of all admissible data. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

structure Sample (d : ℕ) (α K : ℝ) where
  size : ℕ
  k : ℕ
  H : Site size
  u : Phase size
  t : Table size
  τ : ℝ
  data : Decay.Range size d k H.card α τ
  close : (size:ℝ)*τ ≤ K
  profile : Profile u t τ (d.choose 2) (Series.bonus d)

abbrev far (d : ℕ) (α K : ℝ) : Filter (Sample d α K) := comap Sample.size atTop

lemma sizes : Tendsto Sample.size (far d α K) atTop := tendsto_comap

lemma real_sizes : Tendsto (fun p : Sample d α K => (p.size:ℝ)) (far d α K) atTop :=
  tendsto_natCast_atTop_atTop.comp sizes

lemma vanish (b : ℝ) : Tendsto (fun p : Sample d α K => b/(p.size:ℝ)) (far d α K) (𝓝 0) :=
  tendsto_const_nhds.div_atTop real_sizes

lemma defect : Tendsto Sample.τ (far d α K) (𝓝 0) := by
  refine squeeze_zero (fun p => p.data.pos) (fun p => ?_) (vanish K)
  rw [le_div_iff₀ p.data.posn,mul_comm]
  exact p.close

lemma slots : Tendsto Sample.k (far d α K) atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [sizes.eventually (eventually_ge_atTop (4*j+8))] with p hp
  have := p.data.cover
  have := p.data.cut
  have := Nat.mul_le_mul_right p.k p.data.hi
  omega

lemma budget {T : ℝ} (ht : 0 ≤ T) :
    ∀ᶠ p in far d α K, Budget p.size T := by
  filter_upwards [real_sizes.eventually (eventually_ge_atTop (10^245 * T))] with p hp
  exact ⟨p.data.large,ht,hp⟩

lemma sample_small (p : Sample d α K) :
    ‖free p.u p.H‖ ≤ 2^8 :=
  (norm_free_two p.profile.control.unit p.H).trans
    (pow_le_pow_right₀ (by norm_num) p.data.cut)

lemma sample_scale (p : Sample d α K) : ‖scale p.u p.τ p.H p.k‖ ≤ 2^8 :=
  (p.data.scale_bound p.profile.toRegular).trans
    (mul_le_of_le_one_right (by positivity) p.data.damp)

lemma sample_term (p : Sample d α K) (j : ℕ) :
    ‖Spectrum.term p.u p.t p.τ p.H p.k ⌊α*p.size⌋₊ j‖ ≤ big*(1/2)^j :=
  (p.data.bound p.profile.toRegular j).trans
    (mul_le_of_le_one_right (mul_nonneg big_pos.le (by positivity)) p.data.damp)

end Limit

end

end SteinerMaxima
