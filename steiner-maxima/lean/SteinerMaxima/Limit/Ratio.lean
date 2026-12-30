module

public import SteinerMaxima.Limit.Sample

@[expose] public section

/-! Limits of the two falling factorial ratios. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Pinned Rank Decay Filter Topology

namespace Limit

variable {n : ℕ}
variable {d : ℕ} {α K : ℝ}

lemma missing : Tendsto (fun p : Sample d α K => (p.H.card:ℝ)/(p.size:ℝ))
    (far d α K) (𝓝 0) := by
  refine squeeze_zero (fun p => by positivity) (fun p => ?_) (vanish 8)
  exact div_le_div_of_nonneg_right (by exact_mod_cast p.data.cut) (by positivity)

lemma kept : Tendsto (fun p : Sample d α K => ((p.size-p.H.card:ℕ):ℝ)/(p.size:ℝ))
    (far d α K) (𝓝 1) := by
  have he (p : Sample d α K) :
      ((p.size-p.H.card:ℕ):ℝ)/(p.size:ℝ) = 1 - (p.H.card:ℝ)/(p.size:ℝ) := by
    rw [Nat.cast_sub (card_finset_fin_le _),sub_div,div_self p.data.posn.ne']
  simp_rw [he]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
    (missing (d:=d) (α:=α) (K:=K))

lemma proportion : Tendsto (fun p : Sample d α K => (p.k:ℝ)/(p.size:ℝ))
    (far d α K) (𝓝 ((d:ℝ)⁻¹)) := by
  have he (p : Sample d α K) :
      (p.k:ℝ)/(p.size:ℝ) = (d:ℝ)⁻¹ * (((p.size-p.H.card:ℕ):ℝ)/(p.size:ℝ)) := by
    have hg : d * p.k = p.size-p.H.card := by have := p.data.cover; omega
    have hp : (0:ℝ)<d := by exact_mod_cast (show 0<d by have := p.data.lo; omega)
    rw [← hg,Nat.cast_mul]
    field_simp
  simp_rw [he]
  simpa only [mul_one] using (kept (d:=d) (α:=α) (K:=K)).const_mul ((d:ℝ)⁻¹)

theorem shifted {m : Sample d α K → ℕ} {a : ℝ} (i : ℕ)
    (ha : Tendsto (fun p => (m p:ℝ)/(p.size:ℝ)) (far d α K) (𝓝 a)) :
    Tendsto (fun p => ((m p-i:ℕ):ℝ)/(p.size:ℝ)) (far d α K) (𝓝 a) := by
  have h := ha.sub (vanish (i:ℝ))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h ha (fun p => ?_) (fun p => ?_)
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hi : i ≤ m p
    · exact (Nat.cast_sub hi).symm.le
    · exact (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hi)).trans (by positivity)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (m p) i) (by positivity)

theorem falling {m : Sample d α K → ℕ} {a : ℝ}
    (ha : Tendsto (fun p => (m p:ℝ)/(p.size:ℝ)) (far d α K) (𝓝 a)) (j : ℕ) :
    Tendsto (fun p => ((m p).descFactorial j:ℝ)/(p.size:ℝ)^j) (far d α K) (𝓝 (a^j)) := by
  induction j with
  | zero => simp [tendsto_const_nhds]
  | succ j ih =>
    simp_rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ' _ j,← div_mul_div_comm]
    exact (shifted j ha).mul ih

end Limit

end

end SteinerMaxima
