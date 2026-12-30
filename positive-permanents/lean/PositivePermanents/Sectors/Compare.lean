module

public import PositivePermanents.Sectors.Statement
public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Unit scale approximation on a bounded set of directions. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Envelope

namespace Sectors

variable {d n Q : ℕ} {w : Weights d n} {A : Finset (Point d n)} {F C t δ : ℝ}
  {z : Point d n → ℂ}

theorem Expansion.compare (h : Expansion w A z F C δ) (hd : 0 < d) (hn : 0 < n)
    (hw : Polystochastic w) (hc : 0 ≤ C) (ht : 0 < t) (hδ : 0 < δ)
    (hq : (keep w A (n*t)).card ≤ Q) :
    ‖(normalized w n:ℂ) - (multiplier w:ℂ) * ∑ u ∈ keep w A (n*t), weight w u‖ ≤
      (2*C*((2/t)^2+1)+C)/n + Q*δ := by
  let S := keep w A (n*t)
  have he : (1 : Point d n) ∈ S := by
    refine mem_filter.mpr ⟨h.family.center,?_⟩
    have hu : eval w 1 = 1 := by simp [eval,← Complex.ofReal_sum,hw.total hd hn]
    rw [level,hu,norm_one,sub_self,mul_zero]
    positivity
  have hx : S ⊆ A := filter_subset _ _
  have hh : ‖∑ u ∈ A \ S, z u‖ ≤ 2*n*(C*rate n t) := by
    refine h.outside hc _ sdiff_subset (fun hl => (mem_sdiff.mp hl).2 he) ?_
    intro u hu
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    exact le_of_not_gt fun h' => hb (mem_filter.mpr ⟨ha,
      mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg _)⟩)
  have hl := error_sum S z (fun u => (multiplier w:ℂ)*weight w u)
    (fun u hu => h.local_bound _ (hx hu))
  rw [← mul_sum] at hl
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ S, z u) _).trans (add_le_add ?_
    (hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hδ.le)))
  rw [sum_sdiff_eq_sub hx] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ u ∈ A, z u) _).trans
    ((add_le_add h.total hh).trans ?_)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (fixed_loss ht hn) hc) (by positivity)) _).trans_eq ?_
  field_simp
  ring

theorem accurate (hd : 0 < d) (h : Uniform d) : Accurate d := by
  obtain ⟨F,C,hF,hC,h⟩ := h
  have hc : 0 ≤ C := by linarith
  refine ⟨F,hF,?_⟩
  intro t ht Q ε he
  let δ := ε/(2*(Q+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN,h⟩ := h δ hδ
  obtain ⟨L,hL⟩ := exists_nat_gt ((2*C*((2/t)^2+1)+C)/(ε/2))
  refine ⟨N+L,by omega,?_⟩
  intro n hn w hw
  obtain ⟨A,z,ha⟩ := h n (by omega) w hw
  have hn' : 0 < n := by omega
  have hh : (2*C*((2/t)^2+1)+C)/(n:ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm (ε/2)]
    exact (div_le_iff₀ (by positivity)).mp
      (hL.le.trans (Nat.cast_le.mpr (by omega)))
  have hb : (Q:ℝ)*δ ≤ ε/2 := by
    unfold δ
    field_simp
    linarith
  refine ⟨A,ha.family,fun hq => (ha.compare hd hn' hw hc ht hδ hq).trans ?_⟩
  linarith

end Sectors

end

end PositivePermanents
