module

public import NearTransversals.SingleAxes

@[expose] public section

/-! Uniform and exponentially small bounds for the residual test in one block. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {n : ℕ} {u : Point n} {z : Plane n} {A : Finset (Point n)} {w : Array3 n}
    {p : Parameters}

theorem residual_cost (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (n+1:ℝ)*b + (2*n+1)*((n+1:ℝ)*b) ≤ capCost n * b := by
  rw [← mul_assoc,← add_mul,capCost]
  apply mul_le_mul_of_nonneg_right _ hb
  ring_nf
  linarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]

theorem Axes.global (h : Axes w p A) (hz : energy z = 1) : ‖rest p.α A z‖ ≤ capCost n := by
  rw [h.rest_eq]
  have hb : ∀ v ∈ allAxes A, ‖projected p.α v z‖ ≤ (n+1:ℝ) := fun v hv =>
    low_bound ((h.unit hv).orth _ 0) ((h.unit hv).split (unit_repeat hz) 0) _
  have hs := (norm_sum_le _ _).trans (sum_le_sum hb)
  rw [sum_const,nsmul_eq_mul] at hs
  have hc : ((allAxes A).card:ℝ) ≤ 2*n+1 := by exact_mod_cast h.size
  have he := hs.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hu := residual_cost n zero_le_one
  simp only [mul_one] at hu
  exact (norm_sub_le _ _).trans ((add_le_add
    ((blockTest_unit hz).trans (by simp : (1:ℝ) ≤ n+1)) he).trans hu)

theorem Axes.near (h : Axes w p A) (hz : energy z = 1) (hu : u ∈ allAxes A)
    (hf : 1-‖overlap u (repeatPoint z) 0‖^2 ≤ 256*p.ε) :
    ‖rest p.α A z‖ ≤ capCost n * exp (-(p.α*n/2)) := by
  have ha := h.unit hu
  have ht := unit_repeat hz
  let B := (n+1:ℝ) * exp (-(p.α*n/2))
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : ‖blockTest z - projected p.α u z‖ ≤ B := by
    have hh := high_small (ha.orth _ 0) (ha.split ht 0)
      (α := p.α) (by rw [ha.perp_mass ht]; linarith [p.epsilon_small,p.alpha_pos])
    rw [perp_add] at hh
    exact hh
  have hv (v : Point n) (hh : v ∈ (allAxes A).erase u) : ‖projected p.α v z‖ ≤ B := by
    obtain ⟨hne,hv⟩ := mem_erase.mp hh
    have hu' := h.unit hv
    refine low_small (hu'.orth _ 0) (hu'.split ht 0) p.alpha_pos.le p.alpha_small ?_
    rw [hu'.parallel_mass]
    refine (other_axis ha hu' ht 0).trans ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h.separated hu hv hne 0) 2
    have hs : p.ε^2 ≤ p.ε := by
      nlinarith [mul_le_mul_of_nonneg_right (p.tiny.trans (by norm_num : (1:ℝ)/10000 ≤ 1))
        p.epsilon_pos.le]
    linarith [p.epsilon_small,p.alpha_pos]
  have hs := (norm_sum_le _ _).trans (sum_le_sum hv)
  rw [sum_const,nsmul_eq_mul] at hs
  have hc : (((allAxes A).erase u).card:ℝ) ≤ 2*n+1 := by
    exact_mod_cast (show ((allAxes A).erase u).card ≤ (allAxes A).card from card_erase_le).trans h.size
  rw [h.rest_eq,← add_sum_erase _ _ hu,← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hb
    (hs.trans (mul_le_mul_of_nonneg_right hc hB))).trans (residual_cost n (exp_pos _).le))

theorem Axes.damping (h : Axes w p A) (ζ : ℂ) (hz : energy z = 1) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b * ‖markedPower w ζ z‖ ≤ 1-p.ε ∧
      ‖rest p.α A z‖ ≤ capCost n * b^(n/3) := by
  by_cases hh : 1-p.ε ≤ ‖markedPower w ζ z‖
  · have hs : 0 ≤ 1-p.ε := by linarith [p.tiny]
    have hl := sub_le_self 1 p.epsilon_pos.le
    obtain ⟨v,hv,ht⟩ := h.large ζ hz hh
    refine ⟨1-p.ε,hs,hl,mul_le_of_le_one_right hs (h.poly.marked_bound h.pos ζ (unit_repeat hz)),
      (h.near hz hv ht).trans (mul_le_mul_of_nonneg_left ?_ (capCost_pos n).le)⟩
    exact (cover_decay p.alpha_pos.le p.alpha_small p.epsilon_small n).trans
      (pow_le_pow_of_le_one hs hl (Nat.div_le_self n 3))
  · exact ⟨1,zero_le_one,le_rfl,by rw [one_mul]; exact le_of_not_ge hh,
      by rw [one_pow,mul_one]; exact h.global hz⟩

end

end NearTransversals.OneBlock
