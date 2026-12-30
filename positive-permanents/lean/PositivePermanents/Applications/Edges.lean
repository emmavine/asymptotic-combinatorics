module

public import PositivePermanents.Applications.Parity

@[expose] public section

/-! Converting regular hypergraphs into arrays and back. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

namespace Applications

variable {d n t r : ℕ} {w : Weights d n} {E : Finset (Cell d n)} {C α γ : ℝ}

def edgeWeights (E : Finset (Cell d n)) (r : ℕ) : Weights d n :=
  fun x => if x ∈ E then 1/(r:ℝ) else 0

theorem lines (hr : 0 < r) : Polystochastic (edgeWeights E r) ↔ Codegree E r := by
  have he (i : Fin d) (x : Cell d n) :
      ∑ a, edgeWeights E r (Function.update x i a) = 1 ↔
      (univ.filter fun t => Function.update x i t ∈ E).card = r := by
    simp only [edgeWeights,← sum_filter,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
      div_eq_iff (by positivity : (r:ℝ) ≠ 0),one_mul,Nat.cast_inj]
  exact ⟨fun h i x => (he i x).mp (h.line i x),fun h =>
    ⟨fun x => by unfold edgeWeights; split <;> positivity,fun i x => (he i x).mpr (h i x)⟩⟩

theorem edge_permanent (E : Finset (Cell d n)) (r : ℕ) :
    permanent (edgeWeights E r) n = (perfectCount E:ℝ) * (1/(r:ℝ))^n := by
  unfold permanent perfectCount
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun S hS => ?_
  split
  · rename_i h
    have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    exact (prod_congr rfl (fun x hx => if_pos (h hx))).trans (by rw [prod_const,hc])
  · rename_i h
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp h
    exact prod_eq_zero hx (if_neg hx')

theorem edge_count (hd : 0 < d) (hn : 0 < n) (hr : 0 < r) (E : Finset (Cell d n)) :
    normalized (edgeWeights E r) n *
      ((n.factorial:ℝ)^(d-1) * ((r:ℝ)/n)^n) = (perfectCount E:ℝ) := by
  rw [normalized,edge_permanent,Nat.descFactorial_self,
    show (n.factorial:ℝ)^d = (n.factorial:ℝ)^(d-1)*n.factorial by
      rw [← pow_succ,Nat.sub_add_cancel hd]]
  have := Nat.factorial_pos n
  rw [div_pow,div_pow,one_pow]
  field_simp

theorem dense_light (hd : 0 < d) (hn : 0 < n) (hg : 0 < γ) (hr : γ*n ≤ r)
    (hw : Polystochastic (edgeWeights E r)) :
    lightMass (edgeWeights E r) (1/γ) = 1 := by
  have hp : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have he (x : Cell d n) : n*edgeWeights E r x ≤ 1/γ := by
    unfold edgeWeights
    split
    · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hp hg,one_mul,mul_comm]
      exact hr
    · rw [mul_zero]
      positivity
  rw [lightMass,filter_true_of_mem (fun x _ => he x),hw.total hd hn]

end Applications

end

end PositivePermanents
