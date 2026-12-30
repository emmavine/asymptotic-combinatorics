module

public import PositivePermanents.Cyclic.Total

@[expose] public section

/-! Balanced fibers and the obstruction to every full diagonal. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Extrema Applications

namespace Cyclic

variable {d n m q : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G]

def edges (a : Labels d n G) : Finset (Cell d n) := univ.filter fun x => defect a x = 0

theorem edge_model (a : Labels d n G) (m : ℕ) :
    edgeWeights (edges a) m = model a m := by
  ext x
  simp [edgeWeights,edges,model]

theorem obstructed {a : Labels d n G} (h : balance a ≠ 0) : perfectCount (edges a) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro S hs
  obtain ⟨hS,he⟩ := mem_filter.mp hs
  apply h
  rw [← sum_defects a hS]
  exact sum_eq_zero fun x hx => (mem_filter.mp (he hx)).2

theorem example_at (hd : Odd d) (hq : 0 < q) (he : Even q) (hm : Odd m) (hn : n = q*m) :
    ∃ E : Finset (Cell d n), Codegree E m ∧ perfectCount E = 0 ∧
      Polystochastic (edgeWeights E m) ∧ second (edgeWeights E m) = q ∧
        permanent (edgeWeights E m) n = 0 := by
  have hm' := hm.pos
  have hn' : 0 < n := by rw [hn]; exact Nat.mul_pos hq hm'
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a,ha⟩ := labels d hn
  have hb : balance a ≠ 0 := by
    rw [balance_of_regular ha,odd_smul hm,odd_smul hd]
    exact nonzero he
  have hz := obstructed hb
  have hw : Polystochastic (edgeWeights (edges a) m) := by
    rw [edge_model]
    exact model_valid ha hm'
  refine ⟨edges a,(lines hm').mp hw,hz,hw,?_,?_⟩
  · rw [edge_model,second,model_density hd.pos hn' ha hm']
    have h : (n:ℝ) = q*m := by exact_mod_cast hn
    rw [h]
    field_simp
  · rw [edge_permanent,hz,Nat.cast_zero,zero_mul]

end Cyclic

end

end PositivePermanents
