module

public import PermutationDecompositions.Local.Fibre

@[expose] public section

/-! A low-degree vertex in every induced subgraph. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Local

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {H K : ℝ}

theorem light (hH : 0 ≤ H) (ht : M.Thin H) (U : Finset V) (hu : U.Nonempty) :
    ∃ x ∈ U, ((inside G x U).card : ℝ) ≤ H * Real.log (U.card : ℝ) / Real.log 2 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    by_cases h : 1 < U.card
    · obtain ⟨i,hi,hh⟩ := ht (varies M U) (varies_nonempty M h)
      obtain ⟨W,hw,hw',hs,hf⟩ := split_fibre M hi
      have hw0 := card_pos.mpr hw'
      have hwu : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr
        ⟨hw,fun e => by rw [e] at hs; omega⟩
      obtain ⟨x,hx,hb⟩ := ih W hwu hw'
      have hxu := hw hx
      refine ⟨x,hxu,?_⟩
      have hw0' : 0 < (W.card : ℝ) := by exact_mod_cast hw0
      have hs' : 2 * (W.card : ℝ) ≤ U.card := by exact_mod_cast hs
      have hl := Real.log_le_log (by positivity) hs'
      rw [Real.log_mul (by norm_num) hw0'.ne'] at hl
      have hc := (Nat.cast_le (α := ℝ)).mpr (compare M x hxu i (hf x hx))
      rw [Nat.cast_add] at hc
      refine hc.trans ((add_le_add hb hh).trans ?_)
      rw [div_add' _ _ _ h2.ne', div_le_div_iff_of_pos_right h2]
      nlinarith [mul_le_mul_of_nonneg_left hl hH]
    obtain ⟨x,hx⟩ := hu
    have hc : U.card = 1 := Nat.le_antisymm (le_of_not_gt h) (card_pos.mpr ⟨x,hx⟩)
    have he : inside G x U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact (mem_filter.mp hy).2.ne (card_le_one_iff.mp hc.le hx (mem_filter.mp hy).1)
    exact ⟨x,hx,by simp [hc,he]⟩

end Local

end

end PermutationDecompositions
