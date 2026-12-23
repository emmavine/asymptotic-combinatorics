module

public import Audit.Statement
public import GrayCodes.Root

@[expose] public section

/-!
# The statements of `Audit/Statement.lean` are theorems

The proof counts cycles written as lists of vertices (`Splicing.hamCycleSet`). We show that they give the same edge sets as
`Walk.IsHamiltonianCycle` of Mathlib, so that the two numbers `H n` are equal.
-/

namespace Statement

open SimpleGraph CycleLists Splicing

/-- The edges of a walk are the edges of its list of vertices. -/
lemma pE_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : pE p.support = p.edges := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.support_cons, Walk.edges_cons, ← ih]
    conv_lhs => rw [← q.cons_tail_support]
    conv_rhs => rw [← q.cons_tail_support]
    rw [pE_cons_cons]

/-- Cycles as lists and Hamiltonian cycles as closed walks give the same edge sets. -/
theorem hamCycleEdgeSets_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    hamCycleEdgeSets G = hamCycleSet G := by
  ext E
  constructor
  · rintro ⟨a, p, hp, rfl⟩
    have hlen : 3 ≤ p.length := hp.isCycle.three_le_length
    have hsl : p.support.length = p.length + 1 := p.length_support
    have hne : p.support ≠ [] := p.support_ne_nil
    have hsplit : p.support.dropLast ++ [a] = p.support := by
      conv_rhs => rw [← List.dropLast_append_getLast hne]
      rw [p.getLast_support]
    have htake : p.support.dropLast.take 1 = [a] := by
      have h1 : p.support.dropLast.take 1 = p.support.take 1 := by
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [h1]
      conv_lhs => rw [← p.cons_tail_support]
      rfl
    have hperm : p.support.dropLast.Perm p.support.tail := by
      have h1 : (p.support.dropLast ++ [a]).Perm (a :: p.support.tail) := by
        rw [hsplit, p.cons_tail_support]
      exact List.Perm.cons_inv ((List.perm_append_singleton a _).symm.trans h1)
    refine ⟨p.support.dropLast, ⟨hperm.nodup_iff.2 hp.isCycle.support_nodup, fun w => ?_, ?_, ?_⟩, ?_⟩
    · refine iff_of_true (hperm.mem_iff.2 ?_) trivial
      have h := hp.mem_support w
      rw [← p.cons_tail_support, List.mem_cons] at h
      rcases h with rfl | h
      · exact Walk.end_mem_tail_support hp.isCycle.not_nil
      · exact h
    · rw [htake, hsplit]
      exact p.isChain_adj_support
    · rw [List.length_dropLast]; omega
    · rw [cE, htake, hsplit, pE_support]
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨a, r, rfl⟩ : ∃ a r, l = a :: r := by
      cases l with
      | nil => exact absurd hl.len (by simp)
      | cons a r => exact ⟨a, r, rfl⟩
    have hch : (a :: (r ++ [a])).IsChain G.Adj := by simpa using hl.chain
    have hne : a :: (r ++ [a]) ≠ [] := List.cons_ne_nil _ _
    let p : G.Walk a a := (Walk.ofSupport _ hne hch).copy rfl (by simp)
    have hsupp : p.support = a :: (r ++ [a]) :=
      (Walk.support_copy _ _ _).trans (Walk.support_ofSupport hne hch)
    have htail : p.support.tail.Nodup := by
      rw [hsupp, List.tail_cons]
      exact (List.perm_append_singleton a r).nodup_iff.2 hl.nodup
    have hlen : 3 ≤ p.length := by
      have h1 := p.length_support
      rw [hsupp] at h1
      have h2 := hl.len
      simp only [List.length_cons, List.length_append, List.length_nil] at h1 h2
      omega
    have hcyc : p.IsCycle := by
      refine Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, hlen⟩
      rw [Walk.isPath_def, Walk.support_tail_of_not_nil p (by rw [← Walk.length_eq_zero_iff]; omega)]
      exact htail
    refine ⟨a, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.2 ⟨hcyc, fun w => ?_⟩, ?_⟩
    · have h := (hl.mem w).2 trivial
      rw [hsupp]
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
    · rw [← pE_support, hsupp, cE]
      simp

theorem cube_eq_Q (n : ℕ) : cube n = GrayCodes.Q n := rfl

/-- The number of the statement is the number used in the proof. -/
theorem H_eq (n : ℕ) : H n = GrayCodes.H n := by
  unfold H GrayCodes.H
  rw [hamCycleEdgeSets_eq, cube_eq_Q]

theorem mainTheorem : MainTheorem := by
  unfold MainTheorem
  simp only [H_eq]
  exact GrayCodes.main_unconditional

theorem rootEstimate : RootEstimate := by
  unfold RootEstimate
  simp only [H_eq]
  exact GrayCodes.root_additive

theorem rootLimit : RootLimit := by
  unfold RootLimit
  simp only [H_eq]
  exact GrayCodes.gray_constant

end Statement
