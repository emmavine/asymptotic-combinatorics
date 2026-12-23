module

public import Mathlib

@[expose] public section

/-!
# A class of path covers determines the permutation

A permutation `π` of the vertices of a simple graph `G` is *allowed* if `G.Adj v (π v)` for every `v`. It is a cover of the
vertices by oriented cycles, digons included. A fixed rule opens it: in each cycle, the arc leaving the smallest vertex of the
cycle is deleted, for a fixed total order on the vertices.

This file proves that two permutations with the same deleted arcs and the same path edges are equal. No hypothesis on the graph
is needed for this.
-/

open Equiv

namespace PermutationInjectivity

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- `π` is allowed for `G`: every arc `v → π v` follows an edge of `G`. -/
def Allowed (G : SimpleGraph V) (π : Perm V) : Prop :=
  ∀ v, G.Adj v (π v)

/-- `v` is the smallest vertex of its cycle under `π`. -/
def IsCycleMin (π : Perm V) (v : V) : Prop :=
  ∀ w, π.SameCycle v w → v ≤ w

/-- The deleted arcs: one per cycle, the one leaving the minimum of the cycle. -/
def deletedArcs (π : Perm V) : Set (V × V) :=
  {a | IsCycleMin π a.1 ∧ a.2 = π a.1}

/-- The path cover, as a set of unoriented edges: the remaining arcs, with their orientation forgotten. -/
def pathEdges (π : Perm V) : Set (Sym2 V) :=
  {e | ∃ v, ¬ IsCycleMin π v ∧ e = s(v, π v)}

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
/-- An allowed permutation has no fixed point, since `G` has no loop. Hence every cycle has at least two vertices, and every path
at least one edge. -/
theorem Allowed.ne_self {G : SimpleGraph V} {π : Perm V} (h : Allowed G π) (v : V) :
    π v ≠ v := by
  intro hv
  have hadj := h v
  rw [hv] at hadj
  exact G.irrefl hadj

/-- **Injectivity inside a class.** Two allowed permutations with the same deleted arcs and the same path edges are equal.

Proof:
* If `m` is the minimum of its cycle under `π`, the arc `(m, π m)` is deleted for `π`, hence also for `π'`; so
  `IsCycleMin π' m` and `π' m = π m`.
* On the cycle of `m`, we proceed by induction along `π m, π² m, …`. The neighbors of `w = π^k m` (`k ≥ 1`) in `pathEdges` are
  at most `π⁻¹ w` (except if `k = 1`, since the arc `(m, π m)` is deleted) and `π w` (except if `w = m`). Knowing the previous
  neighbor, `π w` is the other one. This is where the deleted arc fixes the orientation, also for a digon.
* The same argument applies to `π'` with the same data: `π' w = π w`. -/
theorem eq_of_same_class {π π' : Perm V}
    (hD : deletedArcs π = deletedArcs π') (hP : pathEdges π = pathEdges π') :
    π = π' := by
  classical
  -- (1) On the minima of the cycles, the deleted arc fixes the image.
  have key : ∀ m, IsCycleMin π m → IsCycleMin π' m ∧ π' m = π m := by
    intro m hm
    have h : (m, π m) ∈ deletedArcs π' := hD ▸ (⟨hm, rfl⟩ : (m, π m) ∈ deletedArcs π)
    exact ⟨h.1, h.2.symm⟩
  -- (2) We proceed along the cycle of a minimum.
  have step : ∀ m, IsCycleMin π m → ∀ k : ℕ,
      (π ^ k) m = (π' ^ k) m ∧ (π ^ (k + 1)) m = (π' ^ (k + 1)) m := by
    intro m hm k
    induction k with
    | zero => exact ⟨rfl, by simpa using (key m hm).2.symm⟩
    | succ k ih =>
      obtain ⟨hu, hw⟩ := ih
      refine ⟨hw, ?_⟩
      have hπu : π ((π ^ k) m) = (π ^ (k + 1)) m := by
        rw [pow_succ', Perm.mul_apply]
      have hπ'u : π' ((π ^ k) m) = (π ^ (k + 1)) m := by
        rw [hu, hw, pow_succ', Perm.mul_apply]
      have hmw : π.SameCycle m ((π ^ (k + 1)) m) :=
        ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
      have goal : π ((π ^ (k + 1)) m) = π' ((π ^ (k + 1)) m) := by
        by_cases hwm : IsCycleMin π ((π ^ (k + 1)) m)
        · exact (key _ hwm).2.symm
        · have he : s((π ^ (k + 1)) m, π ((π ^ (k + 1)) m)) ∈ pathEdges π' :=
            hP ▸ (⟨_, hwm, rfl⟩ : s((π ^ (k + 1)) m, π ((π ^ (k + 1)) m)) ∈ pathEdges π)
          obtain ⟨v, hv, he⟩ := he
          rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h2, h1]
          · exfalso
            -- h1 : w = π' v and h2 : π w = v: the cycle of w would be a digon {w, u}.
            have hvu : v = (π ^ k) m := π'.injective (h1.symm.trans hπ'u.symm)
            have hcyc : ∀ i : ℕ, (π ^ i) ((π ^ (k + 1)) m) = (π ^ (k + 1)) m ∨
                (π ^ i) ((π ^ (k + 1)) m) = π ((π ^ (k + 1)) m) := by
              intro i
              induction i with
              | zero => simp
              | succ i ihi =>
                rw [pow_succ', Perm.mul_apply]
                rcases ihi with h | h
                · right; rw [h]
                · left; rw [h, h2, hvu, hπu]
            obtain ⟨i, hi⟩ := hmw.symm.exists_nat_pow_eq
            rcases hcyc i with h | h
            · have hm' : m = (π ^ (k + 1)) m := hi.symm.trans h
              exact hwm (hm' ▸ hm)
            · have hm' : m = v := hi.symm.trans (h.trans h2)
              exact hv (hm' ▸ (key m hm).1)
      rw [pow_succ', pow_succ' π', Perm.mul_apply, Perm.mul_apply, ← hw]
      exact goal
  -- (3) Every vertex lies on the cycle of a minimum.
  ext w
  let S : Finset V := Finset.univ.filter (fun x => π.SameCycle w x)
  have hS : S.Nonempty := ⟨w, by simp [S, Equiv.Perm.SameCycle.refl]⟩
  let m := S.min' hS
  have hmS : π.SameCycle w m := by
    have := S.min'_mem hS
    simpa [S] using this
  have hm : IsCycleMin π m := by
    intro x hx
    exact S.min'_le x (by simpa [S] using hmS.trans hx)
  obtain ⟨k, hk⟩ := hmS.symm.exists_nat_pow_eq
  obtain ⟨h0, h1⟩ := step m hm k
  calc π w = π ((π ^ k) m) := by rw [hk]
    _ = (π ^ (k + 1)) m := by rw [pow_succ', Perm.mul_apply]
    _ = (π' ^ (k + 1)) m := h1
    _ = π' ((π' ^ k) m) := by rw [pow_succ', Perm.mul_apply]
    _ = π' w := by rw [← h0, hk]

/-- Consequence used in the count: for a fixed set `F` of deleted arcs, `π ↦ pathEdges π` is injective on the class of `F`. -/
theorem injOn_class (G : SimpleGraph V) (F : Set (V × V)) :
    Set.InjOn pathEdges {π : Perm V | Allowed G π ∧ deletedArcs π = F} := by
  intro π hπ π' hπ' hP
  exact eq_of_same_class (hπ.2.trans hπ'.2.symm) hP

end PermutationInjectivity
