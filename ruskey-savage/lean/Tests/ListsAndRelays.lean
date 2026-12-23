module

public import RuskeySavage.Tools.RelayFromLists
public import RuskeySavage.Tools.ListsAndGaps
public import Tests.UniformWeight
public import Tests.TwoRegions

@[expose] public section

/-!
# The hypotheses of the lemma on the lists, the Poincaré inequality and the relay lemma are satisfiable

`exists_perfect_inCase` (case (a)) and `inCase_two` (case (b)) give explicit perfect matchings. A perfect
matching is maximal, so `ToolLists`, `ToolPoincare` and `ToolTwoValues` apply to them, and
`exists_relayHyp` gives data for the relay lemma.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

/-- A perfect matching is maximal. -/
lemma Proofs.isMaximal_of_perfect {n : ℕ} {M : Finset (Sym2 (V n))}
    (h : IsPerfectMatchingOf (Q n) M) : IsMaximalMatchingOf (Q n) M := by
  refine ⟨h.1, fun e he hne hM => ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    have h1 := hM.2 u
    rw [deg_insert hne, if_pos (Sym2.mem_mk_left _ _), h.2 u] at h1
    omega

/-- **Check**: maximal matchings of case (a) and of case (b) exist, and for them the hypotheses of
the relay lemma hold with `C = 2`, `l₀ = 4`, `ρ₀ = 2`. -/
theorem Proofs.examples (n : ℕ) (hn : 40 ≤ n) :
    (∃ M : Finset (Sym2 (V n)), IsMaximalMatchingOf (Q n) M ∧ InCase M none ∧ ∀ j,
      ∃ A, Proofs.RelayHyp 2 4 2 M none j (fun p : {v // v ∈ region none j} => p.1)
        (Proofs.freeOn M none j) A) ∧
    ∃ (M : Finset (Sym2 (V n))) (s : Fin n), IsMaximalMatchingOf (Q n) M ∧ InCase M (some s) ∧
      ∀ j, ∃ A, Proofs.RelayHyp 2 4 2 M (some s) j (fun p : {v // v ∈ region (some s) j} => p.1)
        (Proofs.freeOn M (some s) j) A := by
  constructor
  · obtain ⟨M, hM, hc⟩ := exists_perfect_inCase n (by omega)
    exact ⟨M, Proofs.isMaximal_of_perfect hM, hc, fun j => Proofs.exists_relayHyp hn hM.1.2 hc j⟩
  · have hM := twoM_perfect (n := n) (by omega)
    have hc := inCase_two (n := n) (by omega) (by omega)
    exact ⟨_, _, Proofs.isMaximal_of_perfect hM, hc,
      fun j => Proofs.exists_relayHyp hn hM.1.2 hc j⟩

end Combined
