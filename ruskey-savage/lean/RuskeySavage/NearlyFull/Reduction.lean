module

public import RuskeySavage.Cases.ThreeCases
public import RuskeySavage.NearlyFull.Main

@[expose] public section

/-!
# Case (c) and the three cases

`RuskeySavage/Cases/ThreeCases` states the three cases for the threshold `2^{freeExp · n}`, and `fewFree` treats
case (c). This file combines them:

* `caseC_extends`: case (c);
* `asymptoticRS_of_cases`: the asymptotic statement follows from the cases (a) and (b), i.e. from `InCase`;
* `fewFree_mathlib`: case (c) with the vocabulary of Mathlib only, for a matching that need not be maximal.
-/

namespace Combined.FewHoles

open Finset SimpleGraph RuskeySavage Combined.Proofs

variable {n : ℕ}

/-- **Case (c).** -/
theorem caseC_extends : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ M : Finset (Sym2 (V n)), IsMaximalMatchingOf (Q n) M →
    ∀ s, CaseC M s → ExtendsToHC (Q n) M := by
  obtain ⟨n0, h⟩ := fewFree
  exact ⟨n0, fun n hn M hM s hs => h n hn M hM s (hs.trans_le (min_le_left _ _))⟩

/-- **The asymptotic statement from the cases (a) and (b).** Extend the matching to a maximal one and apply
the three cases; case (c) is `caseC_extends`. -/
theorem asymptoticRS_of_cases (h : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ M : Finset (Sym2 (V n)),
    IsMaximalMatchingOf (Q n) M → ∀ o, InCase M o → ExtendsToHC (Q n) M) : AsymptoticRS := by
  obtain ⟨n1, h1⟩ := h
  obtain ⟨n2, h2⟩ := caseC_extends
  refine ⟨max (max n1 n2) 3, fun n hn M0 hM0 => ?_⟩
  have hn1 : n1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  obtain ⟨M, hMM, hM⟩ := exists_maximal_matching (Q n) hM0
  refine ExtendsToHC.mono ?_ hMM
  rcases (three_cases ((le_max_right _ _).trans hn) hM).2.2.1 with ha | ⟨s, hb⟩ | ⟨s, hc⟩
  · exact h1 n hn1 M hM none ha
  · exact h1 n hn1 M hM (some s) hb
  · exact h2 n hn2 M hM s hc

/-- **Case (c) in the vocabulary of Mathlib only.** `cube n` is the cube, `M` a matching (not necessarily
maximal), and the hypothesis bounds the number of vertices whose edge of direction `s` is not in `M`. -/
theorem fewFree_mathlib : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (M : (cube n).Subgraph), M.IsMatching → ∀ s : Fin n,
    ({v : Fin n → Bool | ¬ M.Adj v (Function.update v s (!v s))}.ncard : ℝ) <
      (2 : ℝ) ^ (freeExp * n) →
    ∃ (u : Fin n → Bool) (p : (cube n).Walk u u), p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  classical
  obtain ⟨n0, h⟩ := fewFree
  refine ⟨n0, fun n hn => ?_⟩
  rw [cube_eq n]
  intro M hM s hs
  have hM' := isMatchingOf_edgeSet hM
  obtain ⟨M', hMM, hmax⟩ := exists_maximal_matching (Q n) hM'
  have hcard : (Wcount M' s : ℝ) < (2 : ℝ) ^ (freeExp * n) := by
    refine lt_of_le_of_lt ?_ hs
    have h1 : Wcount M' s ≤ (univ.filter fun v : V n => ¬ M.Adj v (Function.update v s (!v s))).card := by
      unfold Wcount
      refine card_le_card_of_surjOn (fun v => s(v, fl s v)) ?_
      intro e he
      obtain ⟨⟨h2, h3⟩, v, rfl⟩ := (mem_filter.1 (mem_coe.1 he)).2
      refine ⟨v, mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun h4 => h3 (hMM ?_)⟩), rfl⟩
      exact Set.mem_toFinset.2 (Subgraph.mem_edgeSet.2 h4)
    have h2 : {v : Fin n → Bool | ¬ M.Adj v (Function.update v s (!v s))}.ncard =
        (univ.filter fun v : V n => ¬ M.Adj v (Function.update v s (!v s))).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [h2]
    exact_mod_cast h1
  obtain ⟨u, p, hp, hMp⟩ := extendsToHC_iff.1 (ExtendsToHC.mono (h n hn M' hmax s hcard) hMM)
  exact ⟨u, p, hp, fun e he => hMp e (Set.mem_toFinset.2 he)⟩

end Combined.FewHoles
