module

public import PlexMaximum.Core
public import PlexMaximum.Groups.Consequences
public import PlexMaximum.Rare.Normalize
public import PlexMaximum.Rare.Weighted.Conclusion
public import PlexMaximum.Rare.Lift.Conclusion

@[expose] public section

/-! Full plexes in Latin squares, from the maximum to sparse examples. -/

namespace PlexMaximum

open NearTransversals Finset
open scoped Classical
open Real

noncomputable section

/-- A nonempty family of duplexes exponentially below the reference scale. -/
theorem rare_duplexes {q : ℕ} [NeZero q] (a : Fin (3*q) ≃ Rare.Letter q) (ho : Odd q) :
    IsLatin (Rare.twist a) ∧ 0 < LatinPlexes.full (Rare.twist a) 2 ∧
      (LatinPlexes.full (Rare.twist a) 2:ℝ) ≤ Rare.reference (3*q) *
        exp (-log (9/8)*(3*q:ℕ) + 41 * √((3*q:ℕ):ℝ) * log 2) := by
  obtain ⟨hl,hd,h⟩ := Rare.rare_of_bounds Rare.weighted_bound Rare.lift_bound a ho
  have hn : 1 ≤ 3*q := by have := NeZero.pos q; omega
  have hp : 0 ≤ Rare.reference (3*q) := by unfold Rare.reference; positivity
  exact ⟨hl,hd,h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (Rare.penalty_le hn)) hp)⟩

/-- Uniform in the group and the identification with the label set. -/
theorem group_existence {r : ℕ} (hr : 1 ≤ r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n),
      0 < LatinPlexes.full (LatinPlexes.table e) r ↔ GroupCondition r G :=
  Groups.eventual_positive_iff hr

end

end PlexMaximum
