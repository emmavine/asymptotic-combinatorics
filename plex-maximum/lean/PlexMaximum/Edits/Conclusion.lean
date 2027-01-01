module

public import PlexMaximum.Edits.PairBound
public import PlexMaximum.Edits.Comparison
public import PlexMaximum.Edits.Groups

@[expose] public section

/-! The exact linear cost at an admissible table, with a quadratic remainder. -/

namespace PlexMaximum.Edits

open Finset LatinPlexes
open PerfectCovers (editSet editDistance)
open scoped Classical

noncomputable section

variable {n r : ℕ} {A : Square n}

theorem cost_identity (hn : 0 < n) (ha : Admissible r A) (L : Square n) :
    (full L r:ℝ) - (full A r:ℝ) * (1 - (r:ℝ) * editDistance L A / n) =
      (visits A r (editSet L A) - hits A r (editSet L A)) + hits L r (editSet L A) := by
  rw [uniform_visits hn ha.isotope,editDistance]
  linarith only [change_eq L A r]

theorem cost_bounds (hn : 0 < n) (ha : Admissible r A) (L : Square n) :
    |(full L r:ℝ) - (full A r:ℝ) * (1 - (r:ℝ) * editDistance L A / n)| ≤
      pairs A r (editSet L A) + pairs L r (editSet L A) := by
  let D := editSet L A
  have hh := hits_le_pairs L r D (fun _ ht => no_single_hit ha ht)
  rw [cost_identity hn ha,abs_of_nonneg (add_nonneg
    (sub_nonneg.mpr (hits_le A r D)) (hits_nonneg L r D))]
  exact add_le_add (sub_le_iff_le_add'.mpr (visits_le A r D)) hh

theorem absolute_of_pair (hr : 1 ≤ r) (hp : PairBound r) : AbsoluteCost r := by
  obtain ⟨C,hC,N,hN,h⟩ := hp
  refine ⟨2*C,by positivity,N,by omega,?_⟩
  intro n hn L A hL hA
  have hn' : 0 < n := by omega
  let D := editSet L A
  have h₁ := pairs_bound hr hC hn' D (h n hn A hA.isotope.latin)
  have h₂ := pairs_bound hr hC hn' D (h n hn L hL)
  refine (cost_bounds hn' hA L).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold editDistance D
  ring

/-- Uniform variation for arbitrary pairs of Latin squares. -/
theorem edit_bound (hr : 1 ≤ r) : EditBound r :=
  edit_bound_of_pair hr (pair_bound hr)

/-- The absolute quadratic error does not require the asymptotic formula. -/
theorem absolute_cost (hr : 1 ≤ r) : AbsoluteCost r :=
  absolute_of_pair hr (pair_bound hr)

/-- At an admissible square the relative first-order loss is the degree times the edit ratio. -/
theorem edit_cost (hr : 1 ≤ r) (h : Sharp r) : EditCost r :=
  relative_cost h (absolute_cost hr)

/-- Every nonempty sufficiently small edit strictly decreases the full count. -/
theorem strict_loss (hr : 1 ≤ r) (h : Sharp r) : StrictLoss r :=
  strict_of_cost hr h (edit_cost hr h)

end

end PlexMaximum.Edits

