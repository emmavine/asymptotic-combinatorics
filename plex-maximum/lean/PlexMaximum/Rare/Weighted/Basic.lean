module

public import PlexMaximum.Rare.Statement

@[expose] public section

/-! Priority pools, conditional weights, and the two finite summations. -/

namespace PlexMaximum.Rare.Weighted

open Finset
open scoped Classical

noncomputable section

variable {m : ℕ} {w : Weight m} {S : Finset (Matching m)}

abbrev Priorities (m : ℕ) := Fin m → Fin m
abbrev Pair (m : ℕ) := Fin m × Fin m

def choice (i : Fin m) (p : Matching m) : Pair m := (p.1 i,p.2 i)

/-- A pair stays available when both owners have priority at most that of the current row. -/
def available (q : Priorities m) (p : Matching m) (i : Fin m) : Finset (Pair m) :=
  univ.filter fun z => q (p.1.symm z.1) ≤ q i ∧ q (p.2.symm z.2) ≤ q i

def pool (w : Weight m) (q : Priorities m) (p : Matching m) (i : Fin m) : ℝ :=
  ∑ z ∈ available q p i, w i z.1 z.2

def share (w : Weight m) (q : Priorities m) (p : Matching m) (i : Fin m) : ℝ :=
  w i (p.1 i) (p.2 i) / pool w q p i

def rate (t : Fin m) : ℝ := ((t.val : ℝ) + 1) / m

def allowance (t : Fin m) : ℝ := 2*(m:ℝ) * (rate t)^2 + 12

theorem allowance_pos (t : Fin m) : 0 < allowance t := by
  unfold allowance
  positivity

theorem budget_eq (m : ℕ) : budget m = ∏ t : Fin m, allowance t := by
  rw [budget,← Fin.prod_univ_eq_prod_range]
  rfl

theorem budget_pos (m : ℕ) : 0 < budget m := by
  rw [budget_eq]
  exact prod_pos fun t _ => allowance_pos t

theorem own_choice (q : Priorities m) (p : Matching m) (i : Fin m) :
    choice i p ∈ available q p i := by
  simp [choice, available]

variable {p : Matching m}

theorem pool_pos (h : Regular w S) (hp : p ∈ S) (q : Priorities m) (i : Fin m) :
    0 < pool w q p i := by
  refine lt_of_lt_of_le (h.positive p hp i) ?_
  exact single_le_sum (f := fun z : Pair m => w i z.1 z.2)
    (fun z _ => h.nonneg _ _ _) (own_choice q p i)

theorem share_nonneg (h : Regular w S) (hp : p ∈ S) (q : Priorities m) (i : Fin m) :
    0 ≤ share w q p i :=
  div_nonneg (h.nonneg _ _ _) (pool_pos h hp _ _).le

theorem weight_pos (h : Regular w S) (hp : p ∈ S) : 0 < productAt w p :=
  prod_pos fun i _ => h.positive p hp i

def Greedy : Prop := ∀ {m : ℕ} {w : Weight m} {S : Finset (Matching m)}, Regular w S →
  ∀ q : Priorities m, (∑ p ∈ S, ∏ i, share w q p i) ≤ 1

def FixedMatching : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {w : Weight m} {S : Finset (Matching m)}, Regular w S →
    ∀ p ∈ S, (∑ _q : Priorities m, productAt w p) ≤
      ∑ q : Priorities m, budget m * ∏ i, share w q p i

theorem assemble (hg : Greedy) (hf : FixedMatching) : WeightedBound := by
  intro m hm w S h
  let _ : Nonempty (Priorities m) := ⟨id⟩
  have hc : (0:ℝ) < Fintype.card (Priorities m) := by positivity
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = ∑ p ∈ S, ∑ _q : Priorities m, productAt w p := by
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    _ ≤ ∑ p ∈ S, ∑ q : Priorities m, budget m * ∏ i, share w q p i :=
      sum_le_sum fun p hp => hf hm h p hp
    _ = ∑ q : Priorities m, budget m * ∑ p ∈ S, ∏ i, share w q p i := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _q : Priorities m, budget m :=
      sum_le_sum fun q _ => mul_le_of_le_one_right (budget_pos _).le (hg h q)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end

end PlexMaximum.Rare.Weighted
