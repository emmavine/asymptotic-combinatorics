module

public import SpectralFactors.Nibble.Means

@[expose] public section

/-! Weighted branching bound for a single round. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

/-- Admissible increments from a state. -/
def choices (a z : ℝ) (P : Finset B) : Finset (Finset B) :=
  univ.filter fun S => Disjoint P S ∧ A.Ready a (shrink a z) (P ∪ S)

def branch (D : ℕ) (a z : ℝ) : ℝ := rate D a z * exp (rate D a z)

theorem one_round (q : Scale d D a) (hz : a ≤ z) (hz' : z ≤ 1) {P : Finset B}
    (h : A.Ready a z P) :
    exp ((1 - 2 * err a z) * step a * A.U P - 400 * a ^ 116 * A.m) ≤
      ∑ S ∈ A.choices a z P, branch D a z ^ S.card := by
  let V := A.vacant P
  let R : Coins B := ⟨A.live V, rate D a z, (q.rate_pos hz).le⟩
  have he (ω : B → Bool) (hw : R.space.weight ω ≠ 0)
      (hω : ∀ e, ¬ A.bad R V a e ω) : marks ω ∈ A.choices a z P := by
    have hh := A.extend h.1 (A.success_matching hω) (R.positive_active ω hw)
    refine mem_filter.mpr ⟨mem_univ _,hh.1,hh.2,?_⟩
    rw [A.vacant_union]
    exact A.advance q hz hz' R rfl rfl h.2 hω
  have hp := (A.success_mass q hz R rfl V).trans (R.mass_bound _ _ he)
  refine le_of_mul_le_mul_left ?_ (exp_pos (-R.rate * R.active.card))
  rw [← exp_add]
  refine le_trans (exp_le_exp.mpr ?_) hp
  change -rate D a z * (A.live (A.vacant P)).card + _ ≤ _
  linarith [A.alive_lower q hz h]

end Frame

end

end SpectralFactors.Nibble
