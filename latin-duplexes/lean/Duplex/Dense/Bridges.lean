module

public import Duplex.Dense.Powers
public import Duplex.Patch.Data

@[expose] public section

/-!
# Links with the statement and with the exchange of cells, and short forms for the applications
-/

namespace Duplex.Dense
open Finset ProperPlex ProperPlex.LatinParity

noncomputable section

variable {n : ℕ} {L : Square n} {hot : Finset (Letter n)} {D : Finset (Cell n)} {δ : ℝ}

/-- A duplex has degree two at all letters. -/
theorem isDuplex_iff {P : Finset (Cell n)} : IsDuplex L P ↔ ∀ v : Letter n, #{e ∈ P | v ∈ latin L e} = 2 := by
  simp only [Prod.forall, mem_latin, Fin.forall_fin_succ, IsDuplex]
  simp [label]

/-- From a quadratic cost to a cost. -/
theorem cost_sq_le (D : Finset (Cell n)) (θ : Phase n) :
    cost L D θ ^ 2 ≤ n ^ 2 * ∑ e ∈ D, ‖cellSum (latin L) θ e‖ ^ 2 := by
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have h := card_le_univ D
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h
  exact_mod_cast h

namespace Hot

/-- Among too many phases of small cost, two are close. -/
theorem exists_near (h : Hot L hot D δ) {I : Type} [Fintype I] (θ : I → Phase n) (hc : ∀ a, cost L D (θ a) ≤ δ * n ^ 2)
    {J : ℕ} (hJ : 0 < J) (hδ : (10 ^ 13 * J * δ) ^ J * n ≤ 1) (hI : 8 * 12 ^ J * (n : ℝ) < Fintype.card I) :
    ∃ a b, a ≠ b ∧ Near (θ a - θ b) := by
  by_contra! hf
  exact absurd (h.card_le_family θ hc hf hJ hδ) (not_le.mpr hI)

end Hot

end

end Duplex.Dense
