module

public import ArcMarginals.Realization.Permanent

@[expose] public section

/-! Counting admissible bijections by a doubly stochastic matrix. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

open Equiv

namespace Relation

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (R : X → Y → Prop) [DecidableRel R] (b : X ≃ Y) {r : ℕ}

def ways : Finset (Perm X) := univ.filter fun p => ∀ x, R x (b (p x))

def weight (r : ℕ) (i j : X) : ℝ := if R j (b i) then (r : ℝ)⁻¹ else 0

lemma normalized {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p]
    (hp : 0 < r) (hc : (univ.filter p).card = r) :
    (∑ i, if p i then (r : ℝ)⁻¹ else 0) = 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,hc,mul_inv_cancel₀]
  positivity

lemma bistochastic (hp : 0 < r) (hrow : ∀ x, (univ.filter (R x)).card = r)
    (hcol : ∀ y, (univ.filter fun x => R x y).card = r) :
    Realization.Bistochastic (weight R b r) := by
  constructor
  · intro i j
    unfold weight
    split <;> positivity
  · intro i
    exact normalized (fun j => R j (b i)) hp (hcol _)
  · intro j
    refine Eq.trans ?_ (normalized (R j) hp (hrow j))
    exact Fintype.sum_equiv b _ _ (fun i => rfl)

lemma permanent_count (r : ℕ) :
    Matrix.permanent (Matrix.of (weight R b r)) =
      ((ways R b).card : ℝ) * ((r : ℝ)⁻¹) ^ Fintype.card X := by
  have he (p : Perm X) : (∏ i, weight R b r (p i) i) =
      if ∀ x, R x (b (p x)) then ((r : ℝ)⁻¹) ^ Fintype.card X else 0 := by
    split
    · rename_i h
      simp [weight,h]
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (by simp [weight,hi])
  rw [Matrix.permanent]
  simp only [Matrix.of_apply,he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem many_ways (hp : 0 < r) (hrow : ∀ x, (univ.filter (R x)).card = r)
    (hcol : ∀ y, (univ.filter fun x => R x y).card = r) :
    exp (Fintype.card X * (log r - 1)) ≤ ((ways R b).card : ℝ) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hp
  have hb := Realization.exp_neg_card_le_permanent (bistochastic R b hp hrow hcol)
  rw [permanent_count] at hb
  refine le_of_mul_le_mul_right ?_ (show 0 < ((r : ℝ)⁻¹) ^ Fintype.card X by positivity)
  refine le_trans ?_ hb
  have hi : (r : ℝ)⁻¹ = exp (-log r) := by rw [exp_neg, exp_log hr]
  rw [hi,← Real.exp_nat_mul,← Real.exp_add]
  exact exp_le_exp.mpr (le_of_eq (by ring))

end Relation

end

end SpectralFactors.Bipartite
