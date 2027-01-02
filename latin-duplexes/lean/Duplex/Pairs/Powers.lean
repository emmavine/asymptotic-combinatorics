module

public import Mathlib

@[expose] public section

/-!
# Entries and traces of the powers of a matrix

The two extreme factors are measured by the norm of a row, the others by the operator norm.
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ : Type} [Fintype σ]

/-- The square of the Euclidean norm. -/
def mass (x : σ → ℂ) : ℝ := ∑ v, ‖x v‖ ^ 2

lemma mass_nonneg (x : σ → ℂ) : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _

/-- The operator norm is at most `θ`. -/
def Small (θ : ℝ) (B : Matrix σ σ ℂ) : Prop := ∀ x, mass (B.mulVec x) ≤ θ ^ 2 * mass x

lemma dot_le (x y : σ → ℂ) : ‖∑ v, x v * y v‖ ≤ √(mass x) * √(mass y) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun v => ‖x v‖) fun v => ‖y v‖

variable {B : Matrix σ σ ℂ} {θ : ℝ}

lemma Small.pow (h : Small θ B) (q : ℕ) (x : σ → ℂ) : mass ((B ^ q).mulVec x) ≤ (θ ^ q) ^ 2 * mass x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine (h _).trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    ring

lemma entry_eq (B : Matrix σ σ ℂ) (q : ℕ) (v w : σ) :
    (B ^ (q + 2)) v w = ∑ u, B v u * ((B ^ q).mulVec fun t => B t w) u := by
  rw [show q + 2 = 1 + (q + 1) by ring, pow_add, pow_one, Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [pow_succ, Matrix.mul_apply]; rfl

lemma Small.entry (h : Small θ B) (hs : B.IsSymm) (ht : 0 ≤ θ) (q : ℕ) (v w : σ) :
    ‖(B ^ (q + 2)) v w‖ ≤ √(mass (B v)) * √(mass (B w)) * θ ^ q := by
  rw [entry_eq]
  refine (dot_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (Real.sqrt_le_sqrt (h.pow q _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg ht q), mul_comm]
  congr 3
  ext t; exact hs.apply w t

/-- The sum of the squares of all entries. -/
def energy (B : Matrix σ σ ℂ) : ℝ := ∑ v, mass (B v)

lemma Small.trace (h : Small θ B) (hs : B.IsSymm) (ht : 0 ≤ θ) (q : ℕ) : ‖(B ^ (q + 2)).trace‖ ≤ energy B * θ ^ q := by
  rw [Matrix.trace, energy, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => (h.entry hs ht q v v).trans_eq ?_)
  rw [Real.mul_self_sqrt (mass_nonneg _)]

lemma geometric_le {t : ℝ} (h : 0 ≤ t) (h' : t < 1) (n : ℕ) : ∑ q ∈ range n, t ^ q ≤ (1 - t)⁻¹ :=
  (summable_geometric_of_lt_one h h').sum_le_tsum _ (fun _ _ => pow_nonneg h _) |>.trans_eq
    (tsum_geometric_of_lt_one h h')

end

end Duplex.Pairs
