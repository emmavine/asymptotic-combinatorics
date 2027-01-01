module

public import BlockLaws.Covariance.Statement
public import Mathlib.Algebra.Order.Star.Real

/-!
# Reduction to finite estimates at fixed parameters

The constant compensates separately for the entrywise Gram bound, the
coercivity of the mark Gram matrix and the number of mark coordinates.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {α : Type} [Fintype α]

/-- Sum of squared coordinates in the given basis. -/
def energy (x : α → ℝ) : ℝ := ∑ a, x a ^ 2

/-- A quadratic form written directly in terms of its entries. -/
def form (B : α → α → ℝ) (x : α → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * x b * B a b

/-- A uniform lower bound for a quadratic form in reciprocal notation. -/
def Coercive (B : α → α → ℝ) (J : ℝ) : Prop :=
  ∀ x, energy x ≤ J * form B x

/-- Loss for recovering all mark coordinates from frequent marks. -/
def markLoss (D : ℕ) (L δ : ℝ) : ℝ := D * L ^ 2 / δ

/-- One constant for all the finite conclusions. -/
def boundConstant (D : ℕ) (L δ : ℝ) : ℝ :=
  1 + L ^ 2 + markLoss D L δ + D * markLoss D L δ

/-- The remaining pointwise estimates may use any constant satisfying these
four scalar inequalities. -/
theorem uniform_of_pointwise {D : ℕ} {L δ : ℝ} (hD : 0 < D) (hL : 1 ≤ L) (hδ : 0 < δ)
    (step : ∀ {K : ℝ}, 1 ≤ K → L ^ 2 ≤ K → markLoss D L δ ≤ K ^ 2 →
      D * markLoss D L δ ≤ K →
      ∀ n : ℕ, 0 < n → ∀ {i j k : ℕ} (A : Array3 n D) (p : Colour i → ℝ)
      (q : Colour j → ℝ) (r : Colour k → ℝ) (h : ℝ), 1 ≤ h →
      Bounded A L → Generates A L δ → IsLaw p → IsLaw q → IsLaw r →
      (∀ a, 1 ≤ h * p a) → (∀ a, 1 ≤ h * q a) → (∀ a, 1 ≤ h * r a) →
      Bounds A p q r h K) : UniformBounds D L δ := by
  let T := markLoss D L δ
  have hL' := zero_lt_one.trans_le hL
  have ht : 0 < T := by
    unfold T markLoss
    positivity
  have hdt : 0 ≤ (D : ℝ) * T := by positivity
  have hl := sq_nonneg L
  let K := boundConstant D L δ
  have hk : K = 1 + L ^ 2 + T + D * T := rfl
  have hk1 : 1 ≤ K := by linarith
  have hk2 : L ^ 2 ≤ K := by linarith
  have hk3 : T ≤ K ^ 2 := by nlinarith
  have hk4 : (D : ℝ) * T ≤ K := by linarith
  exact ⟨K, hk1, step hk1 hk2 hk3 hk4⟩

end
end BlockLaws.Covariance
