module

public import BlockLaws.Raw
public import BlockLaws.Gaussian.Statement

/-!
# Covariance estimates in the original coordinates

The first block of the joint matrix is scaled by the square of the order.
The second is scaled by the order itself. The lower bound on each colour
probability includes the omitted colour.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {n D i j k : ℕ}

/-- Positivity, entrywise bounds, ellipsoid widths and a comparison with
the second moment of the observed slices. -/
structure Bounds (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (r : Colour k → ℝ) (h K : ℝ) : Prop where
  block_pos : (covariance A p q r).PosDef
  margin_pos : (marginCov r).PosDef
  scaled_margin_pos : ((n : ℝ) • marginCov r).PosDef
  joint_pos : (joint n (covariance A p q r) r).PosDef
  joint_entry : ∀ a b, |joint n (covariance A p q r) r a b| ≤ K * (n : ℝ) ^ 2
  margin_entry : ∀ a b, |((n : ℝ) • marginCov r) a b| ≤ K * (n : ℝ) ^ 2
  block_coord : ∀ {H : ℝ}, 1 ≤ H → ∀ x,
    Gaussian.q (joint n (covariance A p q r) r) x ≤ H ^ 2 →
    ∀ b, |x (.inl b)| ≤ K * h ^ 3 * H / n
  margin_coord : ∀ {H : ℝ}, 1 ≤ H → ∀ x,
    Gaussian.q (joint n (covariance A p q r) r) x ≤ H ^ 2 →
    ∀ b, |x (.inr b)| ≤ K * h * H / Real.sqrt n
  single_coord : ∀ {H : ℝ}, 1 ≤ H → ∀ x,
    Gaussian.q ((n : ℝ) • marginCov r) x ≤ H ^ 2 →
    ∀ b, |x b| ≤ K * h * H / Real.sqrt n
  compare : ∀ {H C : ℝ}, 1 ≤ H → 1 ≤ C → ∀ X Y,
    Good A p q H C X Y → (∀ e, ∑ z, slice A p q X Y z e = 0) → ∀ x,
    |ss r (observation (slice A p q X Y) r) x -
      Gaussian.q (joint n (covariance A p q r) r) x| ≤
      (K * C * h ^ 6 * H ^ 3 / Real.sqrt n) * Gaussian.q (joint n (covariance A p q r) r) x
  single_ss : ∀ x, ss r (marginObs n r) x = Gaussian.q ((n : ℝ) • marginCov r) x

/-- All constants are uniform in the order and in the number of colours. -/
def UniformBounds (D : ℕ) (L δ : ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ {i j k : ℕ} (A : Array3 n D)
    (p : Colour i → ℝ) (q : Colour j → ℝ) (r : Colour k → ℝ) (h : ℝ),
    1 ≤ h → Bounded A L → Generates A L δ → IsLaw p → IsLaw q → IsLaw r →
    (∀ a, 1 ≤ h * p a) → (∀ a, 1 ≤ h * q a) → (∀ a, 1 ≤ h * r a) →
    Bounds A p q r h K

end
end BlockLaws.Covariance
