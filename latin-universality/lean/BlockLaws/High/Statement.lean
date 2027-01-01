module

public import BlockLaws.Statement

@[expose] public section

/-!
# Large block frequencies under independent colours

The offset is arbitrary. No exact margin condition is imposed on either
of the two sampled colourings.
-/

namespace BlockLaws.High

open Finset

noncomputable section

variable {n D i j : ℕ}

/-- The reference colour on either axis contributes no frequency. -/
def T0 (T : Pair D i j → ℝ) (d : Fin D) : Colour i → Colour j → ℝ
  | some a, some b => T (d, a, b)
  | _, _ => 0

def angle (A : Array3 n D) (T : Pair D i j → ℝ) (b : ℝ)
    (X : Paint n i) (Y : Paint n j) (z : Fin n) : ℝ :=
  b + ∑ x, ∑ y, ∑ d, (A x y z d : ℝ) * T0 T d (X x) (Y y)

def loss (A : Array3 n D) (T : Pair D i j → ℝ) (b : ℝ)
    (X : Paint n i) (Y : Paint n j) : ℝ :=
  ∑ z, (1 - Real.cos (angle A T b X Y z))

/-- The constants are uniform in the number of mark coordinates, colour
counts, phase offset and the two free scales h and l. -/
def HighFrequency : Prop :=
  ∀ L δ : ℝ, 1 ≤ L → 0 < δ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {n D i j : ℕ} (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
      (h u : ℝ) (l : ℕ) (T : Pair D i j → ℝ) (b : ℝ),
      Bounded A L → Generates A L δ → IsLaw p → IsLaw q →
      (∀ a, 1 ≤ h * p a) → (∀ a, 1 ≤ h * q a) → 1 ≤ h →
      0 < u → u ≤ Real.pi → (∀ e, |T e| ≤ u) → (∃ e, |T e| = u) →
      1 ≤ l → C * (l : ℝ) ≤ n →
      avg (iid p) (fun X => avg (iid q) (fun Y =>
        Real.exp (- loss A T b X Y / (4 * h^2)))) ≤
        C * (Real.exp (-c * l / h^4) +
             Real.exp (-c * n / ((l : ℝ)^2 * h^8)) +
             Real.exp (-c * n * min 1 ((l : ℝ) * u^2) / h^6))

example (T : Pair D i j → ℝ) (d : Fin D) (a : Colour i) : T0 T d a none = 0 := by
  cases a <;> rfl

example (T : Pair D i j → ℝ) (d : Fin D) (a : Fin i) (b : Fin j) :
    T0 T d (some a) (some b) = T (d, a, b) := rfl

end
end BlockLaws.High
