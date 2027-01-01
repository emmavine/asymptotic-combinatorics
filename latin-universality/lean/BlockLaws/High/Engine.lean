module

public import BlockLaws.High.Statement

@[expose] public section

/-!
# Constants and reduction to a squared expectation

The constants are independent of the number of mark coordinates and
of the number of colours. The same prefactor absorbs the square root
and ensures enough rows for the deterministic selection.
-/

namespace BlockLaws.High

open Real

noncomputable section

/-- Cost per selected row, including both directions of conflicts. -/
def reserve (L δ : ℝ) : ℝ := max 2 (2 * (L + 2 * L^2) / δ)

/-- Loss in one isolated column, before multiplying by the probabilities. -/
def gap (L : ℝ) : ℝ := 1 / (π * L)^2

/-- Linear lower bound after multiplying the column factors. -/
def slope (L : ℝ) : ℝ := gap L / (1 + gap L * L)

def activeLevel (δ : ℝ) : ℝ := δ / 4

def meanLevel (L δ : ℝ) : ℝ := activeLevel δ * slope L

def change (L : ℝ) : ℝ := 8 * L^2

def rowRate (L δ : ℝ) : ℝ := activeLevel δ ^ 2 / (2 * L^2)

def colRate (L δ : ℝ) : ℝ := meanLevel L δ ^ 2 / (8 * change L ^ 2)

def decayRate (L δ : ℝ) : ℝ := meanLevel L δ / 16

def rate (L δ : ℝ) : ℝ := min (rowRate L δ) (min (colRate L δ) (decayRate L δ)) / 2

def scaleLoss (l : ℕ) (u : ℝ) : ℝ := min 1 ((l : ℝ) * u^2)

variable {L δ h u : ℝ} {n l : ℕ}

theorem reserve_ge_two (L δ : ℝ) : 2 ≤ reserve L δ := le_max_left _ _

theorem reserve_pos (L δ : ℝ) : 0 < reserve L δ :=
  lt_of_lt_of_le (by norm_num) (reserve_ge_two L δ)

theorem gap_pos (hL : 1 ≤ L) : 0 < gap L := by
  unfold gap
  positivity

theorem slope_pos (hL : 1 ≤ L) : 0 < slope L := by
  have := gap_pos hL
  unfold slope
  positivity

theorem activeLevel_pos (hδ : 0 < δ) : 0 < activeLevel δ := by
  unfold activeLevel
  positivity

theorem meanLevel_pos (hL : 1 ≤ L) (hδ : 0 < δ) : 0 < meanLevel L δ :=
  mul_pos (activeLevel_pos hδ) (slope_pos hL)

theorem change_pos (hL : 1 ≤ L) : 0 < change L := by
  unfold change
  positivity

theorem rate_pos (hL : 1 ≤ L) (hδ : 0 < δ) : 0 < rate L δ := by
  have := activeLevel_pos hδ
  have := meanLevel_pos hL hδ
  have := change_pos hL
  unfold rate rowRate colRate decayRate
  positivity

theorem scaleLoss_pos (hl : 1 ≤ l) (hu : 0 < u) : 0 < scaleLoss l u := by
  unfold scaleLoss
  positivity

theorem size_pos (hl : 1 ≤ l) (hn : reserve L δ * l ≤ n) : 0 < (n : ℝ) :=
  lt_of_lt_of_le (mul_pos (reserve_pos L δ) (by positivity)) hn

/-- The estimate immediately after resampling. -/
def SquaredBound : Prop :=
  ∀ L δ : ℝ, 1 ≤ L → 0 < δ →
    ∀ {n D i j : ℕ} (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
      (h u : ℝ) (l : ℕ) (T : Pair D i j → ℝ) (b : ℝ),
      Bounded A L → Generates A L δ → IsLaw p → IsLaw q →
      (∀ a, 1 ≤ h * p a) → (∀ a, 1 ≤ h * q a) → 1 ≤ h →
      0 < u → u ≤ π → (∀ e, |T e| ≤ u) → (∃ e, |T e| = u) →
      1 ≤ l → reserve L δ * l ≤ n →
      (avg (iid p) (fun X => avg (iid q) (fun Y =>
        exp (- loss A T b X Y / (4 * h^2))))) ^ 2 ≤
        2 * exp (-rowRate L δ * l / h^4) +
        (2 * exp (-colRate L δ * n / ((l : ℝ)^2 * h^8)) +
          exp (-decayRate L δ * n * scaleLoss l u / h^6))

theorem halve_exp {a b x : ℝ} (hab : 2 * a ≤ b) (hx : 0 ≤ x) :
    exp (-b * x) ≤ exp (-a * x) ^ 2 := by
  rw [sq, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hab hx]

theorem sum_squares {x y z C f : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hC : 2 ≤ C) (hf : f^2 ≤ 2 * x^2 + (2 * y^2 + z^2)) :
    f ≤ C * (x + y + z) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ x+y+z))
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz]

theorem of_squaredBound (h : SquaredBound) : HighFrequency := by
  intro L δ hL hδ
  refine ⟨rate L δ, reserve L δ, rate_pos hL hδ, reserve_pos L δ, ?_⟩
  intro n D i j A p q r u l T b hA hG hp hq hp' hq' hr hu hπ hT hmax hl hn
  have h₁ : 2 * rate L δ ≤ rowRate L δ := by
    unfold rate
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_left _ _
  have h₂ : 2 * rate L δ ≤ min (colRate L δ) (decayRate L δ) := by
    unfold rate
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min_le_right _ _
  apply sum_squares (exp_pos _).le (exp_pos _).le (exp_pos _).le (reserve_ge_two L δ)
  refine (h L δ hL hδ A p q r u l T b hA hG hp hq hp' hq' hr hu hπ hT hmax hl hn).trans ?_
  unfold scaleLoss
  simp only [mul_assoc, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (halve_exp h₁ (by positivity)) (by norm_num))
    (add_le_add (mul_le_mul_of_nonneg_left (halve_exp (h₂.trans (min_le_left _ _))
      (by positivity)) (by norm_num)) (halve_exp (h₂.trans (min_le_right _ _)) (by positivity)))

end
end BlockLaws.High
