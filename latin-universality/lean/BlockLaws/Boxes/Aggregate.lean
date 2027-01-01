module

public import BlockLaws.Boxes.Geometry
public import BlockLaws.Boxes.Cover
public import BlockLaws.Boxes.Analytic

@[expose] public section

namespace BlockLaws.Boxes
open Finset

noncomputable section

variable {i j k : ℕ} {ℓ : Period i j k} {a : Target i j k} {μ : Block 1 i j k → ℝ}
    {p R : Target i j k → ℝ} {e b H τ r : ℝ}

def outside (p R : Target i j k → ℝ) (H : ℝ) (y : Target i j k) : ℝ :=
  if (1/3*H)^2 < R y then p y else 0

/-- Finite data needed for the box estimate. R is the squared radius. -/
structure Estimates (p R : Target i j k → ℝ) (r H e τ : ℝ) : Prop where
  pos : 0 < r
  nonneg : ∀ y, 0 ≤ p y
  le_one : ∀ S : Finset _, ∑ y ∈ S, p y ≤ 1
  central : ∀ y, R y ≤ H^2 → |p y - bell r (R y)| ≤ e * bell r (R y)
  tail : ∀ S : Finset _, ∑ y ∈ S, outside p R H y ≤ τ

theorem Estimates.outside_nonneg (h : Estimates p R r H e τ) (y : Target i j k) :
    0 ≤ outside p R H y := by
  rw [outside]
  split <;> first | exact h.nonneg _ | exact le_rfl

theorem Estimates.at_point (h : Estimates p R r H e τ) (g : Geometry ℓ a μ R b)
    (hH : 3 ≤ H) (hb : 0 ≤ b) (hb' : b ≤ 1/4) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (y : Target i j k) :
    |p (start ℓ a y) - p y| ≤
      32 * Real.exp 2 * (b+e) * p (halfway μ y) + outside p R H y +
        outside p R H (start ℓ a y) := by
  have hY := g.nonneg y
  have h₀ := mul_le_mul_of_nonneg_right hb' (show 0 ≤ R y+2 by linarith)
  obtain ⟨hl,hu⟩ := abs_le.mp (g.corner y)
  have hz := g.middle y
  by_cases hy : R y ≤ H^2/4
  · have hx : R (start ℓ a y) ≤ H^2 := by nlinarith
    have hm : R (halfway μ y) ≤ H^2 := by nlinarith
    have hh := local_difference h.pos hY hb hb' he he' (g.corner y) hz
      (h.central _ hx) (h.central _ (by nlinarith : R y ≤ H^2)) (h.central _ hm)
    exact (hh.trans (le_add_of_nonneg_right (h.outside_nonneg _))).trans
      (le_add_of_nonneg_right (h.outside_nonneg _))
  · have hx : (1/3*H)^2 < R (start ℓ a y) := by nlinarith
    have hy' : (1/3*H)^2 < R y := by nlinarith
    rw [outside,if_pos hy',outside,if_pos hx]
    have hh := abs_sub (p (start ℓ a y)) (p y)
    rw [abs_of_nonneg (h.nonneg _),abs_of_nonneg (h.nonneg _)] at hh
    linarith [mul_nonneg (by positivity : 0 ≤ 32 * Real.exp 2 * (b+e))
      (h.nonneg (halfway μ y))]

/-- Summation over the finite cover handles the central and outer regions
    separately. Only the outer bound pays a full volume factor. -/
theorem Estimates.aggregate (h : Estimates p R r H e τ) (g : Geometry ℓ a μ R b)
    (hH : 3 ≤ H) (hb : 0 ≤ b) (hb' : b ≤ 1/4) (he : 0 ≤ e) (he' : e ≤ 1/2)
    (S : Finset (Target i j k)) :
    |(volume ℓ:ℝ) * (∑ x ∈ corners ℓ a S, p x) - ∑ y ∈ boxes ℓ a S, p y| ≤
      32 * Real.exp 2 * (b+e) * 2^(i*j*k) + τ + (volume ℓ:ℝ)*τ := by
  rw [← sum_corners,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun y _ => h.at_point g hH hb hb' he he' y)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_corners]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (sum_halfway μ _ p h.nonneg h.le_one) (by positivity)) (h.tail _))
    (mul_le_mul_of_nonneg_left (h.tail _) (by positivity))

end
end BlockLaws.Boxes
