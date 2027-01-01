module

/- Adapted from ProperPlex/Covariance/Cell.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Base

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

/-- Weighted average of the colour coordinates. -/
def mean (p t : Fin m → ℝ) : ℝ := ∑ i, p i * t i

/-- A centred angle in radians. The input t is already in radians. -/
def centered (p t : Fin m → ℝ) (i : Fin m) : ℝ := t i - mean p t

def cov (p t s : Fin m → ℝ) : ℝ := ∑ i, p i * centered p t i * centered p s i

theorem centered_mean {p : Fin m → ℝ} (hp : ∑ i, p i = 1) (t : Fin m → ℝ) :
    ∑ i, p i * centered p t i = 0 := by
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  exact sub_self _

theorem cov_raw {p : Fin m → ℝ} (hp : ∑ i, p i = 1) (t s : Fin m → ℝ) :
    cov p t s = ∑ i, p i * centered p t i * s i := by
  have he := centered_mean hp t
  unfold cov
  simp_rw [show ∀ i, centered p s i = s i - mean p s from fun _ => rfl]
  rw [show ∑ i, p i * centered p t i * (s i - mean p s) =
      (∑ i, p i * centered p t i * s i) - (∑ i, p i * centered p t i) * mean p s by
    simp only [mul_sub,sum_sub_distrib,sum_mul]]
  rw [he,zero_mul,sub_zero]

theorem cov_eq {p : Fin m → ℝ} (hp : ∑ i, p i = 1) (t s : Fin m → ℝ) :
    cov p t s = (∑ i, p i * t i * s i) - mean p t * mean p s := by
  rw [cov_raw hp]
  simp only [centered,mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  unfold mean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem cov_pairs {p : Fin m → ℝ} (hp : ∑ i, p i = 1) (t s : Fin m → ℝ) :
    ∑ i, ∑ j, p i * p j * (t i - t j) * (s i - s j) = 2 * cov p t s := by
  let c := ∑ i, p i * t i * s i
  have inner (i) :
      ∑ j, p i * p j * (t i - t j) * (s i - s j) =
        p i * t i * s i - p i * t i * mean p s -
          p i * s i * mean p t + p i * c := by
    rw [show (∑ j, p i * p j * (t i - t j) * (s i - s j)) =
        ∑ j, (p i * t i * s i * p j - p i * t i * (p j * s j) -
          p i * s i * (p j * t j) + p i * (p j * t j * s j)) from
      sum_congr rfl fun j _ => by ring]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hp,mul_one,c,mean]
  simp_rw [inner]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,hp,cov_eq hp]
  dsimp only [c,mean]
  ring

theorem cov_pos {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (t : Fin m → ℝ) :
    0 ≤ cov p t t := by
  apply sum_nonneg
  intro i _
  rw [mul_assoc, ← pow_two]
  exact mul_nonneg (hp _) (sq_nonneg _)

end

end ProperPlex.Covariance
