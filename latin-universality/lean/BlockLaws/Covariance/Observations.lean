module

public import BlockLaws.Covariance.Joint
public import BlockLaws.Covariance.Tensor

/-!
# Exact second moments of the observations

The zero sum of the slices removes the mixed term, leaving a direct sum of
an empirical block matrix and the unperturbed margin covariance.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset Matrix
noncomputable section

variable {n D i j k : ℕ} {r : Colour k → ℝ} {U : Slices n D i j}

/-- The empirically observed Gram matrix of the first two colour axes. -/
def empirical (U : Slices n D i j) (e f : Pair D i j) : ℝ :=
  (∑ z, U z e * U z f) / (n : ℝ) ^ 2

theorem empirical_moment (hn : 0 < n) (U : Slices n D i j) (y : Pair D i j → ℝ) :
    (n : ℝ) ^ 2 * form (empirical U) y = ∑ z, (∑ e, y e * U z e) ^ 2 := by
  have he : (fun e f => (n : ℝ) ^ 2 * empirical U e f) =
      fun e f => ∑ z, U z e * U z f := by
    funext e f
    rw [empirical]
    field_simp
  rw [← form_smul, he, form_sum (fun z e f => U z e * U z f)]
  exact sum_congr rfl fun z _ => form_rank_one (U z) y

/-- Summing a translated square leaves only the two pure squares. -/
theorem empirical_shifted (hn : 0 < n) (hu : ∀ e, ∑ z, U z e = 0)
    (y : Pair D i j → ℝ) (t : ℝ) :
    (∑ z, ((∑ e, y e * U z e) + t) ^ 2) =
      (n : ℝ) ^ 2 * form (empirical U) y + (n : ℝ) * t ^ 2 := by
  let f (z : Fin n) := ∑ e, y e * U z e
  have hc : ∑ z, f z = 0 := by
    unfold f
    rw [sum_comm]
    simp [← Finset.mul_sum, hu]
  rw [empirical_moment hn]
  calc
    _ = (∑ z, f z ^ 2) + (∑ z, f z) * (2 * t) + ∑ _z : Fin n, t ^ 2 := by
      rw [Finset.sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      unfold f
      ring
    _ = _ := by simp [hc, f]

theorem observation_dot (U : Slices n D i j) (r : Colour k → ℝ)
    (z : Fin n) (c : Colour k) (x : Coord D i j k → ℝ) :
    x ⬝ᵥ observation U r z c =
      (∑ e, project r (fun b => x (.inl b)) c e * U z e) +
        contrast r (fun b => x (.inr b)) c := by
  rw [dotProduct, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [project, contrast, Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [observation, Sum.elim_inl]
    ring

theorem avg_add {α : Type} [Fintype α] (p f g : α → ℝ) :
    avg p (fun a => f a + g a) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

/-- The expected second moment at fixed slices, with its exact scaling. -/
theorem observation_ss (hn : 0 < n) (hr : IsLaw r) (hu : ∀ e, ∑ z, U z e = 0)
    (x : Coord D i j k → ℝ) :
    ss r (observation U r) x =
      (n : ℝ) ^ 2 * form (extend (empirical U) r) (fun b => x (.inl b)) +
        (n : ℝ) * form (cov r) (fun b => x (.inr b)) := by
  rw [ss, ← avg_sum, extend_moment _ hr, colour_moment hr]
  simp_rw [observation_dot, empirical_shifted hn hu]
  rw [avg_add, avg_smul, avg_smul]

/-- The margin-only system has no empirical perturbation. -/
theorem single_ss (n : ℕ) (hr : IsLaw r) (x : Fin k → ℝ) :
    ss r (marginObs n r) x = Gaussian.q ((n : ℝ) • marginCov r) x := by
  rw [scaled_margin_q, colour_moment hr]
  simp only [ss, marginObs, dotProduct, contrast, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end
end BlockLaws.Covariance
