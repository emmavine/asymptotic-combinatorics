module

public import BlockLaws.Covariance.Observations
public import BlockLaws.Covariance.Perturbation

/-!
# Comparing the empirical and model second moments

Only the pair form incurs a perturbation. Averaging over the last colour
then restores the full block form on both sides.
-/

@[expose] public section

namespace BlockLaws.Covariance
open Finset
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {T h K H C : ℝ}
  {p : Colour i → ℝ} {q : Colour j → ℝ} {r : Colour k → ℝ}
  {X : Paint n i} {Y : Paint n j}

/-- Entrywise control on the good event becomes a uniform relative estimate
on the pair form, with exactly six powers of the probability parameter. -/
theorem pair_error (ht : 0 < T) (hk : D * T ≤ K) (hh : 1 ≤ h)
    (hp : IsLaw p) (hq : IsLaw q)
    (hmp : ∀ a, 1 ≤ h * p a) (hmq : ∀ a, 1 ≤ h * q a)
    (hb : Coercive (pairCov A p q) (T * h ^ 4))
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hg : Good A p q H C X Y) (y : Pair D i j → ℝ) :
    |form (empirical (slice A p q X Y)) y - form (pairCov A p q) y| ≤
      (K * C * h ^ 6 * H ^ 3 / Real.sqrt n) * form (pairCov A p q) y := by
  let ε := C * H ^ 3 / Real.sqrt n
  have hh' := zero_lt_one.trans_le hh
  have hH' := zero_lt_one.trans_le hH
  have hC' := zero_lt_one.trans_le hC
  have hε : 0 ≤ ε := by
    unfold ε
    positivity
  have he : ∀ a b, |empirical (slice A p q X Y) a b - pairCov A p q a b| ≤ ε := hg.2
  have hd := pair_card (D := D) hp hq hmp hmq
  have hy := hb.nonneg (by positivity) y
  apply (form_error hε he y).trans
  calc
    _ ≤ ε * (D * h ^ 2) * (T * h ^ 4 * form (pairCov A p q) y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd hε) (hb y) (energy_nonneg _) (by positivity)
    _ = (D * T) * (C * h ^ 6 * H ^ 3 / Real.sqrt n * form (pairCov A p q) y) := by
      unfold ε
      ring
    _ ≤ K * (C * h ^ 6 * H ^ 3 / Real.sqrt n * form (pairCov A p q) y) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

/-- Only the block part contributes to the difference of the two second moments. -/
theorem compare (hn : 0 < n) (ht : 0 < T) (hk : D * T ≤ K) (hh : 1 ≤ h)
    (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r)
    (hmp : ∀ a, 1 ≤ h * p a) (hmq : ∀ a, 1 ≤ h * q a)
    (hb : Coercive (pairCov A p q) (T * h ^ 4)) (hm : (marginCov r).PosDef)
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hg : Good A p q H C X Y)
    (hu : ∀ e, ∑ z, slice A p q X Y z e = 0) (x : Coord D i j k → ℝ) :
    |ss r (observation (slice A p q X Y) r) x -
      Gaussian.q (joint n (covariance A p q r) r) x| ≤
      (K * C * h ^ 6 * H ^ 3 / Real.sqrt n) * Gaussian.q (joint n (covariance A p q r) r) x := by
  let τ := K * C * h ^ 6 * H ^ 3 / Real.sqrt n
  have hK : 0 ≤ K := (mul_nonneg (Nat.cast_nonneg _) ht.le).trans hk
  have hH' := zero_lt_one.trans_le hH
  have hC' := zero_lt_one.trans_le hC
  have hτ : 0 ≤ τ := by
    unfold τ
    positivity
  let v (b : Block D i j k) := x (.inl b)
  have he := extend_relative hr (pair_error ht hk hh hp hq hmp hmq hb hH hC hg) v
  apply le_trans _ (mul_le_mul_of_nonneg_left (block_le_joint hm n (covariance A p q r) x) hτ)
  rw [observation_ss hn hr hu, joint_q, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg (n : ℝ)), mul_left_comm τ]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end
end BlockLaws.Covariance
