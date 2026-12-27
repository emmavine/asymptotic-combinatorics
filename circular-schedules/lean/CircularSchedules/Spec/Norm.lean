module

public import Mathlib

/-! # From quadratic forms on vectors of sum zero to the operator norm -/

@[expose] public section

namespace CircularSchedules.Spec
open Finset

noncomputable section

/-! ## From the quadratic form to the bilinear form -/

section Norm
variable {V : Type*} [Fintype V]

/-- Bilinear form. -/
def bf (M : V → V → ℝ) (f g : V → ℝ) : ℝ := ∑ a, ∑ b, M a b * f a * g b

lemma bf_add_left (M : V → V → ℝ) (f f' g : V → ℝ) : bf M (f + f') g = bf M f g + bf M f' g := by
  unfold bf; simp only [← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [Pi.add_apply]; ring
lemma bf_add_right (M : V → V → ℝ) (f g g' : V → ℝ) : bf M f (g + g') = bf M f g + bf M f g' := by
  unfold bf; simp only [← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp only [Pi.add_apply]; ring
lemma bf_smul (M : V → V → ℝ) (r s : ℝ) (f g : V → ℝ) : bf M (fun a => r * f a) (fun a => s * g a) = r * s * bf M f g := by
  unfold bf; simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- Norm. -/
def nm (f : V → ℝ) : ℝ := Real.sqrt (∑ a, f a ^ 2)
lemma nm_nonneg (f : V → ℝ) : 0 ≤ nm f := Real.sqrt_nonneg _
lemma nm_sq (f : V → ℝ) : nm f ^ 2 = ∑ a, f a ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma polar {A : V → V → ℝ} (hs : ∀ a b, A a b = A b a) {τ : ℝ} (hτ : ∀ g : V → ℝ, ∑ a, g a = 0 → ∑ a, g a ^ 2 ≤ 1 → |bf A g g| ≤ τ)
    {f g : V → ℝ} (f0 : ∑ a, f a = 0) (g0 : ∑ a, g a = 0) : |bf A f g| ≤ τ * (nm f * nm g) := by
  have quad : ∀ h : V → ℝ, ∑ a, h a = 0 → |bf A h h| ≤ τ * ∑ a, h a ^ 2 := by
    intro h h0
    rcases (nm_nonneg h).eq_or_lt with z | pos
    · have hz : ∀ a, h a = 0 := fun a => by
        have h1 : ∑ a, h a ^ 2 = 0 := by rw [← nm_sq, ← z]; norm_num
        have := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (h a)).1 h1 a (mem_univ a)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      unfold bf; simp [hz]
    · have := hτ (fun a => (nm h)⁻¹ * h a) (by rw [← mul_sum, h0, mul_zero]) (by
        simp only [mul_pow]; rw [← mul_sum, ← nm_sq, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow])
      rw [bf_smul, abs_mul, abs_of_pos (by positivity)] at this
      rw [← nm_sq]
      calc |bf A h h| = nm h ^ 2 * ((nm h)⁻¹ * (nm h)⁻¹ * |bf A h h|) := by field_simp
        _ ≤ nm h ^ 2 * τ := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_comm _ _
  have sym : bf A g f = bf A f g := by
    unfold bf; rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hs]; ring
  -- scaled polarization
  have pol : ∀ r s : ℝ, 0 < r → 0 < s → r * s * |bf A f g| ≤ τ * (r ^ 2 * nm f ^ 2 + s ^ 2 * nm g ^ 2) / 2 := by
    intro r s hr hs'
    have q1 := quad ((fun a => r * f a) + fun a => s * g a) (by simp only [Pi.add_apply]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, f0, g0]; ring)
    have q2 := quad ((fun a => r * f a) + fun a => (-s) * g a) (by simp only [Pi.add_apply]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, f0, g0]; ring)
    have e : ∀ s : ℝ, bf A ((fun a => r * f a) + fun a => s * g a) ((fun a => r * f a) + fun a => s * g a) =
        r ^ 2 * bf A f f + 2 * (r * s) * bf A f g + s ^ 2 * bf A g g := fun s => by
      rw [bf_add_left, bf_add_right, bf_add_right, bf_smul, bf_smul, bf_smul, bf_smul, sym]; ring
    have n : ∀ s : ℝ, ∑ a, ((fun a => r * f a) + fun a => s * g a) a ^ 2 = r ^ 2 * nm f ^ 2 + s ^ 2 * nm g ^ 2 + 2 * (r * s) * ∑ a, f a * g a := fun s => by
      rw [nm_sq, nm_sq, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring
    rw [e, n] at q1 q2
    obtain ⟨a1, a2⟩ := abs_le.1 q1
    obtain ⟨b1, b2⟩ := abs_le.1 q2
    have : |4 * (r * s) * bf A f g| ≤ 2 * (τ * (r ^ 2 * nm f ^ 2 + s ^ 2 * nm g ^ 2)) := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by positivity)] at this
    linarith
  rcases (nm_nonneg f).eq_or_lt with z | pf
  · have hz : ∀ a, f a = 0 := fun a => by
      have h1 : ∑ a, f a ^ 2 = 0 := by rw [← nm_sq, ← z]; norm_num
      exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (f a)).1 h1 a (mem_univ a))
    rw [← z]; unfold bf; simp [hz]
  rcases (nm_nonneg g).eq_or_lt with z | pg
  · have hz : ∀ a, g a = 0 := fun a => by
      have h1 : ∑ a, g a ^ 2 = 0 := by rw [← nm_sq, ← z]; norm_num
      exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (g a)).1 h1 a (mem_univ a))
    rw [← z]; unfold bf; simp [hz]
  have := pol (nm g) (nm f) pg pf
  have pp : 0 < nm g * nm f := mul_pos pg pf
  refine le_of_mul_le_mul_left ?_ pp
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **The bilinear form of a matrix with small row sums.** -/
lemma norm_bound {A : V → V → ℝ} (hs : ∀ a b, A a b = A b a) {s κ τ : ℝ} (hV : 0 < Fintype.card V)
    (hκ : ∀ a, |∑ b, (A a b - s)| ≤ κ) (hτ : ∀ g : V → ℝ, ∑ a, g a = 0 → ∑ a, g a ^ 2 ≤ 1 → |bf A g g| ≤ τ) (f g : V → ℝ) :
    |bf (fun a b => A a b - s) f g| ≤ (3 * κ + τ) * (nm f * nm g) := by
  set m : ℝ := (Fintype.card V : ℝ) with hm
  have m0 : 0 < m := by rw [hm]; exact_mod_cast hV
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.1 hV
  have κ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ a₀)
  have τ0 : 0 ≤ τ := (abs_nonneg _).trans (hτ (fun _ => 0) (by simp) (by simp))
  set M : V → V → ℝ := fun a b => A a b - s with hM
  have dec : ∀ f : V → ℝ, ∃ (α : ℝ) (f' : V → ℝ), f = (fun _ => α) + f' ∧ ∑ a, f' a = 0 ∧ |α| * Real.sqrt m ≤ nm f ∧ nm f' ≤ nm f := by
    intro f
    set α := (∑ a, f a) / m with hα
    have sα : ∑ a, f a = m * α := by rw [hα]; field_simp
    refine ⟨α, fun a => f a - α, by funext a; simp, ?_, ?_, ?_⟩
    · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sα]; ring
    all_goals have e : ∑ a, (f a - α) ^ 2 = nm f ^ 2 - m * α ^ 2 := by
                have : ∀ a, (f a - α) ^ 2 = f a ^ 2 - 2 * α * f a + α ^ 2 := fun a => by ring
                simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
                rw [nm_sq, sα]; ring
    · have h1 : 0 ≤ nm f ^ 2 - m * α ^ 2 := by rw [← e]; exact sum_nonneg fun _ _ => sq_nonneg _
      refine abs_le_of_sq_le_sq' ?_ (nm_nonneg f) |>.2
      rw [mul_pow, sq_abs, Real.sq_sqrt m0.le]; linarith
    · refine Real.sqrt_le_iff.2 ⟨nm_nonneg f, ?_⟩
      rw [e]; nlinarith [mul_nonneg m0.le (sq_nonneg α)]
  obtain ⟨α, f', ef, f0, a1, a2⟩ := dec f
  obtain ⟨β, g', eg, g0, b1, b2⟩ := dec g
  have F0 := nm_nonneg f
  have G0 := nm_nonneg g
  have ms : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt m0.le
  have rowT : ∀ h : V → ℝ, |∑ a, h a * ∑ b, M a b| ≤ κ * (Real.sqrt m * nm h) := by
    intro h
    have cs : ∑ a, |h a| ≤ Real.sqrt m * nm h := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ)) fun a => |h a|
      simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at this
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (nm_nonneg h)) |>.2
      rw [mul_pow, Real.sq_sqrt m0.le, nm_sq]; exact this
    calc _ ≤ ∑ a, |h a| * κ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hκ a) (abs_nonneg _))
      _ = κ * ∑ a, |h a| := by rw [← sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left cs κ0
  have symM : ∀ a b, M a b = M b a := fun a b => by simp only [hM]; rw [hs]
  have t1 : |bf M (fun _ => α) fun _ => β| ≤ κ * (nm f * nm g) := by
    have e : bf M (fun _ => α) (fun _ => β) = β * ∑ a, (fun _ => α) a * ∑ b, M a b := by
      unfold bf; rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [e, abs_mul]
    have n1 : nm (fun _ : V => α) = Real.sqrt m * |α| := by
      unfold nm; rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul m0.le, Real.sqrt_sq_eq_abs]
    have := rowT fun _ => α
    rw [n1] at this
    calc _ ≤ |β| * (κ * (Real.sqrt m * (Real.sqrt m * |α|))) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = κ * ((|α| * Real.sqrt m) * (|β| * Real.sqrt m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul a1 b1 (by positivity) F0) κ0
  have t2 : |bf M f' fun _ => β| ≤ κ * (nm f * nm g) := by
    have e : bf M f' (fun _ => β) = β * ∑ a, f' a * ∑ b, M a b := by
      unfold bf; rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [e, abs_mul]
    calc _ ≤ |β| * (κ * (Real.sqrt m * nm f')) := mul_le_mul_of_nonneg_left (rowT f') (abs_nonneg _)
      _ = κ * (nm f' * (|β| * Real.sqrt m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul a2 b1 (by positivity) F0) κ0
  have t3 : |bf M (fun _ => α) g'| ≤ κ * (nm f * nm g) := by
    have e : bf M (fun _ => α) g' = α * ∑ a, g' a * ∑ b, M a b := by
      unfold bf; rw [sum_comm, mul_sum]
      exact sum_congr rfl fun a _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun b _ => by rw [symM]; ring
    rw [e, abs_mul]
    calc _ ≤ |α| * (κ * (Real.sqrt m * nm g')) := mul_le_mul_of_nonneg_left (rowT g') (abs_nonneg _)
      _ = κ * ((|α| * Real.sqrt m) * nm g') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul a1 b2 (nm_nonneg _) F0) κ0
  have t4 : |bf M f' g'| ≤ τ * (nm f * nm g) := by
    have e : bf M f' g' = bf A f' g' := by
      have : bf M f' g' = bf A f' g' - s * ((∑ a, f' a) * ∑ b, g' b) := by
        unfold bf; rw [sum_mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun b _ => by simp only [hM]; ring
      rw [this, f0]; ring
    rw [e]
    exact (polar hs hτ f0 g0).trans (mul_le_mul_of_nonneg_left (mul_le_mul a2 b2 (nm_nonneg _) F0) τ0)
  have split : bf M f g = bf M (fun _ => α) (fun _ => β) + bf M (fun _ => α) g' + (bf M f' (fun _ => β) + bf M f' g') := by
    conv_lhs => rw [ef, eg]
    rw [bf_add_left, bf_add_right, bf_add_right]
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith

end Norm

end
end CircularSchedules.Spec
