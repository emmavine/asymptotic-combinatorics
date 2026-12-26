module

public import Schedules.Lemma11B

/-!
# Lemma 11 (a): the conditional mean `B^A`
-/

@[expose] public section


namespace Schedules

open Finset Equiv Filter Matrix

variable {N t : ℕ}

/-! ## The conditional mean -/

/-- `B^A_t`, counted as ordered pairs. -/
noncomputable def Bst (A : Finset ℕ) (h : List (Perm (Fin N))) : ℝ :=
  ∑ i ∈ At A h, ex (hostGraph h) (fun σ => (Yst (rnd h i) σ : ℝ))

/-- The deterministic centring `b^A_t`. -/
noncomputable def bst (N : ℕ) (A : Finset ℕ) (t : ℕ) : ℝ :=
  (aA A t * N * ((N : ℝ) - 2 * t) + (qKern N).E t (Vst A) []) * (1 + 2 * ((t : ℝ) / N) / ((N : ℝ) - 1 - t)) /
      ((N : ℝ) - 1 - t) ^ 2 -
    2 * (aA A t * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2) + muT N A t) / ((N : ℝ) - 1 - t) ^ 3

set_option maxHeartbeats 1600000 in
/-- Value of `b^A_t`. -/
theorem abs_bst_sub (A : Finset ℕ) (s : Sizes N t) (hev : Even N) :
    |bst N A t - aA A t * (1 + 2 / N)| ≤ 1000000 * (aA A t * ((t : ℝ) + 1)) / (N : ℝ) ^ 2 := by
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast s.large
  have htN : 1000 * (t : ℝ) ≤ N := by exact_mod_cast s.small
  have hN0 : (0 : ℝ) < N := by linarith
  have N0 : 0 < N := by have := s.large; omega
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have a0 := (aA_bounds A t).1
  have EV := abs_E_Vst A s hev
  obtain ⟨m0, m1⟩ := muT_bounds (t := t) A N0
  unfold bst
  set a := aA A t with ha
  set j := (N : ℝ) - 1 - t with hj
  have j0 : 0 < j := by rw [hj]; linarith
  have jN : 998 / 1000 * (N : ℝ) ≤ j := by rw [hj]; linarith
  set q := (t : ℝ) / N with hq
  have q0 : 0 ≤ q := div_nonneg t0 hN0.le
  have q1 : q ≤ 1 / 1000 := by rw [hq, div_le_div_iff₀ hN0 (by norm_num)]; linarith
  set f := 1 + 2 * q / j with hf
  have f0 : 0 ≤ f := by
    have : 0 ≤ 2 * q / j := div_nonneg (by linarith) j0.le
    rw [hf]; linarith
  have f2 : f ≤ 2 := by
    have : 2 * q / j ≤ 1 := by rw [div_le_one j0]; linarith
    rw [hf]; linarith
  set E := (qKern N).E t (Vst A) [] - a * (t : ℝ) ^ 2 with hE
  set w := a * ((t : ℝ) + 1) with hw
  have w0 : 0 ≤ w := mul_nonneg a0 (by linarith)
  have j2 : 99 / 100 * (N : ℝ) ^ 2 ≤ j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 2
    nlinarith [sq_nonneg (N : ℝ)]
  have j3 : 99 / 100 * (N : ℝ) ^ 3 ≤ j ^ 3 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 998 / 1000 * N) jN 3
    have z : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith
  -- main term
  have main : |a * ((N - t : ℝ)) ^ 2 * f / j ^ 2 - a * (1 + 2 / N)| ≤ 20 * w / (N : ℝ) ^ 2 := by
    have eN : (N : ℝ) - t = j + 1 := by rw [hj]; ring
    have id : a * ((N - t : ℝ)) ^ 2 * f / j ^ 2 - a * (1 + 2 / N) =
        a * ((2 / j - 2 / N) + 1 / j ^ 2 + 2 * q / j * (1 + 1 / j) ^ 2) := by
      rw [eN, hf]; field_simp; ring
    have d1 : 2 / j - 2 / (N : ℝ) = 2 * ((t : ℝ) + 1) / (j * N) := by
      have : (N : ℝ) = j + 1 + t := by rw [hj]; ring
      field_simp
      rw [this]; ring
    have b1 : 2 * ((t : ℝ) + 1) / (j * N) ≤ 3 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos j0 hN0) (pow_pos hN0 2)]
      have := mul_le_mul_of_nonneg_left (show 2 * (N : ℝ) ≤ 3 * j by linarith)
        (show 0 ≤ ((t : ℝ) + 1) * N by positivity)
      nlinarith
    have b2 : 1 / j ^ 2 ≤ 2 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos j0 2) (pow_pos hN0 2)]
      have := mul_le_mul_of_nonneg_left j2 (show 0 ≤ 2 * ((t : ℝ) + 1) by linarith)
      have z : 0 ≤ (t : ℝ) * (N : ℝ) ^ 2 := by positivity
      nlinarith
    have b3 : 2 * q / j * (1 + 1 / j) ^ 2 ≤ 3 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
      have s1 : 2 * q / j ≤ 201 / 100 * t / (N : ℝ) ^ 2 := by
        have e : 2 * q / j = 2 * t / (N * j) := by rw [hq]; field_simp
        rw [e, div_le_div_iff₀ (mul_pos hN0 j0) (pow_pos hN0 2)]
        have := mul_le_mul_of_nonneg_left (show 200 * (N : ℝ) ≤ 201 * j by linarith)
          (show 0 ≤ (t : ℝ) * N by positivity)
        nlinarith
      have s2 : (1 + 1 / j) ^ 2 ≤ 101 / 100 := by
        have : 1 / j ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ j0 (by norm_num)]; linarith
        have z : 0 ≤ 1 / j := div_nonneg (by norm_num) j0.le
        have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + 1 / j) (show 1 + 1 / j ≤ 1 + 1 / 1000 by linarith) 2
        exact this.trans (by norm_num)
      refine (mul_le_mul s1 s2 (sq_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have nn : 0 ≤ (2 / j - 2 / (N : ℝ)) + 1 / j ^ 2 + 2 * q / j * (1 + 1 / j) ^ 2 := by
      rw [d1]
      have a1 : 0 ≤ 2 * ((t : ℝ) + 1) / (j * N) := div_nonneg (by linarith) (mul_nonneg j0.le hN0.le)
      have a2 : 0 ≤ 1 / j ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      have a3 : 0 ≤ 2 * q / j * (1 + 1 / j) ^ 2 := mul_nonneg (div_nonneg (by linarith) j0.le) (sq_nonneg _)
      linarith
    rw [id, abs_mul, abs_of_nonneg a0, abs_of_nonneg nn, d1]
    have tot : 2 * ((t : ℝ) + 1) / (j * N) + 1 / j ^ 2 + 2 * q / j * (1 + 1 / j) ^ 2 ≤
        20 * ((t : ℝ) + 1) / (N : ℝ) ^ 2 := by
      refine (add_le_add (add_le_add b1 b2) b3).trans ?_
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left tot a0).trans (le_of_eq ?_)
    rw [hw]; ring
  have second : |E * f / j ^ 2| ≤ 500000 * w / (N : ℝ) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg f0, abs_of_pos (pow_pos j0 2),
      div_le_div_iff₀ (pow_pos j0 2) (pow_pos hN0 2)]
    have m := mul_le_mul EV f2 f0 (by positivity)
    have m' := mul_le_mul_of_nonneg_right m (sq_nonneg (N : ℝ))
    have t' := mul_le_mul_of_nonneg_left j2 (show 0 ≤ 500000 * w by positivity)
    have z : 0 ≤ w * (N : ℝ) ^ 2 := by positivity
    nlinarith
  have third : |2 * (a * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2) + muT N A t) / j ^ 3| ≤
      10 * w / (N : ℝ) ^ 2 := by
    have inner : |a * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2) + muT N A t| ≤ 2 * (w * N) := by
      have c : |(N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2| ≤ 3 / 2 * (N * ((t : ℝ) + 1)) := by
        have s1 := mul_le_mul_of_nonneg_left htN t0
        have z : 0 ≤ (N : ℝ) * t := by positivity
        rw [abs_le]; constructor <;> nlinarith
      have mu : muT N A t ≤ w * N / 1000000 := by
        refine m1.trans ?_
        rw [div_le_iff₀ hN0]
        have p := pow_le_pow_left₀ t0 (show (t : ℝ) ≤ N / 1000 by linarith) 2
        have m := mul_le_mul (show (t : ℝ) ≤ t + 1 by linarith) p (sq_nonneg _) (by linarith)
        have := mul_le_mul_of_nonneg_left m a0
        have e1 : a * (t : ℝ) ^ 3 = a * ((t : ℝ) * (t : ℝ) ^ 2) := by ring
        have e2 : a * (((t : ℝ) + 1) * ((N : ℝ) / 1000) ^ 2) = w * N / 1000000 * N := by rw [hw]; ring
        linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg a0, abs_of_nonneg m0]
      have := mul_le_mul_of_nonneg_left c a0
      have e : a * (3 / 2 * ((N : ℝ) * ((t : ℝ) + 1))) = 3 / 2 * (w * N) := by rw [hw]; ring
      have z : 0 ≤ w * N := by positivity
      linarith
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (pow_pos j0 3),
      div_le_div_iff₀ (pow_pos j0 3) (pow_pos hN0 2)]
    have m := mul_le_mul_of_nonneg_right inner (sq_nonneg (N : ℝ))
    have t' := mul_le_mul_of_nonneg_left j3 (show 0 ≤ 10 * w by positivity)
    have z : 0 ≤ w * (N : ℝ) ^ 3 := by positivity
    nlinarith
  have id : (a * N * ((N : ℝ) - 2 * t) + (qKern N).E t (Vst A) []) * f / j ^ 2 -
      2 * (a * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2) + muT N A t) / j ^ 3 - a * (1 + 2 / N) =
      (a * ((N - t : ℝ)) ^ 2 * f / j ^ 2 - a * (1 + 2 / N)) + E * f / j ^ 2 -
        2 * (a * ((N : ℝ) * ((t : ℝ) - 1) - 2 * (t : ℝ) ^ 2) + muT N A t) / j ^ 3 := by
    rw [hE]; ring
  rw [id]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add main second)) third).trans ?_)
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end Schedules
