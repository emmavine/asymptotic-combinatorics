module

public import BlockLaws.High.Engine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# A frequent mark separated on the circle

The absolute sine of the half angle is subadditive and respects integer
multiples. No choice of a principal argument is needed.
-/

namespace BlockLaws.High

open Finset Real

noncomputable section

variable {n D i j m : ℕ} {u L δ : ℝ} {A : Array3 n D}

theorem half_loss (x : ℝ) : 1 - cos x = 2 * |sin (x/2)|^2 := by
  have hh := cos_two_mul_eq_one_sub (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  rw [sq_abs, hh]
  ring

theorem sub_loss (x y : ℝ) :
    1 - cos (x - y) ≤ 2 * ((1 - cos x) + (1 - cos y)) := by
  rw [half_loss, half_loss, half_loss]
  have h : |sin ((x - y)/2)| ≤ |sin (x/2)| + |sin (y/2)| := by
    rw [sub_div, sub_eq_add_neg]
    simpa only [sin_neg, abs_neg] using abs_sin_add_le (x/2) (-(y/2))
  nlinarith [sq_le_sq' (show -(|sin (x/2)| + |sin (y/2)|) ≤ |sin ((x-y)/2)| by
    exact le_trans (neg_nonpos.mpr (by positivity)) (abs_nonneg _)) h,
    sq_nonneg (|sin (x/2)| - |sin (y/2)|)]

theorem sin_nat_bound (k : ℕ) (x : ℝ) : |sin (k*x)| ≤ k * |sin x| := by
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    abs_sin_sum_le (univ : Finset (Fin k)) (fun _ => x)

theorem sin_int_bound (k : ℤ) (x : ℝ) : |sin (k*x)| ≤ |(k:ℝ)| * |sin x| := by
  cases k with
  | ofNat a =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.abs_cast] using sin_nat_bound a x
  | negSucc a =>
    rw [show Int.negSucc a = -((a+1 : ℕ):ℤ) by omega, Int.cast_neg, Int.cast_natCast,
      abs_neg, Nat.abs_cast,
      neg_mul, sin_neg, abs_neg]
    exact sin_nat_bound _ _

def markPhase (v : Mark D) (t : Fin D → ℝ) : ℝ := ∑ d, (v d : ℝ) * t d

theorem phase_combination (v : Fin m → Mark D) (c : Fin m → ℤ)
    (d : Fin D) (t : Fin D → ℝ)
    (he : ∀ e : Fin D, (∑ a, c a * v a e) = if d = e then 1 else 0) :
    ∑ a, (c a : ℝ) * (markPhase (v a) t / 2) = t d / 2 := by
  have he' (e : Fin D) :
      (∑ a, (c a : ℝ) * v a e) = if d = e then 1 else 0 := by
    exact_mod_cast he e
  simp only [← mul_div_assoc, div_eq_mul_inv, ← mul_assoc]
  rw [← sum_mul]
  simp only [markPhase, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, he']

theorem half_sin_lower {x : ℝ} (he : |x| = u) (hu : u ≤ π) :
    u / π ≤ |sin (x/2)| := by
  have hh : |x/2| = u/2 := by rw [abs_div, he, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs := mul_abs_le_abs_sin (x := x/2) (by rw [hh]; gcongr)
  rw [hh, show 2 / π * (u/2) = u / π by ring] at hs
  exact hs

theorem long_mark (hL : 1 ≤ L) (hu : 0 < u) (hπ : u ≤ π)
    (v : Fin m → Mark D) (c : Fin m → ℤ)
    (d : Fin D) (t : Fin D → ℝ)
    (hc : (∑ a, |(c a : ℝ)|) ≤ L)
    (he : ∀ e : Fin D, (∑ a, c a * v a e) = if d = e then 1 else 0)
    (ht : |t d| = u) :
    ∃ a : Fin m, u / (π*L) ≤ |sin (markPhase (v a) t / 2)| := by
  have hn : (univ : Finset (Fin m)).Nonempty := by
    by_contra hempty
    have hc' := he d
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, if_pos rfl] at hc'
    norm_num at hc'
  obtain ⟨a, _, ha⟩ := exists_max_image univ
    (fun s => |sin (markPhase (v s) t / 2)|) hn
  refine ⟨a, ?_⟩
  rw [show u / (π*L) = u / π / L by ring, div_le_iff₀ (by linarith : 0 < L), mul_comm]
  refine (half_sin_lower ht hπ).trans ?_
  rw [← phase_combination v c d t he]
  refine (abs_sin_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s, |(c s : ℝ)| * |sin (markPhase (v a) t / 2)| := by
      exact sum_le_sum fun s hs => (sin_int_bound _ _).trans
        (mul_le_mul_of_nonneg_left (ha s hs) (abs_nonneg _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- The reference colours give phase zero. The selected nonzero mark
separates the two selected non-reference colours modulo a full turn. -/
theorem separated_mark (hL : 1 ≤ L) (hu : 0 < u) (hπ : u ≤ π)
    (hG : Generates A L δ) {T : Pair D i j → ℝ} (hm : ∃ e, |T e| = u) :
    ∃ a : Fin i, ∃ b : Fin j, ∃ v : Mark D,
      v ≠ 0 ∧ δ * (n:ℝ)^2 ≤ occurrences A v ∧
        2 * gap L * u^2 ≤ 1 - cos (markPhase v (fun d => T (d,a,b))) := by
  obtain ⟨⟨d,a,b⟩,hd⟩ := hm
  obtain ⟨m,v,c,hv,hc,he⟩ := hG d
  let t (r : Fin D) := T (r,a,b)
  obtain ⟨s,hs⟩ := long_mark hL hu hπ v c d t hc he hd
  refine ⟨a,b,v s,?_,hv s,?_⟩
  · intro hz
    simp [hz,markPhase] at hs
    exact (not_lt.mpr hs) (by positivity)
  · change 2 * gap L * u^2 ≤ 1 - cos (markPhase (v s) t)
    rw [half_loss]
    have hsq := pow_le_pow_left₀ (by positivity) hs 2
    unfold gap
    rw [show 2 * (1 / (π * L)^2) * u^2 = 2 * (u / (π * L))^2 by ring]
    exact mul_le_mul_of_nonneg_left hsq (by norm_num)

end
end BlockLaws.High
