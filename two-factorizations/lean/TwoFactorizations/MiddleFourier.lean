module

public import TwoFactorizations.Steps

/-!
# The number of regular graphs of any degree as an integral

Adapted from `MiddleDegree/Fourier.lean` of the library `OneFactorizations` to `N` vertices and degree `r`. With
`s = (N - 1)/2 - r` the integrand is `Pc θ e^{i s Σθ}`. In the library `OneFactorizations`, `N = 2n`, `r = n` and
`s = -1/2`; here `N = 2n + 1` and `s = n - r` is `0` or `1`.
-/

@[expose] public section

namespace TwoFactorizations.Middle

open Finset MeasureTheory Real Complex
open OneFactorizations (regs)
open OneFactorizations.MiddleDegree
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The integrand, with the shift `s`. -/
def Fs (s : ℝ) (θ : Fin N → ℝ) : ℂ := (Pc θ : ℂ) * cexp (I * s * Sm θ)

lemma continuous_Fs (s : ℝ) : Continuous (Fs (N := N) s) := by
  have := continuous_Pc (N := N)
  have := continuous_Sm (N := N)
  unfold Fs; fun_prop

lemma norm_Fs (s : ℝ) (θ : Fin N → ℝ) : ‖Fs s θ‖ = |Pc θ| := by
  unfold Fs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have : (I * (s : ℂ) * (Sm θ : ℂ)).re = 0 := by simp
  rw [this, Real.exp_zero, mul_one]

lemma deg_pairs (j : Fin N) : deg (pairs N) j + 1 = N := by
  have h1 : ((pairs N).filter fun p => p.1 = j) = (Ioi j).image fun k => (j, k) := by
    ext ⟨a, b⟩
    simp only [pairs, mem_filter, mem_univ, true_and, mem_image, mem_Ioi, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl, rfl⟩
    · rintro ⟨k, h, rfl, rfl⟩; exact ⟨h, rfl⟩
  have h2 : ((pairs N).filter fun p => p.2 = j) = (Iio j).image fun k => (k, j) := by
    ext ⟨a, b⟩
    simp only [pairs, mem_filter, mem_univ, true_and, mem_image, mem_Iio, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨a, h, rfl, rfl⟩
    · rintro ⟨k, h, rfl, rfl⟩; exact ⟨h, rfl⟩
  unfold deg
  rw [h1, h2, card_image_of_injective, card_image_of_injective, Fin.card_Ioi, Fin.card_Iio]
  · have := j.isLt; omega
  · intro a b h; exact (Prod.mk.inj h).1
  · intro a b h; exact (Prod.mk.inj h).2

/-- The generating function on the torus. -/
lemma sum_powerset_exp (r : ℕ) (θ : Fin N → ℝ) :
    (∑ E ∈ (pairs N).powerset, ∏ j, cexp ((((deg E j : ℤ) - r : ℤ) : ℂ) * I * θ j)) =
      (2 : ℂ) ^ (N.choose 2) * Fs (((N : ℝ) - 1) / 2 - r) θ := by
  have h1 : ∀ E : Finset (Fin N × Fin N),
      ∏ j, cexp ((((deg E j : ℤ) - r : ℤ) : ℂ) * I * θ j) =
        (∏ p ∈ E, cexp (I * ((θ p.1 + θ p.2 : ℝ) : ℂ))) * cexp (-(r : ℂ) * I * Sm θ) := by
    intro E
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have h := congrArg (fun t : ℝ => (t : ℂ)) (sum_ends E θ)
    push_cast at h
    have e1 : ∑ p ∈ E, I * ((θ p.1 + θ p.2 : ℝ) : ℂ) = I * ∑ j, (deg E j : ℂ) * θ j := by
      rw [← h, mul_sum]; push_cast; rfl
    rw [e1]
    unfold Sm
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [← sum_mul, ← prod_one_add]
  have h2 : ∀ u : ℝ, 1 + cexp (I * u) = 2 * (Real.cos (u / 2) : ℂ) * cexp (I * (u / 2 : ℝ)) := by
    intro u
    rw [Complex.ofReal_cos, Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rw [show (u : ℂ) / 2 * I + I * (u / 2) = I * u by ring,
      show -((u : ℂ) / 2) * I + I * (u / 2) = 0 by ring, Complex.exp_zero, add_comm]
  simp only [h2]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_pairs, ← Complex.exp_sum]
  unfold Fs Pc
  push_cast
  rw [mul_assoc, mul_assoc, ← Complex.exp_add]
  congr 3
  have h := congrArg (fun t : ℝ => (t : ℂ)) (sum_ends (pairs N) θ)
  push_cast at h
  have e2 : ∑ p ∈ pairs N, I * (((θ p.1 : ℂ) + θ p.2) / 2) =
      I / 2 * ∑ p ∈ pairs N, ((θ p.1 : ℂ) + θ p.2) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have e3 : ∑ j, (deg (pairs N) j : ℂ) * θ j = ((N : ℂ) - 1) * (Sm θ : ℂ) := by
    unfold Sm
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := congrArg (fun t : ℕ => (t : ℂ)) (deg_pairs j)
    push_cast at this
    rw [← this]; ring
  rw [e2, h, e3]
  ring

/-- **The integral representation**, for `N` vertices and degree `r`. -/
theorem card_regs_integral (N r : ℕ) :
    ((regs N r).card : ℂ) * (2 * π : ℂ) ^ N =
      (2 : ℂ) ^ (N.choose 2) * ∫ θ in box N, Fs (((N : ℝ) - 1) / 2 - r) θ := by
  rw [← integral_const_mul]
  simp only [← sum_powerset_exp]
  rw [integral_finsetSum]
  · have h : ∀ E : Finset (Fin N × Fin N),
        ∫ θ in box N, ∏ j, cexp ((((deg E j : ℤ) - r : ℤ) : ℂ) * I * θ j) =
          if ∀ j, deg E j = r then (2 * π : ℂ) ^ N else 0 := by
      intro E
      rw [volume_box_restrict, integral_fintype_prod_eq_prod
        (f := fun j (x : ℝ) => cexp ((((deg E j : ℤ) - r : ℤ) : ℂ) * I * x))]
      simp only [integral_char]
      split_ifs with h
      · rw [prod_congr rfl (g := fun _ => (2 * π : ℂ)) (fun j _ => by
            rw [ite_eq_left_iff.2 fun c => absurd (by rw [h j]; simp) c]),
          prod_const, card_univ, Fintype.card_fin]
      · push Not at h
        obtain ⟨j, hj⟩ := h
        exact prod_eq_zero (mem_univ j) (if_neg (by omega))
    simp only [h]
    rw [← sum_filter, sum_const, ← card_regs_eq, nsmul_eq_mul]
  · intro E _
    exact integrable_box (by fun_prop)

/-- Shifting every angle by an odd multiple of `π` does not change the integrand when `N r` is even. -/
lemma Fs_shift {r : ℕ} (hr : Even (N * r)) (θ : Fin N → ℝ) (m : Fin N → ℤ) (hm : ∀ j, Odd (m j)) :
    Fs (((N : ℝ) - 1) / 2 - r) (fun j => θ j + m j * π) = Fs (((N : ℝ) - 1) / 2 - r) θ := by
  have h2 : (2 : ℂ) ^ (N.choose 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine mul_left_cancel₀ h2 ?_
  rw [← sum_powerset_exp, ← sum_powerset_exp]
  refine sum_congr rfl fun E _ => ?_
  have hk : Even (∑ j, ((deg E j : ℤ) - r) * m j) := by
    have e : ∑ j, ((deg E j : ℤ) - r) * m j =
        (∑ j, ((deg E j : ℤ) - r) * (m j - 1)) + ∑ j, ((deg E j : ℤ) - r) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine Even.add ?_ ?_
    · refine Finset.even_sum _ fun j _ => ?_
      exact Even.mul_left ((hm j).sub_odd odd_one) _
    · have h1 : ∑ j, deg E j = 2 * E.card := by
        have h := sum_ends E (fun _ => (1 : ℝ))
        simp only [mul_one, sum_const, nsmul_eq_mul] at h
        have : ((∑ j, deg E j : ℕ) : ℝ) = ((2 * E.card : ℕ) : ℝ) := by
          push_cast; rw [← h]; ring
        exact_mod_cast this
      have h3 : ∑ j, ((deg E j : ℤ) - r) = 2 * (E.card : ℤ) - ((N * r : ℕ) : ℤ) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Nat.cast_sum, h1]
        push_cast; ring
      rw [h3]
      exact (even_two_mul _).sub ((Int.even_coe_nat _).2 hr)
  obtain ⟨k, hk⟩ := hk
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  have e : ∑ j, (((deg E j : ℤ) - r : ℤ) : ℂ) * Complex.I * ((θ j + m j * π : ℝ) : ℂ) =
      (∑ j, (((deg E j : ℤ) - r : ℤ) : ℂ) * Complex.I * (θ j : ℂ)) +
        (k : ℂ) * (2 * π * Complex.I) := by
    have h := congrArg (fun t : ℤ => (t : ℂ)) hk
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_add] at h
    rw [show (k : ℂ) * (2 * π * Complex.I) = ((k : ℂ) + k) * (π * Complex.I) by ring, ← h,
      sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma Fs_tau {r : ℕ} (hr : Even (N * r)) (θ : Fin N → ℝ) :
    Fs (((N : ℝ) - 1) / 2 - r) (tau θ) = Fs (((N : ℝ) - 1) / 2 - r) θ := by
  have e : tau θ = fun j => θ j + ((if θ j ≤ 0 then 1 else -1 : ℤ) : ℝ) * π := by
    funext j
    unfold tau sh
    split_ifs
    · push_cast; ring
    · push_cast; ring
  rw [e]
  exact Fs_shift hr θ _ fun j => by
    split_ifs
    · exact odd_one
    · exact odd_one.neg

end

end TwoFactorizations.Middle
