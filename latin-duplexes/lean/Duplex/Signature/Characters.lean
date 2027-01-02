module

public import Duplex.Dense.Basic

@[expose] public section

/-!
# Additive maps to the circle on a finite group

The points of a finite group where `k` additive maps to the circle are close to `k` given angles are few, if the combinations of these
maps with coefficients less than `q` are different from zero: their number is at most `4 / q ^ k` times the order of the group.
The second part of the file contains the finiteness of the group of all additive maps, and the separation of the points.
-/

namespace Duplex.Signature
open Finset Duplex.Dense

noncomputable section

/-- The complex number of modulus one with a given angle. -/
def wave (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : Circle)

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_add (s t : UnitAddCircle) : wave (s + t) = wave s * wave t := by simp [wave, AddCircle.toCircle_add]

theorem wave_neg (t : UnitAddCircle) : wave (-t) = starRingEnd ℂ (wave t) := by
  rw [wave, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, wave]

theorem wave_sub (s t : UnitAddCircle) : wave (s - t) = wave s * starRingEnd ℂ (wave t) := by
  rw [sub_eq_add_neg, wave_add, wave_neg]

theorem wave_eq_one {t : UnitAddCircle} (h : wave t = 1) : t = 0 := by
  refine AddCircle.injective_toCircle one_ne_zero (Circle.ext ?_)
  rw [AddCircle.toCircle_zero, Circle.coe_one]
  exact h

theorem wave_re {t : UnitAddCircle} (h : ‖t‖ ≤ 1 / 6) : 1 / 2 ≤ (wave t).re := by
  obtain ⟨x, rfl, hx⟩ := exists_rep t
  rw [← hx] at h
  have h1 : (wave (x : UnitAddCircle)).re = Real.cos (2 * Real.pi * x) := by
    rw [wave, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [h1, ← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * x)]
  have h2 : |2 * Real.pi * x| = 2 * Real.pi * |x| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [h2]
  nlinarith [Real.pi_pos]

variable {A : Type} [AddCommGroup A]

/-- An additive map to the circle, as a complex character. -/
def toChar (f : A →+ UnitAddCircle) : AddChar A ℂ where
  toFun x := wave (f x)
  map_zero_eq_one' := by rw [map_zero, wave_zero]
  map_add_eq_mul' x y := by rw [map_add, wave_add]

theorem toChar_apply (f : A →+ UnitAddCircle) (x : A) : toChar f x = wave (f x) := rfl

theorem sum_wave [Fintype A] {f : A →+ UnitAddCircle} {x₀ : A} (h : f x₀ ≠ 0) : ∑ x, wave (f x) = 0 := by
  refine (AddChar.sum_eq_zero_iff_ne_zero (ψ := toChar f)).mpr fun h0 => h (wave_eq_one ?_)
  rw [← toChar_apply, h0]
  rfl

/-- **Few points have all their angles close to given ones.** -/
theorem card_near [Fintype A] {k q : ℕ} (Ψ : Fin k → A →+ UnitAddCircle)
    (hsep : ∀ c : Fin k → ℤ, (∀ l, |c l| < q) → (∀ x, ∑ l, c l • Ψ l x = 0) → c = 0) (u : Fin k → UnitAddCircle) {r : ℝ}
    (hr : k * (q * r) ≤ 1 / 6) (hr0 : 0 ≤ r) (S : Finset A) (hS : ∀ x ∈ S, ∀ l, ‖Ψ l x - u l‖ ≤ r) :
    (#S : ℝ) * q ^ k ≤ 4 * Fintype.card A := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 : (#S : ℝ) ≤ Fintype.card A := by exact_mod_cast card_le_univ S
      have h2 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
      simp only [pow_zero, mul_one]
      linarith
    · rw [Nat.cast_zero, zero_pow hk.ne', mul_zero]
      positivity
  let I := Fin k → Fin q
  have hI : (Fintype.card I : ℝ) = q ^ k := by simp [I]
  have hq' : (0 : ℝ) < q ^ k := by positivity
  let e (h : I) (x : A) : UnitAddCircle := ∑ l, ((h l : ℕ) : ℤ) • (Ψ l x - u l)
  let T (x : A) : ℂ := ∑ h, wave (e h x)
  have h1 (h h' : I) : ∑ x, wave (e h x - e h' x) = if h = h' then (Fintype.card A : ℂ) else 0 := by
    split_ifs with hh
    · subst hh
      simp [wave_zero]
    let c (l : Fin k) : ℤ := ((h l : ℕ) : ℤ) - ((h' l : ℕ) : ℤ)
    let f : A →+ UnitAddCircle := ∑ l, c l • Ψ l
    have hf (x : A) : f x = ∑ l, c l • Ψ l x := by simp [f, AddMonoidHom.finsetSum_apply]
    have h2 (x : A) : e h x - e h' x = f x + -∑ l, c l • u l := by
      simp only [e, hf, c, sub_smul, smul_sub, sum_sub_distrib]
      abel
    have h3 : ∃ x₀, f x₀ ≠ 0 := by
      by_contra! h0
      refine hh (funext fun l => Fin.ext ?_)
      have h4 := congrFun (hsep c (fun l => ?_) fun x => by rw [← hf, h0 x]) l
      · have h5 : ((h l : ℕ) : ℤ) - ((h' l : ℕ) : ℤ) = 0 := h4
        omega
      · have h5 := (h l).2
        have h6 := (h' l).2
        rw [abs_lt]
        simp only [c]
        omega
    obtain ⟨x₀, h3⟩ := h3
    simp only [h2, wave_add]
    rw [← sum_mul, sum_wave h3, zero_mul]
  have h2 : ∑ x, ‖T x‖ ^ 2 = Fintype.card A * q ^ k := by
    have h3 : ((∑ x, ‖T x‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card A * q ^ k : ℝ) : ℂ) := by
      have h4 (x : A) : ((‖T x‖ ^ 2 : ℝ) : ℂ) = ∑ h, ∑ h', wave (e h x - e h' x) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
        exact sum_congr rfl fun h _ => sum_congr rfl fun h' _ => (wave_sub _ _).symm
      rw [Complex.ofReal_sum, sum_congr rfl fun x _ => h4 x, sum_comm]
      simp only [sum_comm (s := (univ : Finset A)), h1, sum_ite_eq, mem_univ, if_true]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      push_cast
      congr 1
      exact_mod_cast hI
    exact_mod_cast h3
  have h3 : ∀ x ∈ S, (q : ℝ) ^ k / 2 ≤ ‖T x‖ := fun x hx => by
    have h4 (h : I) : 1 / 2 ≤ (wave (e h x)).re := by
      refine wave_re ((norm_sum_le _ _).trans (le_trans ?_ hr))
      calc _ ≤ ∑ _l : Fin k, q * r := sum_le_sum fun l _ => by
            refine (norm_zsmul_le _ _).trans (mul_le_mul ?_ (hS x hx l) (norm_nonneg _) (Nat.cast_nonneg _))
            rw [Int.norm_natCast]
            exact_mod_cast (h l).2.le
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h5 : (q : ℝ) ^ k / 2 ≤ (T x).re := by
      rw [Complex.re_sum]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun h _ => h4 h)
      rw [sum_const, card_univ, nsmul_eq_mul, hI]
      ring
    exact h5.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h4 : (#S : ℝ) * (q ^ k / 2) ^ 2 ≤ Fintype.card A * q ^ k := by
    rw [← h2, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (h3 x hx) 2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
  refine le_of_mul_le_mul_right ?_ hq'
  calc _ = 4 * (#S * (q ^ k / 2 : ℝ) ^ 2) := by ring
    _ ≤ _ := by linarith

/-! ## All the additive maps -/

theorem toChar_injective : Function.Injective (toChar (A := A)) := fun f f' h => by
  ext x
  have h1 := DFunLike.congr_fun h x
  rw [toChar_apply, toChar_apply] at h1
  rw [← sub_eq_zero]
  refine wave_eq_one ?_
  rw [wave_sub, h1, Complex.mul_conj', wave, Circle.norm_coe]
  simp

instance [Finite A] : Finite (A →+ UnitAddCircle) := by
  have := Fintype.ofFinite A
  exact Finite.of_injective _ (toChar_injective (A := A))

theorem card_dual [Finite A] : Nat.card (A →+ UnitAddCircle) ≤ Nat.card A := by
  have := Fintype.ofFinite A
  refine (Nat.card_le_card_of_injective _ (toChar_injective (A := A))).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- The additive maps separate the points. -/
theorem eq_zero_of_dual [Finite A] {a : A} (h : ∀ f : A →+ UnitAddCircle, f a = 0) : a = 0 := by
  by_contra h0
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr h0
  let ψ' := AddChar.circleEquivComplex.symm ψ
  have h1 : ((ψ' a : Circle) : ℂ) = ψ a := rfl
  let φ := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have hφ (t : UnitAddCircle) : φ t = AddCircle.toCircle t := AddCircle.homeomorphCircle_apply one_ne_zero t
  let f : A →+ UnitAddCircle := AddMonoidHom.mk' (fun x => φ.symm (ψ' x)) fun x y => by
    refine φ.injective ?_
    rw [hφ (_ + _), AddCircle.toCircle_add, ← hφ, ← hφ]
    simp only [Homeomorph.apply_symm_apply]
    exact ψ'.map_add_eq_mul x y
  have h2 : φ.symm (ψ' a) = 0 := h f
  have h3 := congrArg φ h2
  rw [Homeomorph.apply_symm_apply, hφ, AddCircle.toCircle_zero] at h3
  refine hψ ?_
  rw [← h1, h3, Circle.coe_one]

end

end Duplex.Signature
