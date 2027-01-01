module

public import DesignCount.Thresholds
public import DesignCount.Skeleton

@[expose] public section

/-!
# The existence of designs

For every exponent `P` the integral is the product of the number of peaks, the Gaussian mass and
the exponential of the constant of the normal form, up to a relative error `n^(-P)`
(`integral_normal`). In particular it does not vanish, so that designs exist.
-/

namespace DesignCount

open Filter Topology MeasureTheory

noncomputable section

variable {t q n lam : ℕ}

/-- The scale `(v d)^(-1/2)`. -/
def scaleOf (t q n lam : ℕ) : ℝ := (Real.sqrt (variance t q n lam * topIndex t q n))⁻¹

theorem variance_mul (hl : 0 < lam) (hl' : lam < topIndex t q n) :
    variance t q n lam * topIndex t q n = lam * (topIndex t q n - lam) / topIndex t q n := by
  have hd : (topIndex t q n : ℝ) ≠ 0 := by exact_mod_cast (hl.trans hl').ne'
  rw [variance, density]; field_simp

/-- The variance parameter is comparable with the distance of the index to both ends. -/
theorem variance_lower {m : ℝ} (hl : 0 < lam) (hl' : lam < topIndex t q n) (h₀ : m ≤ lam)
    (h₁ : m ≤ (topIndex t q n : ℝ) - lam) : m / 2 ≤ variance t q n lam * topIndex t q n := by
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast hl.trans hl'
  have hlR : (0 : ℝ) < lam := by exact_mod_cast hl
  have hlR' : (0 : ℝ) < (topIndex t q n : ℝ) - lam := sub_pos.mpr (by exact_mod_cast hl')
  rw [variance_mul hl hl', div_le_div_iff₀ two_pos hd]
  rcases le_total (lam : ℝ) ((topIndex t q n : ℝ) - lam) with h | h <;> nlinarith

theorem scaleOf_facts {α : ℝ} (htq : t < q) (hn : 1 ≤ n) (hl : 0 < lam) (hl' : lam < topIndex t q n)
    (h₀ : (n : ℝ) ^ α ≤ lam) (h₁ : (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam) :
    0 < scaleOf t q n lam ∧ scaleOf t q n lam ^ 2 ≤ 2 * (n : ℝ) ^ (-α) ∧
      (scaleOf t q n lam ^ 2)⁻¹ ≤ (n : ℝ) ^ q ∧
      scaleOf t q n lam ^ 2 * (variance t q n lam * topIndex t q n) = 1 := by
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast hl.trans hl'
  have hv := variance_pos hl hl'
  set g := variance t q n lam * topIndex t q n with hg
  have hg0 : 0 < g := mul_pos hv hd
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ α := by positivity
  have hsq : scaleOf t q n lam ^ 2 = g⁻¹ := by
    rw [scaleOf, inv_pow, Real.sq_sqrt hg0.le]
  have hlow := variance_lower hl hl' h₀ h₁
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hg0), ?_, ?_, ?_⟩
  · rw [hsq, Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ hg0]
    linarith
  · rw [hsq, inv_inv]
    calc g ≤ 1 * topIndex t q n := by
          refine mul_le_mul_of_nonneg_right ?_ hd.le
          have := var_le (density t q n lam)
          unfold variance; linarith
      _ ≤ (n : ℝ) ^ (q - t) := by rw [one_mul]; exact topIndex_le t q n
      _ ≤ (n : ℝ) ^ q := pow_le_pow_right₀ hn0 (Nat.sub_le _ _)
  · rw [hsq]; exact inv_mul_cancel₀ hg0.ne'

/-- The two expressions of the Gaussian mass. -/
theorem mass_eq (hP : (gramMat t q n (density t q n lam)).PosDef) :
    mass t q n (density t q n lam) = gaussMass t q n lam := by
  rw [mass, gauss_integral hP, gaussMass, gramMat, Matrix.det_smul, card_blocks]
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The density lies strictly between `0` and `1`. -/
theorem density_range (hl : 0 < lam) (hl' : lam < topIndex t q n) :
    0 < density t q n lam ∧ density t q n lam < 1 := by
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast hl.trans hl'
  refine ⟨div_pos (by exact_mod_cast hl) hd, ?_⟩
  rw [density, div_lt_one hd]
  exact_mod_cast hl'

/-- **The integral in terms of the constant of the normal form.** -/
theorem integral_normal (htq : t < q) {α β P : ℝ} (hβ : 0 < β) (hαβ : 16 * β ≤ α) (hP : 0 ≤ P) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        Scheme t q n k (density t q n lam) (scaleOf t q n lam) ((n : ℝ) ^ β) 0 ∧
        0 < gaussMass t q n lam ∧
        ‖(∫ x in period (Blocks t n), integrand t q n (density t q n lam) fun a => x a) -
            ((kernelSize t q n * gaussMass t q n lam : ℝ) : ℂ) *
              Complex.exp (logConst t q n k (density t q n lam) (scaleOf t q n lam))‖ ≤
          kernelSize t q n * gaussMass t q n lam *
            Real.exp (logConst t q n k (density t q n lam) (scaleOf t q n lam)).re *
              (n : ℝ) ^ (-P) := by
  obtain ⟨K, A, hK, hA, main⟩ := integral_estimate htq
  obtain ⟨K₁, hK₁, gap⟩ := gram_gap htq
  obtain ⟨C₀, hC₀, cut⟩ := exists_cutoff
  obtain ⟨k₀, hk₀, H⟩ := scales htq (C₀ := C₀) hβ hαβ hP hC₀.le hK (by linarith : (0 : ℝ) ≤ A)
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (H k hk)
  refine ⟨max n₀ 1, fun n hn lam hdiv h₀ h₁ => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hl, hl'⟩ := index_range hn1 h₀ h₁
  obtain ⟨hp₀, hp₁⟩ := density_range hl hl'
  obtain ⟨hz, hz2, hzq, hs⟩ := scaleOf_facts htq hn1 hl hl' h₀ h₁
  obtain ⟨S, hper, hg1, hrest, herr⟩ := hn₀ n ((le_max_left _ _).trans hn) _ _ hz hz2 hzq hp₀ hp₁ hs
  set z := scaleOf t q n lam
  set p := density t q n lam with hp
  have hρ := S.ρ_pos
  have hh : (0 : ℝ) < period' t q := by exact_mod_cast period'_pos htq
  obtain ⟨χ, c₁, c₂, c₃, c₄, c₅⟩ := cut (2 * Real.pi / period' t q) (z * (n : ℝ) ^ β / 8)
    (by positivity) (by positivity) (by
      rw [le_div_iff₀ hh]
      linarith [Real.pi_gt_three])
  have hP' : (gramMat t q n p).PosDef := by
    have hn2 : 2 * q ≤ n := by have := S.hn; omega
    exact gram_posDef (div_pos S.g_pos (by linarith)) (gap n hn2 p S.v_pos.le)
  have hm := mass_eq (lam := lam) hP'
  have hpos : 0 < gaussMass t q n lam := by rw [← hm]; exact gauss_pos hP'
  have key := main n k lam z ((n : ℝ) ^ β) C₀ χ S ⟨c₁, c₂, c₃, c₄, c₅⟩ hper hdiv hg1 hrest
  rw [hm] at key
  refine ⟨{ S with C_nonneg := le_rfl, tilt_le := ?_ }, hpos, ?_⟩
  · have h₁ := S.tilt_le
    by_cases h₂ : 0 ≤ tilt t q k z ((n : ℝ) ^ β)
    · nlinarith [mul_nonneg hC₀.le h₂]
    · linarith
  have hks : (0 : ℝ) ≤ kernelSize t q n :=
    Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  set C := logConst t q n k p z
  have e : ((kernelSize t q n * gaussMass t q n lam : ℝ) : ℂ) * Complex.exp C =
      kernelSize t q n * (Complex.exp C * gaussMass t q n lam) := by push_cast; ring
  rw [e]
  refine key.trans ?_
  calc _ = kernelSize t q n * gaussMass t q n lam * Real.exp C.re *
        relError t q n k p z ((n : ℝ) ^ β) K A := by ring
    _ ≤ _ := by gcongr

theorem kernelSize_pos (htq : t < q) : 0 < kernelSize t q n :=
  Finset.prod_pos fun i hi => pow_pos (by
    have := Finset.mem_range.mp hi
    exact_mod_cast Nat.choose_pos (by omega)) _

/-- **Designs exist for every admissible index which is at least a fixed power of `n`.** -/
theorem existence : ExistenceTheorem := by
  intro t q ht htq α hα hα'
  obtain ⟨k, hk, H⟩ := integral_normal htq (α := α) (β := α / 16) (P := 1) (by positivity)
    (by linarith) zero_le_one
  obtain ⟨n₀, H⟩ := H k le_rfl
  refine ⟨max n₀ (2 * q + 2), fun n hn lam hdiv h₀ h₁ => ?_⟩
  have hn2 : 2 * q + 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨-, hm, key⟩ := H n ((le_max_left _ _).trans hn) lam hdiv h₀ h₁
  obtain ⟨hl, hl'⟩ := index_range (by omega) h₀ h₁
  have hks := kernelSize_pos (n := n) htq
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hpos : count t q n lam ≠ 0 := by
    intro h
    rw [fourier htq.le (by omega) hl hl', h] at key
    simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, zero_sub, norm_neg,
      norm_mul, Complex.norm_exp, Complex.norm_real] at key
    rw [Real.norm_of_nonneg hks.le, Real.norm_of_nonneg hm.le, Real.rpow_neg_one] at key
    have hX : 0 < kernelSize t q n * gaussMass t q n lam * Real.exp
        (logConst t q n k (density t q n lam) (scaleOf t q n lam)).re := by positivity
    have h₂ : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hnR
    nlinarith
  obtain ⟨F⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hpos)
  exact ⟨F.1, F.2⟩

end

end DesignCount
