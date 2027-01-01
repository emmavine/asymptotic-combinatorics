module

public import DesignCount.Existence
public import DesignCount.Analytic

@[expose] public section

/-!
# The logarithm of the number of designs

The number of designs is the Gaussian factor times the exponential of the constant of the normal
form (`count_normal`). As the constant is even in the scale and vanishes at `0`, it is of second
order, and the logarithm of the count is known up to an explicit additive error (`coarse`).
-/

namespace DesignCount

open Filter Topology MeasureTheory

noncomputable section

variable {t q n lam : ℕ}

/-- **The number of designs in terms of the constant of the normal form.** -/
theorem count_normal (htq : t < q) {α β P : ℝ} (hβ : 0 < β) (hαβ : 16 * β ≤ α) (hP : 0 ≤ P) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ lam : ℕ, Divisible t q n lam →
      (n : ℝ) ^ α ≤ lam → (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam →
        0 < gaussFactor t q n lam ∧
        ‖((count t q n lam / gaussFactor t q n lam : ℝ) : ℂ) -
            Complex.exp (logConst t q n k (density t q n lam) (scaleOf t q n lam))‖ ≤
          Real.exp (logConst t q n k (density t q n lam) (scaleOf t q n lam)).re *
            (n : ℝ) ^ (-P) := by
  obtain ⟨k₀, hk₀, H⟩ := integral_normal htq hβ hαβ hP
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  obtain ⟨n₀, H⟩ := H k hk
  refine ⟨max n₀ (2 * q + 1), fun n hn lam hdiv h₀ h₁ => ?_⟩
  have hn2 : 2 * q + 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨-, hm, key⟩ := H n ((le_max_left _ _).trans hn) lam hdiv h₀ h₁
  obtain ⟨hl, hl'⟩ := index_range (by omega) h₀ h₁
  have hks := kernelSize_pos (n := n) htq
  have hg := gaussFactor_eq htq (by omega) hl hl'
  have hπ : (0 : ℝ) < (2 * Real.pi) ^ n.choose t := by positivity
  have he := Real.exp_pos (n.choose q * Real.binEntropy (density t q n lam))
  set X := kernelSize t q n * gaussMass t q n lam with hX
  have hX0 : 0 < X := mul_pos hks hm
  have hG : gaussFactor t q n lam = Real.exp (n.choose q * Real.binEntropy (density t q n lam)) *
      X / (2 * Real.pi) ^ n.choose t := by
    rw [← hg, mul_div_cancel_right₀ _ hπ.ne']
  have hG0 : 0 < gaussFactor t q n lam := by rw [hG]; positivity
  refine ⟨hG0, ?_⟩
  have hI : (2 * Real.pi) ^ n.choose t * count t q n lam *
      Real.exp (-(n.choose q * Real.binEntropy (density t q n lam))) =
      X * (count t q n lam / gaussFactor t q n lam) := by
    rw [hG, Real.exp_neg]; field_simp
  rw [fourier htq.le (by omega) hl hl', hI] at key
  set C := logConst t q n k (density t q n lam) (scaleOf t q n lam)
  set Q := (count t q n lam : ℝ) / gaussFactor t q n lam
  have e : ((X * Q : ℝ) : ℂ) - (X : ℂ) * Complex.exp C = (X : ℂ) * ((Q : ℂ) - Complex.exp C) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le, mul_assoc X (Real.exp C.re)] at key
  exact le_of_mul_le_mul_left key hX0

/-- A nonnegative number close to an exponential. -/
theorem log_close {Q η : ℝ} {C : ℂ} (hQ : 0 ≤ Q) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (h : ‖(Q : ℂ) - Complex.exp C‖ ≤ Real.exp C.re * η) :
    0 < Q ∧ |Real.log Q - C.re| ≤ 2 * η := by
  have he := Real.exp_pos C.re
  have h₁ := abs_norm_sub_norm_le (Q : ℂ) (Complex.exp C)
  rw [Complex.norm_real, Real.norm_of_nonneg hQ, Complex.norm_exp] at h₁
  have h₂ := abs_le.mp (h₁.trans h)
  have hQ0 : 0 < Q := by nlinarith
  refine ⟨hQ0, ?_⟩
  have hr : Real.log Q - C.re = Real.log (Q / Real.exp C.re) := by
    rw [Real.log_div hQ0.ne' he.ne', Real.log_exp]
  have hq : |Q / Real.exp C.re - 1| ≤ η := by
    have : Q / Real.exp C.re - 1 = (Q - Real.exp C.re) / Real.exp C.re := by field_simp
    rw [this, abs_div, abs_of_pos he, div_le_iff₀ he, abs_le]
    constructor <;> linarith
  have hq' := abs_le.mp hq
  have hq0 : 0 < Q / Real.exp C.re := by positivity
  rw [hr, abs_le]
  constructor
  · have h₃ := Real.one_sub_inv_le_log_of_pos hq0
    have h₄ : (Q / Real.exp C.re)⁻¹ ≤ 1 + 2 * η := by
      rw [inv_le_comm₀ hq0 (by linarith)]
      have : (1 + 2 * η)⁻¹ ≤ 1 - η := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    linarith
  · have h₃ := Real.log_le_sub_one_of_pos hq0
    linarith

/-- The smaller distance to the ends of the range. -/
def margin (t q n lam : ℕ) : ℝ := min (lam : ℝ) ((topIndex t q n : ℝ) - lam)

/-- The scale in terms of the margin. -/
theorem scale_margin {α : ℝ} (htq : t < q) (hn : 1 ≤ n)
    (h₀ : (n : ℝ) ^ α ≤ lam) (h₁ : (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam) :
    (n : ℝ) ^ α ≤ margin t q n lam ∧ margin t q n lam ≤ (n : ℝ) ^ q ∧
      0 < scaleOf t q n lam ∧ scaleOf t q n lam ^ 2 * margin t q n lam ≤ 2 := by
  obtain ⟨hl, hl'⟩ := index_range hn h₀ h₁
  obtain ⟨hz, -, -, hs⟩ := scaleOf_facts htq hn hl hl' h₀ h₁
  have hlow := variance_lower (m := margin t q n lam) hl hl' (min_le_left _ _) (min_le_right _ _)
  refine ⟨le_min h₀ h₁, ?_, hz, ?_⟩
  · refine (min_le_left _ _).trans ?_
    have h₂ : (lam : ℝ) ≤ topIndex t q n := by exact_mod_cast hl'.le
    exact h₂.trans ((topIndex_le t q n).trans
      (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.sub_le _ _)))
  · have := mul_le_mul_of_nonneg_left hlow (sq_nonneg (scaleOf t q n lam))
    linarith

/-- **The logarithm of the number of designs.** -/
theorem coarse : CoarseTheorem := by
  intro t q ht htq α hα hα' δ hδ
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  set β := α * ε / 32 with hβdef
  have hβ : 0 < β := by positivity
  have hαβ : 16 * β ≤ α := by rw [hβdef]; nlinarith
  obtain ⟨k, hk, H⟩ := count_normal htq hβ hαβ (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  obtain ⟨n₀, H⟩ := H k le_rfl
  obtain ⟨n₁, T⟩ := eventually_atTop.mp ((logConst_taylor htq hk hβ).and
    ((power_tendsto (show 0 < α / 2 by positivity)).eventually_ge_atTop 8))
  set b : ℝ := (q.choose t : ℝ) with hb
  refine ⟨8 * (b + 2) + 2, max (max n₀ n₁) (q + 2), fun n hn lam hdiv h₀ h₁ => ?_⟩
  have hn₀ : n₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₁ : n₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn2 : q + 2 ≤ n := (le_max_right _ _).trans hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  obtain ⟨T, h8⟩ := T n hn₁
  obtain ⟨hG, key⟩ := H n hn₀ lam hdiv h₀ h₁
  obtain ⟨m₁, m₂, hz, m₃⟩ := scale_margin htq (by omega) h₀ h₁
  obtain ⟨hl, hl'⟩ := index_range (by omega) h₀ h₁
  obtain ⟨hp₀, hp₁⟩ := density_range hl hl'
  set z := scaleOf t q n lam
  set μ := margin t q n lam with hμ
  have hnα : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα.le
  have hμ1 : 1 ≤ μ := hnα.trans m₁
  have hμ0 : 0 < μ := by linarith
  set x := (n : ℝ) ^ β with hx
  have hN1 : (1 : ℝ) ≤ n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  -- the relation between the scales
  have hx16 : x ^ 16 ≤ μ ^ (ε / 2) := by
    calc x ^ 16 = ((n : ℝ) ^ α) ^ (ε / 2) := by
          rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le]
          congr 1; rw [hβdef]; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) m₁ (by positivity)
  have hzsq : z ^ 2 ≤ 2 / μ := by rw [le_div_iff₀ hμ0]; exact m₃
  have hsq : (z * x ^ 8) ^ 2 ≤ 2 * μ ^ (ε / 2 - 1) := by
    calc (z * x ^ 8) ^ 2 = z ^ 2 * x ^ 16 := by ring
      _ ≤ 2 / μ * μ ^ (ε / 2) := by gcongr
      _ = _ := by rw [Real.rpow_sub hμ0, Real.rpow_one]; ring
  have hhalf : z * x ^ 8 ≤ 1 / 2 := by
    have h₂ : μ ^ (ε / 2 - 1) ≤ μ ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hμ1 (by linarith)
    have h₃ : μ ^ (-(1 / 2) : ℝ) ≤ 1 / 8 := by
      have h₄ : 8 ≤ μ ^ (1 / 2 : ℝ) := by
        refine h8.trans ?_
        calc (n : ℝ) ^ (α / 2) = ((n : ℝ) ^ α) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hn0.le]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow (by positivity) m₁ (by norm_num)
      rw [Real.rpow_neg hμ0.le, show (1 : ℝ) / 8 = 8⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h₄
    have h₅ : (z * x ^ 8) ^ 2 ≤ (1 / 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp h₅
  have hnz : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz.le]
  have hT := T (density t q n lam) hp₀ hp₁ 2 z (by rw [hnz]; exact hhalf)
  have hc : ∑ j ∈ Finset.range 2, coefC t q n k (density t q n lam) j * (z : ℂ) ^ j = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have c₀ : coefC t q n k (density t q n lam) 0 = 0 := by
      rw [coefC, iteratedDeriv_zero, logConst_zero hp₀.le hp₁.le, mul_zero]
    have c₁ : coefC t q n k (density t q n lam) 1 = 0 := by
      rw [coefC, logConst_odd odd_one, mul_zero]
    rw [c₀, c₁]; ring
  rw [hc, sub_zero, hnz] at hT
  have hQ0 : 0 ≤ (count t q n lam : ℝ) / gaussFactor t q n lam := by positivity
  have hη : (n : ℝ) ^ (-(q : ℝ)) ≤ 1 / 2 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    calc (n : ℝ) ^ (-(q : ℝ)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hnR
  obtain ⟨hpos, hlog⟩ := log_close hQ0 (by positivity) hη key
  have hcount : 0 < count t q n lam := by
    by_contra h
    have : count t q n lam = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hcount, ?_⟩
  have hcR : (0 : ℝ) < count t q n lam := by exact_mod_cast hcount
  rw [← Real.log_div hcR.ne' hG.ne']
  set C := logConst t q n k (density t q n lam) z
  set l := Real.log (count t q n lam / gaussFactor t q n lam)
  have hμε : μ ^ (ε / 2 - 1) ≤ 1 / μ ^ (1 - δ) := by
    rw [one_div, ← Real.rpow_neg hμ0.le]
    refine Real.rpow_le_rpow_of_exponent_le hμ1 ?_
    have : ε ≤ δ := min_le_left _ _
    linarith
  have hμq : (n : ℝ) ^ (-(q : ℝ)) ≤ 1 / μ ^ (1 - δ) := by
    rw [Real.rpow_neg hn0.le, Real.rpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ m₂)
    calc μ ^ (1 - δ) ≤ μ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hμ1 (by linarith)
      _ = μ := Real.rpow_one _
  have hCre : |C.re| ≤ 4 * (n.choose t * (b + 2)) * (2 * (1 / μ ^ (1 - δ))) := by
    refine (Complex.abs_re_le_norm C).trans (hT.trans ?_)
    have : (z * x ^ 8) ^ 2 ≤ 2 * (1 / μ ^ (1 - δ)) := by linarith
    gcongr
  have hfin : |l| ≤ 2 * (1 / μ ^ (1 - δ)) + 4 * (n.choose t * (b + 2)) * (2 * (1 / μ ^ (1 - δ))) := by
    have e : l = (l - C.re) + C.re := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (hlog.trans ?_) hCre)
    linarith
  refine hfin.trans ?_
  have hY : 0 < 1 / μ ^ (1 - δ) := by positivity
  change _ ≤ (8 * (b + 2) + 2) * n.choose t / μ ^ (1 - δ)
  have e : (8 * (b + 2) + 2) * (n.choose t : ℝ) / μ ^ (1 - δ) =
      (8 * (b + 2)) * n.choose t * (1 / μ ^ (1 - δ)) + 2 * n.choose t * (1 / μ ^ (1 - δ)) := by ring
  rw [e]
  nlinarith

end

end DesignCount
