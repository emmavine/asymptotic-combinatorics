module

public import DesignCount.Phase
public import DesignCount.Frame

@[expose] public section

/-!
# The first remainder

After scaling by `z`, the logarithm of the integrand is `-B(x,x)/2 + R z x`, where the partial
derivatives of `R z` are at most a constant times `|z| ρ²` on the ball of radius `ρ`. The function
`R` is defined for every complex `z`, also for `z = 0`, and is holomorphic in both variables.
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

variable {p : ℝ}

/-- The quotient `cubic p u / u²`, extended to `0`. -/
def quot (p : ℝ) : ℂ → ℂ := dslope (dslope (cubic p) 0) 0

theorem deriv_cubic_zero (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : deriv (cubic p) 0 = 0 := by
  have := cubic_deriv h₀ h₁ (u := 0) (by simp)
  simpa using this

theorem quot_mul (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (u : ℂ) : u ^ 2 * quot p u = cubic p u := by
  have e₁ := sub_smul_dslope (dslope (cubic p) 0) 0 u
  have e₂ := sub_smul_dslope (cubic p) 0 u
  rw [dslope_same, deriv_cubic_zero h₀ h₁] at e₁
  rw [cubic_zero] at e₂
  simp only [sub_zero, smul_eq_mul] at e₁ e₂
  rw [quot, sq, mul_assoc, e₁, e₂]

theorem quot_differentiableOn (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    DifferentiableOn ℂ (quot p) (ball 0 1) := by
  have h : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  exact (Complex.differentiableOn_dslope h).mpr
    ((Complex.differentiableOn_dslope h).mpr (cubic_differentiableOn h₀ h₁))

theorem quot_zero (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : quot p 0 = 0 := by
  have hc : ContinuousAt (quot p) 0 := ((quot_differentiableOn h₀ h₁).differentiableAt
    (ball_mem_nhds _ one_pos)).continuousAt
  have hb : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖quot p u‖ ≤ 2 * (p * (1 - p)) * ‖u‖ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
      with u hu hu₁
    have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h := cubic_norm h₀ h₁ hu₁
    rw [← quot_mul h₀ h₁, norm_mul, norm_pow] at h
    refine le_of_mul_le_mul_left ?_ (pow_pos hu₀ 2)
    linarith
  have h₂ : Tendsto (fun u : ℂ => 2 * (p * (1 - p)) * ‖u‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun u : ℂ => 2 * (p * (1 - p)) * ‖u‖ := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h₃ := squeeze_zero_norm' hb h₂
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h₃

/-- One term of the remainder, as a function of the sum in a block. -/
theorem term_hasDerivAt (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {z s : ℂ} (hs : ‖z * s‖ < 1) :
    ∃ D : ℂ, HasDerivAt (fun s : ℂ => s ^ 2 * quot p (z * s)) D s ∧
      ‖D‖ ≤ 2 * (p * (1 - p)) * (‖z‖ * ‖s‖ ^ 2) := by
  have hv : 0 ≤ p * (1 - p) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  by_cases hz : z = 0
  · subst hz
    refine ⟨0, ?_, by simp⟩
    simp only [zero_mul, quot_zero h₀ h₁, mul_zero]
    exact hasDerivAt_const _ _
  · have hm : z * s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hs
    have hd := ((cubic_differentiableOn h₀ h₁).differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
    have hl : HasDerivAt (fun s : ℂ => z * s) z s := by
      simpa using (hasDerivAt_id s).const_mul z
    have h := (hd.comp s hl).const_mul (z ^ 2)⁻¹
    have e : (fun s : ℂ => s ^ 2 * quot p (z * s)) =
        fun s => (z ^ 2)⁻¹ * (cubic p ∘ fun s => z * s) s := by
      funext s
      rw [Function.comp_apply, ← quot_mul h₀ h₁]
      field_simp
    rw [e]
    refine ⟨_, h, ?_⟩
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hb := cubic_deriv h₀ h₁ hm
    rw [norm_mul, norm_mul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity)]
    calc ‖deriv (cubic p) (z * s)‖ * ‖z‖ ≤ 2 * (p * (1 - p)) * ‖z * s‖ ^ 2 * ‖z‖ := by gcongr
      _ = _ := by rw [norm_mul]; ring

variable {t q n : ℕ}

/-- The remainder, scaled by `z`. -/
def remainder (t q n : ℕ) (p : ℝ) (z : ℂ) (x : Blocks t n → ℂ) : ℂ :=
  ((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ *
    ∑ B : Blocks q n, lineSum x B ^ 2 * quot p (z * lineSum x B)

theorem lineSum_unit (a : Blocks t n) (B : Blocks q n) :
    lineSum (unit a) B = if a.1 ⊆ B.1 then 1 else 0 := by
  rw [lineSum, sum_eq_single a (fun c _ hc => by simp [unit, hc]) (by simp)]
  simp [unit]

theorem scaled_line {z : ℂ} {ρ : ℝ} (h : ‖z‖ * (q.choose t * ρ) ≤ 1) {x : Blocks t n → ℂ}
    (hx : x ∈ ball (0 : Blocks t n → ℂ) ρ) (htq : t ≤ q) (B : Blocks q n) :
    ‖z * lineSum x B‖ < 1 := by
  rw [mem_ball_zero_iff] at hx
  have hb : (0 : ℝ) < q.choose t := by exact_mod_cast Nat.choose_pos htq
  have h₁ := lineSum_norm x B
  have h₂ : (q.choose t : ℝ) * ‖x‖ < q.choose t * ρ := by gcongr
  rw [norm_mul]
  rcases (norm_nonneg z).eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul]; exact one_pos
  · exact (mul_lt_mul_of_pos_left (h₁.trans_lt h₂) h₀).trans_le h

/-- **The first remainder is small.** -/
theorem remainder_small (h₀ : 0 < p) (h₁ : p < 1) (htq : t ≤ q) (hd : 0 < topIndex t q n)
    {z : ℂ} {ρ : ℝ} (h : ‖z‖ * (q.choose t * ρ) ≤ 1) :
    Small (remainder t q n p z) ρ (2 * (q.choose t : ℝ) ^ 2 * ‖z‖ * ρ ^ 2) := by
  have hv : 0 < p * (1 - p) := mul_pos h₀ (sub_pos.mpr h₁)
  have hdR : (0 : ℝ) < topIndex t q n := by exact_mod_cast hd
  have key : ∀ x ∈ ball (0 : Blocks t n → ℂ) ρ, ∃ D : Blocks q n → ℂ,
      HasFDerivAt (remainder t q n p z) (((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ •
        ∑ B : Blocks q n, D B • line (t := t) B) x ∧
      ∀ B, ‖D B‖ ≤ 2 * (p * (1 - p)) * (‖z‖ * (q.choose t * ρ) ^ 2) := by
    intro x hx
    choose D hD hD' using fun B : Blocks q n =>
      term_hasDerivAt h₀.le h₁.le (scaled_line h hx htq B)
    refine ⟨D, ?_, fun B => (hD' B).trans ?_⟩
    · have hs : HasFDerivAt (fun x => ∑ B : Blocks q n, lineSum x B ^ 2 *
          quot p (z * lineSum x B)) (∑ B : Blocks q n, D B • line (t := t) B) x := by
        refine HasFDerivAt.fun_sum fun B _ => ?_
        have hl : HasFDerivAt (fun x : Blocks t n → ℂ => lineSum x B) (line (t := t) B) x := by
          simpa only [← line_apply] using (line (t := t) B).hasFDerivAt (x := x)
        exact (hD B).comp_hasFDerivAt x hl
      exact hs.const_smul (((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹)
    · have h₂ : ‖lineSum x B‖ ≤ q.choose t * ρ :=
        (lineSum_norm x B).trans (by gcongr; exact (mem_ball_zero_iff.mp hx).le)
      gcongr
  refine ⟨fun x hx => ?_, fun x hx a => ?_⟩
  · obtain ⟨D, hD, -⟩ := key x hx
    exact hD.differentiableAt.differentiableWithinAt
  · obtain ⟨D, hD, hD'⟩ := key x hx
    rw [hD.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have e : ∀ B : Blocks q n, (D B • line (t := t) B) (unit a) =
        if a.1 ⊆ B.1 then D B else 0 := fun B => by
      rw [ContinuousLinearMap.smul_apply, line_apply, lineSum_unit]
      split_ifs <;> simp
    simp only [e]
    rw [← sum_filter]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun B _ => hD' B).trans ?_)
    rw [sum_const, card_star htq, nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem remainder_zero (t q n : ℕ) (p : ℝ) (z : ℂ) : remainder t q n p z 0 = 0 := by
  have : ∀ B : Blocks q n, lineSum (0 : Blocks t n → ℂ) B = 0 := fun B => by simp [lineSum]
  simp [remainder, this]

/-- **The integrand near the origin.** -/
theorem exp_remainder (h₀ : 0 < p) (h₁ : p < 1) (htq : t ≤ q) (hd : 0 < topIndex t q n)
    {z : ℂ} {ρ : ℝ} (h : ‖z‖ * (q.choose t * ρ) ≤ 1)
    (hz : z ^ 2 * ((p * (1 - p) * topIndex t q n : ℝ) : ℂ) = 1)
    {x : Blocks t n → ℂ} (hx : x ∈ ball (0 : Blocks t n → ℂ) ρ) :
    Complex.exp (-(1 / 2) * form t q n x x + remainder t q n p z x) =
      integrand t q n p (z • x) := by
  have hd0 : (topIndex t q n : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hg : ((p * (1 - p) * topIndex t q n : ℝ) : ℂ) ≠ 0 := fun h => by
    rw [h, mul_zero] at hz; exact zero_ne_one hz
  have hinv : ((p * (1 - p) * topIndex t q n : ℝ) : ℂ)⁻¹ = z ^ 2 := by
    rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hz
  have hv : (p * (1 - p) : ℂ) * z ^ 2 = (topIndex t q n : ℂ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have hz' := hz
    push_cast at hz'
    linear_combination hz'
  rw [integrand]
  have e : ∀ B : Blocks q n, phi p (lineSum (z • x) B) =
      Complex.exp (-(1 / 2) * ((topIndex t q n : ℂ)⁻¹ * (lineSum x B * lineSum x B)) +
        z ^ 2 * (lineSum x B ^ 2 * quot p (z * lineSum x B))) := by
    intro B
    have hl : lineSum (z • x) B = z * lineSum x B := by
      rw [← line_apply, map_smul, line_apply, smul_eq_mul]
    rw [hl, phase_exp h₀.le h₁.le (mem_ball_zero_iff.mpr (scaled_line h hx htq B)),
      ← quot_mul h₀.le h₁.le, ← hv]
    congr 1
    ring
  rw [prod_congr rfl fun B _ => e B, ← Complex.exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, form_apply, remainder, hinv]

end

end DesignCount
