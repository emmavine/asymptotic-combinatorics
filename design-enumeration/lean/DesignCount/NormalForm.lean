module

public import DesignCount.NormalStep

@[expose] public section

/-!
# The normal form after several steps

Iterating the step gives a change of variables `T`, close to the identity in the sup norm and
with derivative close to the identity on sums of absolute values, such that `exp S`
becomes `exp (-B(x,x)/2 + C + R' x)` with `R'` smaller than `R` by a factor `η^k`.
-/

namespace DesignCount

open Metric Set Filter Topology Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ} {p : κ → ℝ} {ξ : κ → ι → ℂ} {cS cB L : ℝ}
  {R₀ : (ι → ℂ) → ℂ} {ρ ε δ : ℝ}

/-- The gain of one step. -/
def gain (cS cB L ε δ : ℝ) : ℝ := (2 * cB * cS ^ 2 + 4 * cS) * ε / δ + 8 * L / δ ^ 2

/-- The result of `k` steps, on the ball of radius `r`. -/
structure Normal (B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ) (R₀ : (ι → ℂ) → ℂ) (ρ r ε' c s : ℝ)
    (T : (ι → ℂ) → ι → ℂ) (C : ℂ) (R : (ι → ℂ) → ℂ) : Prop where
  small : Small R r ε'
  maps : ∀ x ∈ ball (0 : ι → ℂ) r, T x ∈ ball (0 : ι → ℂ) ρ
  diff : DifferentiableOn ℂ T (ball 0 r)
  close : ∀ x ∈ ball (0 : ι → ℂ) r, ‖T x - x‖ ≤ c
  columns : ∀ x ∈ ball (0 : ι → ℂ) r, ∀ a,
    ∑ b, ‖(fderiv ℂ T x (unit a) - unit a) b‖ ≤ s
  identity : ∀ x ∈ ball (0 : ι → ℂ) r,
    Complex.exp (-(1 / 2) * B (T x) (T x) + R₀ (T x)) * (fderiv ℂ T x).det =
      Complex.exp (-(1 / 2) * B x x + C + R x)

theorem Normal.start (h : Small R₀ ρ ε) : Normal B R₀ ρ ρ ε 0 0 id 0 R₀ where
  small := h
  maps _ hx := hx
  diff := differentiableOn_id
  close x _ := by simp
  columns x _ a := by simp
  identity x _ := by
    rw [fderiv_id, show (ContinuousLinearMap.id ℂ (ι → ℂ)).det = 1 from LinearMap.det_id]
    simp

/-- A matrix with small columns is small on sums of absolute values. -/
theorem columns_apply {M : Op ι} {s : ℝ} (h : ∀ a, ∑ b, ‖M (unit a) b‖ ≤ s) (u : ι → ℂ) :
    ∑ b, ‖M u b‖ ≤ s * ∑ a, ‖u a‖ := by
  have hu : M u = ∑ a, u a • M (unit a) := by
    conv_lhs => rw [sum_unit u, map_sum]
    exact sum_congr rfl fun a _ => map_smul _ _ _
  calc ∑ b, ‖M u b‖ ≤ ∑ b, ∑ a, ‖u a‖ * ‖M (unit a) b‖ := by
        refine sum_le_sum fun b _ => ?_
        rw [hu, Finset.sum_apply]
        refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    _ = ∑ a, ‖u a‖ * ∑ b, ‖M (unit a) b‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    _ ≤ ∑ a, ‖u a‖ * s := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, mul_comm]

/-- One more step. -/
theorem Normal.step (hF : Frame B p ξ cS cB L) {r ε' c s σ : ℝ} {T : (ι → ℂ) → ι → ℂ} {C : ℂ}
    {R : (ι → ℂ) → ℂ} (h : Normal B R₀ ρ r ε' c s T C R) (hε : 0 ≤ ε') (hδ : 0 < δ)
    (hs : 4 * (cS * ε') ≤ δ) (hs0 : 0 ≤ s) (hσ : cS * (2 * ε' / δ) ≤ σ) :
    Normal B R₀ ρ (r - 2 * δ) (gain cS cB L ε' δ * ε') (c + cS * ε') (s + σ + s * σ)
      (fun x => T (x + shift p ξ R x)) (C + R 0) (next p ξ B R) := by
  have hc := hF.cS_nonneg
  have inner : ∀ x ∈ ball (0 : ι → ℂ) (r - 2 * δ), x ∈ ball (0 : ι → ℂ) (r - δ) ∧
      x ∈ ball (0 : ι → ℂ) r ∧ x + shift p ξ R x ∈ ball (0 : ι → ℂ) r := by
    intro x hx
    have hx₂ : x ∈ ball (0 : ι → ℂ) r := ball_subset_ball (by linarith) hx
    refine ⟨ball_subset_ball (by linarith) hx, hx₂, ?_⟩
    have h₁ := shift_norm hF h.small hx₂
    have h₂ := norm_add_le x (shift p ξ R x)
    have h₃ : 0 ≤ cS * ε' := by positivity
    rw [mem_ball_zero_iff] at hx ⊢
    linarith
  have der : ∀ x ∈ ball (0 : ι → ℂ) (r - 2 * δ),
      HasFDerivAt (fun x => T (x + shift p ξ R x))
        ((fderiv ℂ T (x + shift p ξ R x)).comp
          (ContinuousLinearMap.id ℂ (ι → ℂ) + shiftDeriv p ξ R x)) x := by
    intro x hx
    obtain ⟨-, hx₂, hy⟩ := inner x hx
    exact ((h.diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).add (shift_hasFDerivAt h.small hx₂))
  refine ⟨?_, fun x hx => h.maps _ (inner x hx).2.2,
    fun x hx => (der x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_,
    fun x hx a => ?_, fun x hx => ?_⟩
  · have := step_small hF h.small hε hδ hs
    convert this using 1
    rw [gain]
    ring
  · obtain ⟨-, hx₂, hy⟩ := inner x hx
    have h₁ := h.close _ hy
    have h₂ := shift_norm hF h.small hx₂
    calc ‖T (x + shift p ξ R x) - x‖ =
        ‖(T (x + shift p ξ R x) - (x + shift p ξ R x)) + shift p ξ R x‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  · obtain ⟨hx₁, hx₂, hy⟩ := inner x hx
    rw [(der x hx).fderiv]
    set y := x + shift p ξ R x
    set e := shiftDeriv p ξ R x (unit a) with he
    have hsum : ∑ b, ‖e b‖ ≤ σ := (shiftDeriv_sum hF h.small hδ hx₁ a).trans hσ
    have hM := columns_apply (M := fderiv ℂ T y - ContinuousLinearMap.id ℂ _) (s := s)
      (fun a => h.columns y hy a) e
    have hsplit : ∀ b, (((fderiv ℂ T y).comp
        (ContinuousLinearMap.id ℂ (ι → ℂ) + shiftDeriv p ξ R x)) (unit a) - unit a) b =
        (fderiv ℂ T y (unit a) - unit a) b + e b +
          (fderiv ℂ T y - ContinuousLinearMap.id ℂ (ι → ℂ)) e b := by
      intro b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.id_apply, map_add, ContinuousLinearMap.sub_apply, Pi.sub_apply,
        Pi.add_apply, ← he]
      ring
    calc _ ≤ ∑ b, (‖(fderiv ℂ T y (unit a) - unit a) b‖ + ‖e b‖ +
          ‖(fderiv ℂ T y - ContinuousLinearMap.id ℂ (ι → ℂ)) e b‖) := sum_le_sum fun b _ => by
            rw [hsplit b]
            exact norm_add₃_le
      _ ≤ s + σ + s * σ := by
          rw [sum_add_distrib, sum_add_distrib]
          exact add_le_add (add_le_add (h.columns y hy a) hsum)
            (hM.trans (mul_le_mul_of_nonneg_left hsum hs0))
  · obtain ⟨hx₁, hx₂, hy⟩ := inner x hx
    have h₁ := h.identity _ hy
    have h₂ := step_identity hF h.small hε hδ hs hx₁
    rw [(der x hx).fderiv, clm_det_comp, ← mul_assoc, h₁]
    rw [show -(1 / 2) * B (x + shift p ξ R x) (x + shift p ξ R x) + C +
        R (x + shift p ξ R x) = C + (-(1 / 2) * B (x + shift p ξ R x) (x + shift p ξ R x) +
        R (x + shift p ξ R x)) by ring, Complex.exp_add, mul_assoc]
    change Complex.exp C * (_ * detOne (shiftDeriv p ξ R x)) = _
    rw [h₂, ← Complex.exp_add]
    congr 1
    ring

/-- The remainder after `k` steps. -/
def iterate (p : κ → ℝ) (ξ : κ → ι → ℂ) (B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ)
    (R₀ : (ι → ℂ) → ℂ) : ℕ → (ι → ℂ) → ℂ
  | 0 => R₀
  | k + 1 => next p ξ B (iterate p ξ B R₀ k)

/-- The constant after `k` steps. -/
def constant (p : κ → ℝ) (ξ : κ → ι → ℂ) (B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ)
    (R₀ : (ι → ℂ) → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => constant p ξ B R₀ k + iterate p ξ B R₀ k 0

/-- The change of variables after `k` steps. -/
def warp (p : κ → ℝ) (ξ : κ → ι → ℂ) (B : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ)
    (R₀ : (ι → ℂ) → ℂ) : ℕ → (ι → ℂ) → ι → ℂ
  | 0 => id
  | k + 1 => fun x => warp p ξ B R₀ k (x + shift p ξ (iterate p ξ B R₀ k) x)

/-- **Normal form.** After `k` steps the remainder is smaller by the factor `η^k`. -/
theorem normal_iterate (hF : Frame B p ξ cS cB L) (hR : Small R₀ ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) (hL : 0 ≤ L) (hη : gain cS cB L ε δ ≤ 1) (k : ℕ) :
    Normal B R₀ ρ (ρ - 2 * k * δ) (gain cS cB L ε δ ^ k * ε) (k * (cS * ε))
      ((1 + cS * (2 * ε / δ)) ^ k - 1) (warp p ξ B R₀ k) (constant p ξ B R₀ k)
      (iterate p ξ B R₀ k) := by
  have hc := hF.cS_nonneg
  have hcB := hF.cB_nonneg
  have hη0 : 0 ≤ gain cS cB L ε δ := by rw [gain]; positivity
  induction k with
  | zero =>
    simpa [warp, constant, iterate] using Normal.start (B := B) hR
  | succ k ih =>
    have h := ih
    set η := gain cS cB L ε δ with hηdef
    have hk : η ^ k ≤ 1 := pow_le_one₀ hη0 hη
    have hk0 : 0 ≤ η ^ k := pow_nonneg hη0 k
    have hle : η ^ k * ε ≤ ε := mul_le_of_le_one_left hε hk
    have he0 : 0 ≤ η ^ k * ε := mul_nonneg hk0 hε
    have hs0 : 0 ≤ (1 + cS * (2 * ε / δ)) ^ k - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (by linarith [show 0 ≤ cS * (2 * ε / δ) by positivity]))
    have h' := h.step hF he0 hδ
      (le_trans (by gcongr) hs) hs0
      (σ := cS * (2 * ε / δ)) (by gcongr)
    have hg : gain cS cB L (η ^ k * ε) δ ≤ η := by
      have hmono : ∀ e, e ≤ ε → gain cS cB L e δ ≤ gain cS cB L ε δ := fun e he => by
        rw [gain, gain]
        gcongr
      exact hmono _ hle
    refine
      { small := ⟨?_, fun x hx a => ?_⟩
        maps := ?_, diff := ?_, close := fun x hx => ?_, columns := fun x hx a => ?_
        identity := ?_ }
    all_goals
      have hr : ρ - 2 * ((k + 1 : ℕ) : ℝ) * δ = ρ - 2 * k * δ - 2 * δ := by push_cast; ring
    · rw [hr]; exact h'.small.diff
    · rw [hr] at hx
      refine (h'.small.partials x hx a).trans ?_
      rw [pow_succ, mul_comm (η ^ k) η, mul_assoc]
      exact mul_le_mul_of_nonneg_right hg he0
    · rw [hr]; exact h'.maps
    · rw [hr]; exact h'.diff
    · rw [hr] at hx
      refine (h'.close x hx).trans ?_
      push_cast
      have := mul_le_mul_of_nonneg_left hle hc
      linarith
    · rw [hr] at hx
      refine (h'.columns x hx a).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
    · rw [hr]; exact h'.identity

/-- The same statement without the explicit formulas. -/
theorem exists_normal (hF : Frame B p ξ cS cB L) (hR : Small R₀ ρ ε) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hs : 4 * (cS * ε) ≤ δ) (hL : 0 ≤ L) (hη : gain cS cB L ε δ ≤ 1) (k : ℕ) :
    ∃ (T : (ι → ℂ) → ι → ℂ) (C : ℂ) (R : (ι → ℂ) → ℂ),
      Normal B R₀ ρ (ρ - 2 * k * δ) (gain cS cB L ε δ ^ k * ε) (k * (cS * ε))
        ((1 + cS * (2 * ε / δ)) ^ k - 1) T C R :=
  ⟨_, _, _, normal_iterate hF hR hε hδ hs hL hη k⟩

/-- The assumptions of a frame can be met: the standard form, with the coordinate vectors. -/
theorem frame_standard (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Frame (∑ a : ι, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a))
      (fun _ : ι => 1) unit 1 1 (Fintype.card ι) := by
  have hB : ∀ u v : ι → ℂ, (∑ a : ι, (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι => ℂ) a).smulRight (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι => ℂ) a)) u v = ∑ a, u a * v a := fun u v => by
    simp [ContinuousLinearMap.sum_apply]
  have hc : ∀ (l : (ι → ℂ) →L[ℂ] ℂ) (a : ι), cov (fun _ : ι => 1) unit l a = l (unit a) := by
    intro l a
    rw [cov_apply, Finset.sum_apply]
    simp [unit, Pi.single_apply]
  have hu : ∀ m : ι, ‖(unit m : ι → ℂ)‖ = 1 := fun m => by
    rw [unit, Pi.norm_single, norm_one]
  refine ⟨fun u v => ?_, fun l v => ?_, fun u v => ?_, fun l ε h => ?_, fun l => ?_,
    ?_, zero_le_one, zero_le_one⟩
  · rw [hB, hB]; exact sum_congr rfl fun a _ => mul_comm _ _
  · rw [hB]
    conv_rhs => rw [sum_unit v, map_sum]
    exact sum_congr rfl fun a _ => by rw [hc, map_smul, smul_eq_mul, mul_comm]
  · rw [hB, one_mul, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg _)
  · have hε : 0 ≤ ε := (norm_nonneg _).trans (h (Classical.arbitrary ι))
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg hε).mpr fun a => by rw [hc]; exact h a
  · rw [one_mul, sum_congr rfl fun a _ => by rw [hc]]
    let c : ι → ℂ := fun a => if l (unit a) = 0 then 0 else
      (starRingEnd ℂ) (l (unit a)) / ‖l (unit a)‖
    have hcn : ‖c‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => by
      by_cases h : l (unit a) = 0
      · simp [c, h]
      · simp [c, h]
    have hlc : l c = ((∑ a, ‖l (unit a)‖ : ℝ) : ℂ) := by
      conv_lhs => rw [sum_unit c, map_sum]
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases h : l (unit a) = 0
      · simp [c, h]
      · have hn : (‖l (unit a)‖ : ℂ) ≠ 0 := by simpa using h
        simp only [c, if_neg h]
        rw [div_mul_eq_mul_div, div_eq_iff hn, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        ring
    have h₁ := l.le_opNorm c
    rw [hlc, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun a _ => norm_nonneg _)] at h₁
    exact h₁.trans (mul_le_of_le_one_right (norm_nonneg _) hcn)
  · simp [hu]

end

end DesignCount
