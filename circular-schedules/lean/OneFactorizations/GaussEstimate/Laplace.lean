module

public import OneFactorizations.GaussEstimate.Bounds

@[expose] public section

/-!
# Laplace method for `I_k`, with explicit errors
-/

namespace OneFactorizations.GaussEstimate

open Finset Equiv MeasureTheory
open scoped Nat

noncomputable section

variable {k N : ℕ}

/-- `exp (N F)`. -/
def wt (N : ℕ) (x : Mat k) : ℝ :=
  (per x / k !) ^ N * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k)))

def box1 (k : ℕ) (ρ : ℝ) : Set (Mat k) := {x | sq (x - 1) < ρ ^ 2}

/-- The sign `±1`. -/
def sg {k : ℕ} (σ : Fin k × Fin k → Bool) : Mat k := fun p => if σ p then 1 else -1

def box (ρ : ℝ) (σ : Fin k × Fin k → Bool) : Set (Mat k) := {x | sq (x - sg σ) < ρ ^ 2}

def pat (e d : Fin k → Bool) : Fin k × Fin k → Bool := fun p => e p.1 == d p.2

/-- The rank one sign patterns. -/
def good (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1) → Bool) :=
  univ.image fun q : (Fin (m + 1) → Bool) × (Fin m → Bool) => pat q.1 (Fin.cons true q.2)

lemma card_good (m : ℕ) : (good m).card = 2 ^ (2 * m + 1) := by
  unfold good
  rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  · congr 1; omega
  rintro ⟨e, d⟩ ⟨e', d'⟩ h
  have he : e = e' := by
    funext i
    have h0 := congrFun h (i, 0)
    simp only [pat, Fin.cons_zero] at h0
    revert h0
    cases e i <;> cases e' i <;> simp
  subst he
  have : d = d' := by
    funext j
    have h0 := congrFun h (0, j.succ)
    simp only [pat, Fin.cons_succ] at h0
    revert h0
    cases e 0 <;> cases d j <;> cases d' j <;> simp
  rw [this]

lemma sg_sq (σ : Fin k × Fin k → Bool) (p) : sg σ p * sg σ p = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma abs_sg (σ : Fin k × Fin k → Bool) (p) : |sg σ p| = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma measurePreserving_flip (σ : Fin k × Fin k → Bool) :
    MeasurePreserving (fun x : Mat k => sg σ * x) volume volume := by
  refine volume_preserving_pi (α' := fun _ : Fin k × Fin k => ℝ) (β' := fun _ => ℝ)
    (f := fun p y => sg σ p * y) fun p => ?_
  unfold sg
  split_ifs
  · simp only [one_mul]; exact MeasurePreserving.id _
  · simpa only [neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)

/-- The flip as a measurable equivalence. -/
def flipE (σ : Fin k × Fin k → Bool) : Mat k ≃ᵐ Mat k where
  toFun x := sg σ * x
  invFun x := sg σ * x
  left_inv x := by
    funext p; simp only [Pi.mul_apply, ← mul_assoc, sg_sq, one_mul]
  right_inv x := by
    funext p; simp only [Pi.mul_apply, ← mul_assoc, sg_sq, one_mul]
  measurable_toFun := (measurePreserving_flip σ).measurable
  measurable_invFun := (measurePreserving_flip σ).measurable

lemma sq_flip (σ : Fin k × Fin k → Bool) (x : Mat k) : sq (sg σ * x - sg σ) = sq (x - 1) := by
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
  have := sg_sq σ p
  linear_combination (x p - 1) ^ 2 * this

lemma pos_of_box1 {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) {x : Mat k} (hx : x ∈ box1 k ρ) (p) :
    0 < x p := by
  have h : (x p - 1) ^ 2 < ρ ^ 2 :=
    lt_of_le_of_lt (single_le_sum (f := fun p => (x - 1) p ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ p)) hx
  have := abs_lt_of_sq_lt_sq h hρ
  have := (abs_lt.1 this).1
  linarith

lemma measurableSet_box (ρ : ℝ) (σ : Fin k × Fin k → Bool) : MeasurableSet (box ρ σ) :=
  (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

lemma setIntegral_box {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) (σ : Fin k × Fin k → Bool)
    (f : Mat k → ℝ) :
    ∫ x in box ρ σ, f (fun p => |x p|) = ∫ x in box1 k ρ, f x := by
  have h := (measurePreserving_flip σ).setIntegral_preimage_emb (flipE σ).measurableEmbedding
    (fun x => f fun p => |x p|) (box ρ σ)
  have pre : (fun x : Mat k => sg σ * x) ⁻¹' box ρ σ = box1 k ρ := by
    ext x
    simp only [Set.mem_preimage, box, box1, Set.mem_setOf_eq, sq_flip]
  rw [pre] at h
  rw [← h]
  refine setIntegral_congr_fun ?_ fun x hx => ?_
  · exact (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  congr 1
  funext p
  rw [Pi.mul_apply, abs_mul, abs_sg, one_mul, abs_of_pos (pos_of_box1 hρ1 hρ hx p)]

lemma per_pat (e d : Fin k → Bool) (x : Mat k) :
    |per (sg (pat e d) * x)| = |per x| := by
  have s : ∀ a b : Bool, (if (a == b) = true then (1:ℝ) else -1) =
      (if a = true then 1 else -1) * (if b = true then 1 else -1) := by
    intro a b; cases a <;> cases b <;> norm_num
  have : per (sg (pat e d) * x) =
      (∏ i, if e i = true then (1:ℝ) else -1) * (∏ j, if d j = true then (1:ℝ) else -1) *
        per x := by
    unfold per
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    unfold tp
    rw [← Equiv.prod_comp σ (fun j => if d j = true then (1:ℝ) else -1), ← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← s]
    rfl
  have a : ∀ b : Fin k → Bool, abs (∏ i, if b i = true then (1:ℝ) else -1) = 1 := by
    intro b
    rw [abs_prod]
    exact prod_eq_one fun i _ => by split_ifs <;> norm_num
  rw [this, abs_mul, abs_mul, a, a, one_mul, one_mul]

lemma wt_nonneg (hN : Even N) (x : Mat k) : 0 ≤ wt N x :=
  mul_nonneg (hN.pow_nonneg _) (Real.exp_nonneg _)

lemma continuous_wt : Continuous (wt (k := k) N) :=
  ((continuous_per.div_const _).pow N).mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_sq.sub continuous_const).div_const _)))

lemma wt_abs (hN : Even N) {x : Mat k} (h : abs (per x) = abs (per fun p => |x p|)) :
    wt N x = wt N (fun p => |x p|) := by
  unfold wt
  rw [sq_abs']
  congr 1
  rw [div_pow, div_pow, ← hN.pow_abs (per x), h, hN.pow_abs]

/-- On a good box, `wt` only depends on the absolute values. -/
lemma setIntegral_good (hN : Even N) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) (e d : Fin k → Bool) :
    ∫ x in box ρ (pat e d), wt N x = ∫ x in box1 k ρ, wt N x := by
  rw [← setIntegral_box hρ1 hρ (pat e d) (wt N)]
  refine setIntegral_congr_fun (measurableSet_box _ _) fun x hx => ?_
  refine wt_abs hN ?_
  have h1 : sg (pat e d) * x ∈ box1 k ρ := by
    have := sq_flip (pat e d) (sg (pat e d) * x)
    have e1 : sg (pat e d) * (sg (pat e d) * x) = x := (flipE (pat e d)).left_inv x
    rw [e1] at this
    change sq (sg (pat e d) * x - 1) < ρ ^ 2
    rw [← this]; exact hx
  have e2 : (fun p => |x p|) = sg (pat e d) * x := by
    funext p
    have := pos_of_box1 hρ1 hρ h1 p
    rw [← abs_of_pos this, Pi.mul_apply, abs_mul, abs_sg, one_mul]
  rw [e2, per_pat]

/-! ## Scaling -/

lemma integral_scale (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) (f : Mat k → ℝ)
    (hf : ∀ (c : ℝ) x, f (c • x) = c ^ (k * N) * f x) :
    ∫ x : Mat k, f x * gw x =
      Real.sqrt (N / k) ^ (k * N + k * k) * Real.exp (-((N : ℝ) * k / 2)) *
        ∫ x : Mat k, f x * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k))) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  set c := Real.sqrt (N / k) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (div_pos NR kR)
  have c2 : c ^ 2 = N / k := Real.sq_sqrt (div_pos NR kR).le
  have h := Measure.integral_comp_smul (volume : Measure (Mat k)) (fun x => f x * gw x) c
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    abs_of_pos (inv_pos.2 (pow_pos c0 _)), smul_eq_mul] at h
  have h' : ∫ x : Mat k, f x * gw x = c ^ (k * k) * ∫ x : Mat k, f (c • x) * gw (c • x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos c0 _).ne', one_mul]
  have p : ∀ x : Mat k, f (c • x) * gw (c • x) =
      c ^ (k * N) * Real.exp (-((N : ℝ) * k / 2)) *
        (f x * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k)))) := by
    intro x
    have ex : gw (c • x) = Real.exp (-((N : ℝ) * k / 2)) *
        Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k))) := by
      unfold gw
      rw [sq_smul, c2, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hf, ex]; ring
  rw [h', funext p, integral_const_mul, pow_add]
  ring

lemma integral_per_wt (N : ℕ) (x : Mat k) :
    per x ^ N * Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k))) = (k ! : ℝ) ^ N * wt N x := by
  have F0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  unfold wt
  rw [div_pow]
  field_simp

/-- `I_k` as the integral of `wt`. -/
lemma Ik_eq (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) :
    Real.sqrt (2 * Real.pi) ^ (k * k) * Ik N k =
      Real.sqrt (N / k) ^ (k * N + k * k) * Real.exp (-((N : ℝ) * k / 2)) * (k ! : ℝ) ^ N *
        ∫ x : Mat k, wt N x := by
  rw [← integral_per_pow, integral_scale hN hN0 hk (fun x => per x ^ N)
    (fun c x => by rw [per_smul, mul_pow, ← pow_mul])]
  simp only [integral_per_wt, integral_const_mul]
  ring

lemma integrable_wt (hN : Even N) (hN0 : 0 < N) (hk : 0 < k) : Integrable (wt (k := k) N) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  set c := Real.sqrt (N / k) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (div_pos NR kR)
  have c2 : c ^ 2 = N / k := Real.sq_sqrt (div_pos NR kR).le
  have h := (integrable_per_pow (k := k) N).comp_smul c0.ne'
  refine (h.const_mul (Real.exp ((N : ℝ) * k / 2) / ((k ! : ℝ) ^ N * c ^ (k * N)))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have F0 : (k ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have ex : Real.exp ((N : ℝ) * k / 2) * gw (c • x) =
      Real.exp (-(N : ℝ) * ((sq x - k ^ 2) / (2 * k))) := by
    unfold gw
    rw [sq_smul, c2, ← Real.exp_add]
    congr 1
    field_simp
    ring
  dsimp only
  unfold wt
  rw [per_smul, mul_pow, ← pow_mul, ← ex, div_pow]
  field_simp

/-! ## Rest of the space -/

/-- Outside the good boxes, `per` has an exponentially small deficit. -/
lemma rest_per {k : ℕ} (hk3 : 3 ≤ k) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1) {x : Mat k} (hx : ∀ e d : Fin k → Bool, x ∉ box ρ (pat e d)) :
    |per x| ≤ k ! * Real.exp ((sq x - (k : ℝ) ^ 2) / (2 * k) - ρ ^ 2 / (256 * k)) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨y, hy⟩ : ∃ y : Mat k, y = fun p => |x p| := ⟨_, rfl⟩
  have y0 : ∀ p, 0 ≤ y p := fun p => by rw [hy]; exact abs_nonneg _
  have sy : sq y = sq x := by rw [hy]; exact sq_abs' x
  have pa : |per x| ≤ per y := by rw [hy]; exact abs_per_le x
  rcases le_or_gt (ρ ^ 2) (sq (y - 1)) with far | near
  · have := per_le_far hk3 y0 hρ h far
    rw [sy] at this
    exact pa.trans this
  have k3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have ρ1 : ρ ≤ 1 / 640 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k3
      (show (0:ℝ) ≤ 640 by norm_num)) hρ.le
    linarith
  have kρ : (k : ℝ) * ρ ≤ 1 / 2 := by
    have h1 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 hρ.le
    nlinarith
  have hy1 : ∀ p, |y p - 1| < ρ := by
    intro p
    refine abs_lt_of_sq_lt_sq ?_ hρ.le
    exact lt_of_le_of_lt (single_le_sum (f := fun p => (y - 1) p ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ p)) near
  have xne : ∀ p, x p ≠ 0 := by
    intro p e
    have h1 := (abs_lt.1 (hy1 p)).1
    simp only [hy, e, abs_zero] at h1
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin k × Fin k → Bool, σ = fun p => decide (0 < x p) := ⟨_, rfl⟩
  have ysg : y = sg σ * x := by
    funext p
    rw [hy]
    change |x p| = sg σ p * x p
    unfold sg
    by_cases c : 0 < x p
    · rw [abs_of_pos c]; simp [hσ, c]
    · rw [abs_of_nonpos (not_lt.1 c)]; simp [hσ, c]
  have inbox : x ∈ box ρ σ := by
    have := sq_flip σ y
    have e1 : sg σ * y = x := by rw [ysg]; exact (flipE σ).left_inv x
    rw [e1] at this
    change sq (x - sg σ) < ρ ^ 2
    rw [this]; exact near
  obtain ⟨z, hz⟩ : ∃ z : Fin k, (z : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have rect : ∃ i j, ((σ (i, j) == σ (i, z)) == (σ (z, j) == σ (z, z))) = false := by
    by_contra c
    push_neg at c
    have e : σ = pat (fun i => σ (i, z)) (fun j => σ (z, j) == σ (z, z)) := by
      funext ⟨i, j⟩
      have h0 := c i j
      simp only [pat]
      revert h0
      cases σ (i, j) <;> cases σ (i, z) <;> cases σ (z, j) <;> cases σ (z, z) <;> simp
    exact hx _ _ (e ▸ inbox)
  obtain ⟨i, j, neg⟩ := rect
  have i0 : i ≠ z := by
    intro e
    rw [e] at neg
    revert neg
    cases σ (z, j) <;> cases σ (z, z) <;> simp
  have j0 : j ≠ z := by
    intro e
    rw [e] at neg
    revert neg
    cases σ (i, z) <;> cases σ (z, z) <;> simp
  have sgn : ∀ p, 0 < sg σ p * x p := by
    intro p
    have : sg σ p * x p = y p := by rw [ysg]; rfl
    rw [this]
    rw [hy]; exact abs_pos.2 (xne p)
  have negx : x (i, j) * x (z, z) * (x (i, z) * x (z, j)) < 0 := by
    have pos := mul_pos (mul_pos (sgn (i, j)) (sgn (z, z))) (mul_pos (sgn (i, z)) (sgn (z, j)))
    have s : sg σ (i, j) * sg σ (z, z) * (sg σ (i, z) * sg σ (z, j)) = -1 := by
      unfold sg
      revert neg
      cases σ (i, j) <;> cases σ (i, z) <;> cases σ (z, j) <;> cases σ (z, z) <;> simp
    have e : sg σ (i, j) * x (i, j) * (sg σ (z, z) * x (z, z)) *
        (sg σ (i, z) * x (i, z) * (sg σ (z, j) * x (z, j))) =
        (sg σ (i, j) * sg σ (z, z) * (sg σ (i, z) * sg σ (z, j))) *
          (x (i, j) * x (z, z) * (x (i, z) * x (z, j))) := by ring
    rw [e, s] at pos
    linarith
  have c := cancel (by omega : 2 ≤ k) kρ hρ.le (x := x) (fun p => by have := hy1 p; rw [hy] at this; exact this.le) i0 j0 negx
  rw [← hy] at c
  have r := per_le_radial hk3 y0
  rw [sy] at r
  obtain ⟨A, hA⟩ : ∃ A, A = (sq x - (k : ℝ) ^ 2) / (2 * k) := ⟨_, rfl⟩
  rw [← hA] at r ⊢
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have A1 : A ≤ 1 / 2 := by
    have e : sq x = k ^ 2 + 2 * tot (y - 1) + sq (y - 1) := by
      rw [← sy, ← sq_one_add, add_sub_cancel]
    have t : tot (y - 1) ≤ (k : ℝ) ^ 2 * ρ := by
      have : tot (y - 1) ≤ ∑ _p : Fin k × Fin k, ρ :=
        sum_le_sum fun p _ => (abs_lt.1 (hy1 p)).2.le
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      rw [pow_two]; exact this
    have r2 : sq (y - 1) ≤ 1 / 100 :=
      near.le.trans ((pow_le_pow_left₀ hρ.le ρ1 2).trans (by norm_num))
    rw [hA, div_le_iff₀ (by positivity), e]
    nlinarith
  have small : per y ≤ 2 * k ! := by
    have h2 : Real.exp A ≤ 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
      exact (Real.exp_le_exp.2 A1).trans (this.trans (by norm_num))
    exact r.trans (by nlinarith)
  have u : per y * (1 - 1 / (2 * k * (k - 1))) ≥ |per x| := by
    have h1 : per y * (1 / (2 * k * (k - 1))) ≤ (k ! : ℝ) / (k * (k - 1)) := by
      have kk : (0 : ℝ) < k * (k - 1) := mul_pos (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_right small
        (show (0:ℝ) ≤ 1 / (2 * k * (k - 1)) by
          rw [mul_assoc]; positivity)
      refine this.trans_eq ?_
      field_simp
    have e : per y * (1 - 1 / (2 * k * (k - 1))) =
        per y - per y * (1 / (2 * k * (k - 1))) := by ring
    rw [e]
    exact le_trans c (by linarith)
  have gap : ρ ^ 2 / (256 * k) ≤ 1 / (2 * k * (k - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by
      rw [mul_assoc]; exact mul_pos two_pos (mul_pos (by positivity) (by linarith)))]
    have h1 : (k : ℝ) * ρ ≤ 1 / 640 := by
      have h2 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_right h2 hρ.le
      linarith
    have h3 : ((k : ℝ) * ρ) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (by linarith)
    have : ρ ^ 2 * (2 * k * (k - 1)) ≤ 2 * ((k : ℝ) * ρ) ^ 2 := by
      have : 0 ≤ ρ ^ 2 * k := by positivity
      nlinarith
    nlinarith
  have u0 : (0 : ℝ) ≤ 1 - 1 / (2 * k * (k - 1)) := by
    rw [sub_nonneg, div_le_one (by
      rw [mul_assoc]; exact mul_pos two_pos (mul_pos (by positivity) (by linarith)))]
    nlinarith
  calc |per x| ≤ per y * (1 - 1 / (2 * k * (k - 1))) := u
    _ ≤ (k ! * Real.exp A) * Real.exp (-(ρ ^ 2 / (256 * k))) := by
        refine mul_le_mul r ?_ u0 (by positivity)
        have := Real.add_one_le_exp (-(1 / (2 * (k:ℝ) * (k - 1))))
        refine le_trans (by linarith) (Real.exp_le_exp.2 (neg_le_neg gap))
    _ = _ := by rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]

/-- The dominating function outside the good boxes. -/
def restDom (N : ℕ) (k : ℕ) (ρ : ℝ) (x : Mat k) : ℝ :=
  Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * k)) + k / 2) * Real.exp (-(1 / (4 * k)) * sq x)

lemma wt_le_restDom (hk : 3 ≤ k) (hN : Even N) (hN0 : 0 < N) {ρ : ℝ} {x : Mat k}
    (h : |per x| ≤ k ! * Real.exp ((sq x - k ^ 2) / (2 * k) - ρ ^ 2 / (256 * k)))
    (q : |per x| ≤ k ! * Real.exp (sq x / (4 * k))) : wt N x ≤ restDom N k ρ x := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set A := (sq x - (k : ℝ) ^ 2) / (2 * k) with hA
  set g := ρ ^ 2 / (256 * (k : ℝ)) with hg
  have h' : |per x / k !| ≤ Real.exp (A - g) := by
    rw [abs_div, abs_of_pos F0, div_le_iff₀ F0, mul_comm]; exact h
  have q' : |per x / k !| ≤ Real.exp (sq x / (4 * k)) := by
    rw [abs_div, abs_of_pos F0, div_le_iff₀ F0, mul_comm]; exact q
  have : (per x / k !) ^ (M + 1) ≤ Real.exp (M * (A - g)) * Real.exp (sq x / (4 * k)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow, pow_succ, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h' M) q' (abs_nonneg _) (by positivity)
  unfold wt restDom
  rw [← hA, ← hg]
  refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  rw [hA]
  field_simp
  ring

lemma integrable_restDom (hk : 0 < k) (ρ : ℝ) : Integrable (restDom N k ρ) := by
  have kR : (0 : ℝ) < k := by exact_mod_cast hk
  exact (integrable_exp_sq (k := k) (b := 1 / (4 * k)) (by positivity)).const_mul _

lemma integral_restDom (ρ : ℝ) :
    ∫ x : Mat k, restDom N k ρ x =
      Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * k)) + k / 2) *
        Real.sqrt (4 * Real.pi * k) ^ (k * k) := by
  unfold restDom
  rw [integral_const_mul, integral_exp_sq]
  congr 3
  rw [div_div_eq_mul_div, div_one]
  ring_nf

/-! ## The sandwich -/

/-- Errors in the Laplace method. -/
def etaE (N k : ℕ) (ρ : ℝ) : ℝ := N * (40 * (Real.sqrt k * ρ) ^ 3)
def tailE (N k : ℕ) (ρ : ℝ) : ℝ :=
  Real.exp (-((N : ℝ) / 2 / 2 * hh k * ρ ^ 2)) * Real.sqrt 2 ^ (k * k)

lemma box1_bounds (hk : 3 ≤ k) (hN : Even N) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1) :
    Real.exp (-etaE N k ρ) * ((1 - tailE N k ρ) * Gc k (N / 2)) ≤ ∫ x in box1 k ρ, wt N x ∧
      ∫ x in box1 k ρ, wt N x ≤ Real.exp (etaE N k ρ) * Gc k (N / 2) := by
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have c0 : (0 : ℝ) < N / 2 := by positivity
  set g : Mat k → ℝ := fun U => Real.exp (-(N / 2 : ℝ) * Qf U) with hg
  have gi : Integrable g := integrable_Qf hk c0
  have gi' : Integrable fun x : Mat k => g (x - 1) := gi.comp_sub_right 1
  have ms : MeasurableSet (box1 k ρ) :=
    (isOpen_lt (continuous_sq.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have ms' : MeasurableSet {U : Mat k | sq U < ρ ^ 2} :=
    (isOpen_lt continuous_sq continuous_const).measurableSet
  have shift : ∫ x in box1 k ρ, g (x - 1) = ∫ U in {U : Mat k | sq U < ρ ^ 2}, g U := by
    rw [← integral_indicator ms, ← integral_indicator ms',
      ← integral_sub_right_eq_self (μ := volume)
        (Set.indicator {U : Mat k | sq U < ρ ^ 2} g) (1 : Mat k)]
    rfl
  have pt : ∀ x ∈ box1 k ρ, Real.exp (-etaE N k ρ) * g (x - 1) ≤ wt N x ∧
      wt N x ≤ Real.exp (etaE N k ρ) * g (x - 1) := by
    intro x hx
    obtain ⟨p, e⟩ := near_one hk hρ h (le_of_lt hx)
    have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have q0 := div_pos p F0
    have w : wt N x = Real.exp (N * Real.log (per x / k !) +
        -(N : ℝ) * ((sq x - k ^ 2) / (2 * k))) := by
      unfold wt
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log q0]
    have e1 := mul_le_mul_of_nonneg_left (abs_le.1 e).1 NR.le
    have e2 := mul_le_mul_of_nonneg_left (abs_le.1 e).2 NR.le
    rw [w, hg]
    unfold etaE
    constructor
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
  have split := integral_add_compl ms' gi
  have compl : {U : Mat k | sq U < ρ ^ 2}ᶜ = {U : Mat k | ρ ^ 2 ≤ sq U} := by
    ext U; simp
  have tl := tail_Qf (k := k) hk (c := N / 2) (ρ := ρ) c0
  rw [compl, integral_Qf hk] at split
  have inner_le : ∫ U in {U : Mat k | sq U < ρ ^ 2}, g U ≤ Gc k (N / 2) := by
    rw [← integral_Qf hk]
    exact setIntegral_le_integral gi (Filter.Eventually.of_forall fun x => Real.exp_nonneg _)
  have inner_ge : (1 - tailE N k ρ) * Gc k (N / 2) ≤
      ∫ U in {U : Mat k | sq U < ρ ^ 2}, g U := by
    unfold tailE
    have : ∫ U in {U : Mat k | ρ ^ 2 ≤ sq U}, g U ≤
        Real.exp (-((N : ℝ) / 2 / 2 * hh k * ρ ^ 2)) * Real.sqrt 2 ^ (k * k) *
          Gc k (N / 2) := tl
    linarith
  have wi := integrable_wt (k := k) hN hN0 (by omega)
  constructor
  · refine (mul_le_mul_of_nonneg_left (inner_ge.trans_eq shift.symm) (Real.exp_nonneg _)).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on (gi'.const_mul _).integrableOn wi.integrableOn ms
      fun x hx => (pt x hx).1
  · refine le_trans (setIntegral_mono_on wi.integrableOn (gi'.const_mul _).integrableOn ms
      fun x hx => (pt x hx).2) ?_
    rw [integral_const_mul, shift]
    exact mul_le_mul_of_nonneg_left inner_le (Real.exp_nonneg _)

lemma box_disjoint {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : 0 ≤ ρ) {σ τ : Fin k × Fin k → Bool} (h : σ ≠ τ) :
    Disjoint (box ρ σ) (box ρ τ) := by
  rw [Set.disjoint_left]
  intro x a b
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h
  have c : ∀ υ, x ∈ box ρ υ → |x p - sg υ p| < 1 := by
    intro υ hu
    have h1 : (x p - sg υ p) ^ 2 < ρ ^ 2 :=
      lt_of_le_of_lt (single_le_sum (f := fun p => (x - sg υ) p ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ p)) hu
    exact (abs_lt_of_sq_lt_sq h1 hρ).trans_le hρ1
  have c1 := abs_lt.1 (c σ a)
  have c2 := abs_lt.1 (c τ b)
  unfold sg at c1 c2
  cases hs : σ p <;> cases ht : τ p <;> simp [hs, ht] at c1 c2 hp <;> linarith [c1.1, c1.2, c2.1, c2.2]

def goodSet (m : ℕ) (ρ : ℝ) : Set (Mat (m + 1)) := ⋃ σ ∈ good m, box ρ σ

lemma measurableSet_goodSet (m : ℕ) (ρ : ℝ) : MeasurableSet (goodSet m ρ) :=
  Finset.measurableSet_biUnion _ fun σ _ => measurableSet_box ρ σ

lemma integral_goodSet {m : ℕ} (hN : Even N) (hN0 : 0 < N) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hρ : 0 ≤ ρ) :
    ∫ x in goodSet m ρ, wt N x = 2 ^ (2 * m + 1) * ∫ x in box1 (m + 1) ρ, wt N x := by
  have wi := integrable_wt (k := m + 1) hN hN0 (by omega)
  unfold goodSet
  rw [integral_biUnion_finset (good m) (fun σ _ => measurableSet_box ρ σ)
    (fun σ _ τ _ h => box_disjoint hρ1 hρ h) (fun σ _ => wi.integrableOn)]
  have : ∀ σ ∈ good m, ∫ x in box ρ σ, wt N x = ∫ x in box1 (m + 1) ρ, wt N x := by
    intro σ hσ
    obtain ⟨q, _, rfl⟩ := mem_image.1 hσ
    exact setIntegral_good hN hρ1 hρ _ _
  rw [sum_congr rfl this, sum_const, card_good, nsmul_eq_mul]
  push_cast
  ring

/-- Outside the good boxes `wt` is dominated by `restDom`. -/
lemma integral_rest {m : ℕ} (hm : 2 ≤ m) (hN : Even N) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * ((m + 1 : ℕ) : ℝ) ^ 3 * ρ ≤ 1) :
    ∫ x in (goodSet m ρ)ᶜ, wt N x ≤
      Real.exp (-((N : ℝ) - 1) * (ρ ^ 2 / (256 * ((m + 1 : ℕ) : ℝ))) + ((m + 1 : ℕ) : ℝ) / 2) *
        Real.sqrt (4 * Real.pi * ((m + 1 : ℕ) : ℝ)) ^ ((m + 1) * (m + 1)) := by
  have hk3 : 3 ≤ m + 1 := by omega
  rw [← integral_restDom (k := m + 1) (N := N) ρ]
  have wi := integrable_wt (k := m + 1) hN hN0 (by omega)
  have ri := integrable_restDom (N := N) (k := m + 1) (by omega) ρ
  refine le_trans (setIntegral_mono_on wi.integrableOn ri.integrableOn
    (measurableSet_goodSet m ρ).compl fun x hx => ?_)
    (setIntegral_le_integral ri (Filter.Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
  have hx' : ∀ e d : Fin (m + 1) → Bool, x ∉ box ρ (pat e d) := by
    intro e d c
    refine hx (Set.mem_iUnion₂.2 ⟨pat e d, ?_, c⟩)
    refine mem_image.2 ⟨(fun i => e i == d 0, fun j => d j.succ == d 0), mem_univ _, ?_⟩
    have dd : ∀ j : Fin (m + 1), (Fin.cons true (fun j : Fin m => d j.succ == d 0) :
        Fin (m + 1) → Bool) j = (d j == d 0) := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · rw [Fin.cons_succ]
    funext ⟨i, j⟩
    simp only [pat, dd]
    cases e i <;> cases d j <;> cases d 0 <;> rfl
  refine wt_le_restDom hk3 hN hN0 (rest_per hk3 hρ h hx') ?_
  have q := per_le_quarter (k := m + 1) hk3 (x := fun p => |x p|) (fun p => abs_nonneg _)
  rw [sq_abs'] at q
  exact (abs_per_le x).trans q

/-- `J = ∫ wt` against the Gaussian integral. -/
lemma J_bounds {m : ℕ} (hm : 2 ≤ m) (hN : Even N) (hN0 : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * ((m + 1 : ℕ) : ℝ) ^ 3 * ρ ≤ 1) :
    2 ^ (2 * m + 1) * (Real.exp (-etaE N (m + 1) ρ) *
        ((1 - tailE N (m + 1) ρ) * Gc (m + 1) (N / 2))) ≤ ∫ x : Mat (m + 1), wt N x ∧
      ∫ x : Mat (m + 1), wt N x ≤
        2 ^ (2 * m + 1) * (Real.exp (etaE N (m + 1) ρ) * Gc (m + 1) (N / 2)) +
          ∫ x in (goodSet m ρ)ᶜ, wt N x := by
  have hk3 : 3 ≤ m + 1 := by omega
  have ρ1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
      linarith
    exact (le_mul_of_one_le_left hρ.le h1).trans h
  have wi := integrable_wt (k := m + 1) hN hN0 (by omega)
  have s := integral_add_compl (measurableSet_goodSet m ρ) wi
  rw [integral_goodSet hN hN0 ρ1 hρ.le] at s
  obtain ⟨lo, hi⟩ := box1_bounds (k := m + 1) hk3 hN hN0 hρ.le h
  have r0 : 0 ≤ ∫ x in (goodSet m ρ)ᶜ, wt N x :=
    integral_nonneg fun x => wt_nonneg hN x
  have p : (0 : ℝ) ≤ 2 ^ (2 * m + 1) := by positivity
  have := mul_le_mul_of_nonneg_left lo p
  have := mul_le_mul_of_nonneg_left hi p
  constructor <;> linarith

/-! ## Asymptotic form of the errors -/

/-- Common hypotheses: `a = N^(1/200)` large and `k ≤ 2a`. -/
structure Regime (N k : ℕ) (a : ℝ) : Prop where
  big : 100000 ≤ a
  eqN : (N : ℝ) = a ^ 200
  k3 : 3 ≤ k
  ka : (k : ℝ) ≤ 2 * a

def rho (a : ℝ) : ℝ := (a ^ 80)⁻¹

variable {a : ℝ}

lemma Regime.a0 (R : Regime N k a) : 0 < a := lt_of_lt_of_le (by norm_num) R.big
lemma Regime.kR (R : Regime N k a) : (3 : ℝ) ≤ k := by exact_mod_cast R.k3
lemma Regime.rho0 (R : Regime N k a) : 0 < rho a := by
  have := R.a0
  unfold rho
  positivity

lemma Regime.small (R : Regime N k a) : 640 * (k : ℝ) ^ 3 * rho a ≤ 1 := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  unfold rho
  rw [← div_eq_mul_inv, div_le_one (pow_pos a0 _)]
  have h1 : (k : ℝ) ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ (by positivity) R.ka 3
  have h2 : (5120 : ℝ) ≤ a ^ 77 :=
    le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg a0.le 3)
  rw [← pow_add] at h3
  calc 640 * (k : ℝ) ^ 3 ≤ 640 * (2 * a) ^ 3 := by linarith
    _ = 5120 * a ^ 3 := by ring
    _ ≤ a ^ (77 + 3) := h3

set_option maxRecDepth 20000 in
lemma Regime.eta (R : Regime N k a) : etaE N k (rho a) ≤ 320 / a := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have s : Real.sqrt k ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h1 : Real.sqrt k * rho a ≤ 2 * a * rho a :=
    mul_le_mul_of_nonneg_right (s.trans R.ka) R.rho0.le
  have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) R.rho0.le) h1 3
  unfold etaE
  rw [R.eqN]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 40))
    (pow_nonneg a0.le _)).trans ?_
  have e : a ^ 200 * (40 * (2 * a * rho a) ^ 3) = 320 / a ^ 37 := by
    unfold rho
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_left (by norm_num) a0 (le_self_pow₀ a1 (by norm_num))

/-- `√2^(k²) ≤ exp (4 a²)`. -/
lemma Regime.two_pow (R : Regime N k a) {b : ℝ} (b0 : 0 ≤ b) (b2 : b ≤ 2) :
    b ^ (k * k) ≤ Real.exp (4 * a ^ 2) := by
  have h1 : b ≤ Real.exp 1 := b2.trans (by linarith [Real.add_one_le_exp (1:ℝ)])
  refine (pow_le_pow_left₀ b0 h1 _).trans ?_
  rw [← Real.exp_nat_mul, mul_one]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul R.ka R.ka (Nat.cast_nonneg k) (by have := R.a0; positivity)
  push_cast
  nlinarith

lemma Regime.tail (R : Regime N k a) : tailE N k (rho a) ≤ Real.exp (-a) := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have s2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have main : a ^ 39 / 16 ≤ (N : ℝ) / 2 / 2 * hh k * rho a ^ 2 := by
    have h1 : 1 / (4 * a) ≤ hh k := by
      refine le_trans ?_ (hh_ge R.k3)
      exact one_div_le_one_div_of_le (by positivity) (by linarith [R.ka])
    have e : a ^ 39 / 16 = a ^ 200 / 2 / 2 * (1 / (4 * a)) * rho a ^ 2 := by
      unfold rho
      field_simp
      ring
    rw [e, R.eqN]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (sq_nonneg _)
  have h39 : 80 * a ^ 2 ≤ a ^ 39 := by
    have h2 : (80 : ℝ) ≤ a ^ 37 :=
      le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg a)
    rwa [← pow_add] at h3
  unfold tailE
  refine (mul_le_mul_of_nonneg_left (R.two_pow (Real.sqrt_nonneg _) s2)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : a ≤ a ^ 2 := le_self_pow₀ a1 (by norm_num)
  linarith

/-- The complement of the good boxes is negligible, even at the scale `exp (-2 a^20)`. -/
lemma Regime.rest (R : Regime N k a) :
    Real.exp (-((N : ℝ) - 1) * (rho a ^ 2 / (256 * k)) + k / 2) *
        Real.sqrt (4 * Real.pi * k) ^ (k * k) ≤
      Real.exp (-(2 * a ^ 20)) * Gc k (N / 2) := by
  have a0 := R.a0
  have a1 : (1 : ℝ) ≤ a := le_trans (by norm_num) R.big
  have kR := R.kR
  have k0 : (0 : ℝ) < k := by positivity
  have NR : (0 : ℝ) < N := by rw [R.eqN]; positivity
  have π0 := Real.pi_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Gc_ge R.k3 _) (Real.exp_nonneg _))
  set s := Real.sqrt (Real.pi / (N / 2)) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have e1 : Real.sqrt (4 * Real.pi * k) = Real.sqrt (2 * k * N) * s := by
    rw [hs, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [e1, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have b : Real.sqrt (2 * k * N) ≤ Real.exp (203 * a) := by
    have h1 : 2 * (k : ℝ) * N ≤ a ^ 203 := by
      have h2 : (4 : ℝ) ≤ a ^ 2 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      rw [R.eqN]
      calc 2 * (k : ℝ) * a ^ 200 ≤ 2 * (2 * a) * a ^ 200 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith [R.ka]
        _ = 4 * a ^ 201 := by ring
        _ ≤ a ^ 2 * a ^ 201 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = a ^ 203 := by ring
    have h3 : (1 : ℝ) ≤ 2 * k * N := by
      have : (1 : ℝ) ≤ N := by rw [R.eqN]; exact one_le_pow₀ a1
      nlinarith
    have h4 : Real.sqrt (2 * k * N) ≤ 2 * k * N := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    refine h4.trans (h1.trans ?_)
    have : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    refine (pow_le_pow_left₀ a0.le this 203).trans_eq ?_
    rw [← Real.exp_nat_mul]
    norm_num
  have p : Real.sqrt (2 * k * N) ^ (k * k) ≤ Real.exp (812 * a ^ 3) := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) b _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul R.ka R.ka (Nat.cast_nonneg k) (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 203 * a by positivity)
    push_cast
    nlinarith
  refine (mul_le_mul_of_nonneg_left p (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have main : a ^ 39 / 1024 ≤ ((N : ℝ) - 1) * (rho a ^ 2 / (256 * k)) := by
    have h1 : a ^ 200 / 2 ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ a ^ 200 :=
        le_trans (le_trans (by norm_num) R.big) (le_self_pow₀ a1 (by norm_num))
      rw [R.eqN]; linarith
    have h2 : rho a ^ 2 / (256 * (2 * a)) ≤ rho a ^ 2 / (256 * k) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [R.ka])
    have e : a ^ 39 / 1024 = a ^ 200 / 2 * (rho a ^ 2 / (256 * (2 * a))) := by
      unfold rho
      field_simp
      ring
    rw [e]
    exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  have hk2 : (k : ℝ) / 2 ≤ a := by linarith [R.ka]
  have h39 : 2000000 * a ^ 20 ≤ a ^ 39 := by
    have h2 : (2000000 : ℝ) ≤ a ^ 19 := by
      have h3 : (100000 : ℝ) ^ 19 ≤ a ^ 19 := pow_le_pow_left₀ (by norm_num) R.big 19
      exact le_trans (by norm_num) h3
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg a0.le 20)
    rwa [← pow_add] at h3
  have h3 : a ^ 3 ≤ a ^ 20 := pow_le_pow_right₀ a1 (by norm_num)
  have h4 : a ≤ a ^ 20 := le_self_pow₀ a1 (by norm_num)
  linarith

/-! ## The ratio -/

/-- The claimed equivalent of `I_k`. -/
def target (N k : ℕ) : ℝ :=
  (k ! : ℝ) ^ N * ((N : ℝ) / (Real.exp 1 * k)) ^ ((N : ℝ) * k / 2) *
    (2 : ℝ) ^ ((k : ℝ) - 1 / 2) * (1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))

lemma ratio_eq {m : ℕ} (hm : 2 ≤ m) (hN : Even N) (hN0 : 0 < N) :
    Ik N (m + 1) / target N (m + 1) =
      (∫ x : Mat (m + 1), wt N x) / (2 ^ (2 * m + 1) * Gc (m + 1) (N / 2)) := by
  have hk3 : 3 ≤ m + 1 := by omega
  set k := m + 1 with hk
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have k0 : (0 : ℝ) < k := by positivity
  have NR : (0 : ℝ) < N := by exact_mod_cast hN0
  have mR : (k : ℝ) - 1 = m := by rw [hk]; push_cast; ring
  have π0 := Real.pi_pos
  have E := Ik_eq (k := k) hN hN0 (by omega)
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h0 := hh_pos hk3
  have p1 : ((N : ℝ) / (Real.exp 1 * k)) ^ ((N : ℝ) * k / 2) =
      Real.sqrt (N / k) ^ (k * N) * Real.exp (-((N : ℝ) * k / 2)) := by
    have e : (N : ℝ) / (Real.exp 1 * k) = (N / k) * Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp
    rw [e, Real.mul_rpow (div_nonneg NR.le k0.le) (Real.exp_nonneg _), ← Real.exp_mul]
    have q1 : ((N : ℝ) / k) ^ ((N : ℝ) * k / 2) = Real.sqrt (N / k) ^ (k * N) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (((N : ℝ) / k) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (div_nonneg NR.le k0.le)]
      congr 1
      push_cast; ring
    have q2 : -1 * ((N : ℝ) * k / 2) = -((N : ℝ) * k / 2) := by ring
    rw [q1, q2]
  have p2 : (2 : ℝ) ^ ((k : ℝ) - 1 / 2) = Real.sqrt 2 ^ (2 * m + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    rw [show (k : ℝ) = m + 1 by rw [← mR]; ring]
    push_cast; ring
  have p3 : (1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2)) =
      ((Real.sqrt k * Real.sqrt (hh k)) ^ (m * m))⁻¹ := by
    have e : 1 - 1 / ((k : ℝ) - 1) = k * hh k := by
      have k1 : (k : ℝ) - 1 ≠ 0 := by linarith
      unfold hh; field_simp; ring
    have kh : (0 : ℝ) ≤ k * hh k := (mul_pos k0 h0).le
    rw [e, ← Real.sqrt_mul k0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((k * hh k : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul kh, ← Real.rpow_neg kh, mR]
    congr 1
    push_cast; ring
  have G : Gc k (N / 2) =
      (Real.sqrt (2 / k) ^ (2 * m + 1) * Real.sqrt (hh k) ^ (m * m))⁻¹ *
        (Real.sqrt (2 * Real.pi) / Real.sqrt N) ^ (k * k) := by
    unfold Gc
    rw [det_Tm hk3]
    have e1 : 2 * k - 1 = 2 * m + 1 := by omega
    have e2 : k - 1 = m := by omega
    rw [e1, e2, ← Real.sqrt_div' _ NR.le]
    congr 3
    field_simp
  have kk : k * k = m * m + (2 * m + 1) := by rw [hk]; ring
  have two : (2 : ℝ) ^ (2 * m + 1) = (Real.sqrt 2 ^ (2 * m + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm (2 * m + 1), pow_mul, Real.sq_sqrt (by norm_num)]
  have c : Real.sqrt ((N : ℝ) / k) = Real.sqrt N / Real.sqrt k := Real.sqrt_div NR.le _
  have d : Real.sqrt (2 / (k : ℝ)) = Real.sqrt 2 / Real.sqrt k :=
    Real.sqrt_div (by norm_num) _
  have s1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have s3 : 0 < Real.sqrt k := Real.sqrt_pos.2 k0
  have s4 : 0 < Real.sqrt N := Real.sqrt_pos.2 NR
  have s5 : 0 < Real.sqrt (hh k) := Real.sqrt_pos.2 h0
  have I : Ik N k = Real.sqrt (N / k) ^ (k * N + k * k) * Real.exp (-((N : ℝ) * k / 2)) *
      (k ! : ℝ) ^ N * (∫ x : Mat k, wt N x) / Real.sqrt (2 * Real.pi) ^ (k * k) := by
    rw [eq_div_iff (pow_ne_zero _ s1.ne'), mul_comm]; exact E
  unfold target
  rw [p1, p2, p3, G, two, I]
  have q : Real.sqrt (N / k) ^ (k * N + k * k) =
      Real.sqrt (N / k) ^ (k * N) * (Real.sqrt N / Real.sqrt k) ^ (k * k) := by
    rw [pow_add, c]
  rw [q, d]
  set P := Real.sqrt (N / k) ^ (k * N)
  have P0 : P ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 (div_pos NR k0)).ne'
  set J := ∫ x : Mat k, wt N x
  rw [kk]
  simp only [div_pow, mul_pow, pow_add]
  have e1 : Real.sqrt k ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ s3.ne'
  field_simp

end

end OneFactorizations.GaussEstimate
