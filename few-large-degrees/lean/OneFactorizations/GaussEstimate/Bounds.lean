module

public import OneFactorizations.GaussEstimate.Gauss

@[expose] public section

/-!
# Pointwise bounds for the permanent
-/

namespace OneFactorizations.GaussEstimate

open Finset Equiv
open scoped Nat

noncomputable section

variable {k : ℕ}

lemma per_smul (c : ℝ) (x : Mat k) : per (c • x) = c ^ k * per x := by
  unfold per
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  unfold tp
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

lemma sq_smul (c : ℝ) (x : Mat k) : sq (c • x) = c ^ 2 * sq x := by
  unfold sq
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma abs_per_le (x : Mat k) : |per x| ≤ per fun p => |x p| := by
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun σ _ => ?_)
  exact abs_prod _ _

lemma sq_abs' (x : Mat k) : sq (fun p => |x p|) = sq x :=
  sum_congr rfl fun p _ => sq_abs _

lemma sq_one_add (U : Mat k) : sq (1 + U) = (k : ℝ) ^ 2 + 2 * tot U + sq U := by
  have e : ∀ p : Fin k × Fin k, (1 + U) p ^ 2 = 1 + 2 * U p + U p ^ 2 := by
    intro p
    simp only [Pi.add_apply, Pi.one_apply]
    ring
  unfold sq tot
  simp only [e, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    ← mul_sum, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- Expansion of `log per` in the ball of radius `ρ` around the all-ones matrix. -/
lemma near_one (hk : 3 ≤ k) {x : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1)
    (hx : sq (x - 1) ≤ ρ ^ 2) :
    0 < per x ∧ |Real.log (per x / k !) - (sq x - k ^ 2) / (2 * k) + Qf (x - 1) / 2| ≤
      40 * (Real.sqrt k * ρ) ^ 3 := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have s1 : Real.sqrt k ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have s2 : Real.sqrt k * ρ ≤ 1 / 10 := by
    have h1 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_right (s1.trans h1) hρ
    nlinarith
  obtain ⟨p, e⟩ := local_expansion (by omega : 2 ≤ k) (x - 1) hρ hx s2
  have x1 : (1 : Mat k) + (x - 1) = x := by abel
  rw [x1] at p e
  refine ⟨p, ?_⟩
  have s := sq_one_add (x - 1)
  rw [x1] at s
  have : (2 * tot (x - 1) + sq (x - 1)) / (2 * k) = (sq x - k ^ 2) / (2 * k) := by
    rw [s]; ring
  rw [this] at e
  have : Real.log (per x / k !) - (sq x - k ^ 2) / (2 * k) + Qf (x - 1) / 2 =
      Real.log (per x / k !) - ((sq x - k ^ 2) / (2 * k) - Qf (x - 1) / 2) := by ring
  rw [this]
  exact e

lemma per_le_near (hk : 3 ≤ k) {x : Mat k} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1)
    (hx : sq (x - 1) = ρ ^ 2) (hs : sq x = (k : ℝ) ^ 2) :
    per x ≤ k ! * Real.exp (-(ρ ^ 2 / (16 * k))) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  obtain ⟨p, e⟩ := near_one hk hρ h hx.le
  rw [hs, sub_self, zero_div, sub_zero] at e
  have e' := (abs_le.1 e).2
  have q := (mul_le_mul_of_nonneg_right (hh_ge hk) (sq_nonneg ρ)).trans (hx ▸ Qf_ge hk (x - 1))
  have cube : 40 * (Real.sqrt k * ρ) ^ 3 ≤ 3 * (ρ ^ 2 / (16 * k)) := by
    have s1 : Real.sqrt k ^ 3 ≤ k ^ 2 := by
      have a : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by positivity)
      have b : Real.sqrt k ≤ k := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ k)
      calc Real.sqrt k ^ 3 = Real.sqrt k ^ 2 * Real.sqrt k := by ring
        _ = k * Real.sqrt k := by rw [a]
        _ ≤ k ^ 2 := by nlinarith
    rw [mul_pow, mul_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right s1 (by positivity : (0:ℝ) ≤ 640 * k * ρ ^ 3)
    have := mul_le_mul_of_nonneg_right h (sq_nonneg ρ)
    nlinarith
  have q' : ρ ^ 2 / (4 * k) ≤ Qf (x - 1) / 2 := by
    have : ρ ^ 2 / (4 * k) = (1 / (2 * k) * ρ ^ 2) / 2 := by ring
    rw [this]; linarith
  have : ρ ^ 2 / (4 * k) = 4 * (ρ ^ 2 / (16 * k)) := by ring
  have le : Real.log (per x / k !) ≤ -(ρ ^ 2 / (16 * k)) := by linarith
  rw [Real.log_le_iff_le_exp (div_pos p F0), div_le_iff₀ F0] at le
  linarith

lemma per_le_sphere_far (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1) (hs : sq x = (k : ℝ) ^ 2) (hf : ρ ^ 2 ≤ sq (x - 1)) :
    per x ≤ k ! * Real.exp (-(ρ ^ 2 / (16 * k))) := by
  obtain ⟨y, _, ys, yr, le⟩ := exists_sphere (by omega : 0 < k) hρ hx hs hf
  exact le.trans (per_le_near hk hρ.le h yr ys)

lemma per_le_sphere (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) (hs : sq x = (k : ℝ) ^ 2) :
    per x ≤ k ! := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set ρ : ℝ := (640 * (k : ℝ) ^ 3)⁻¹ with hρ
  have ρ0 : 0 < ρ := by positivity
  have h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1 := by
    rw [hρ, mul_inv_cancel₀ (by positivity)]
  have le1 : ∀ t : ℝ, 0 ≤ t → (k ! : ℝ) * Real.exp (-(t ^ 2 / (16 * k))) ≤ k ! := by
    intro t _
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ t ^ 2 / (16 * k) := by positivity
    linarith
  rcases le_total (ρ ^ 2) (sq (x - 1)) with c | c
  · exact (per_le_sphere_far hk hx ρ0 h hs c).trans (le1 ρ ρ0.le)
  · set t := Real.sqrt (sq (x - 1)) with ht
    have t2 : t ^ 2 = sq (x - 1) := Real.sq_sqrt (sq_nonneg' _)
    have tρ : t ≤ ρ := by
      rw [ht, Real.sqrt_le_left ρ0.le]; exact c
    have h' : 640 * (k : ℝ) ^ 3 * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left tρ (by positivity)).trans h
    exact (per_le_near hk (Real.sqrt_nonneg _) h' t2.symm hs).trans (le1 t (Real.sqrt_nonneg _))

/-- Reduction to the sphere of radius `k`. -/
lemma radial (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) (hne : sq x ≠ 0) :
    ∃ r : ℝ, ∃ y : Mat k, 0 < r ∧ (∀ p, 0 ≤ y p) ∧ sq y = (k : ℝ) ^ 2 ∧ x = r • y := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have s0 : 0 < sq x := lt_of_le_of_ne (sq_nonneg' _) hne.symm
  set r := Real.sqrt (sq x) / k with hr
  have r0 : 0 < r := div_pos (Real.sqrt_pos.2 s0) (by positivity)
  refine ⟨r, r⁻¹ • x, r0, fun p => ?_, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.2 r0.le) (hx p)
  · rw [sq_smul, hr, inv_pow, div_pow, Real.sq_sqrt s0.le]
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [smul_inv_smul₀ r0.ne']

lemma eq_zero_of_sq {x : Mat k} (h : sq x = 0) : x = 0 := by
  funext p
  have := (sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (x p)).1 h p (mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

lemma per_zero (hk : 0 < k) : per (0 : Mat k) = 0 := by
  have := per_smul (k := k) 0 0
  rwa [zero_smul, zero_pow hk.ne', zero_mul] at this

/-- A bound which is integrable against the weight. -/
lemma per_le_quarter (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) :
    per x ≤ k ! * Real.exp (sq x / (4 * k)) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases h0 : sq x = 0
  · rw [eq_zero_of_sq h0, per_zero (by omega)]; positivity
  obtain ⟨r, y, r0, y0, ys, rfl⟩ := radial hk hx h0
  rw [per_smul, sq_smul, ys]
  have lg : Real.log r ≤ r ^ 2 / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < r ^ 2 / 2 by positivity)
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    push_cast at h1
    linarith
  have rk : r ^ k ≤ Real.exp (r ^ 2 * k ^ 2 / (4 * k)) := by
    have e : r ^ 2 * (k:ℝ) ^ 2 / (4 * k) = k * (r ^ 2 / 4) := by
      have : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    exact mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg _)
  calc r ^ k * per y ≤ r ^ k * k ! :=
        mul_le_mul_of_nonneg_left (per_le_sphere hk y0 ys) (by positivity)
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left rk (by positivity)

lemma per_le_radial (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) :
    per x ≤ k ! * Real.exp ((sq x - k ^ 2) / (2 * k)) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases h0 : sq x = 0
  · rw [eq_zero_of_sq h0, per_zero (by omega)]; positivity
  obtain ⟨r, y, r0, y0, ys, rfl⟩ := radial hk hx h0
  rw [per_smul, sq_smul, ys]
  have rk : r ^ k ≤ Real.exp ((r ^ 2 * k ^ 2 - k ^ 2) / (2 * k)) := by
    have e : (r ^ 2 * (k:ℝ) ^ 2 - k ^ 2) / (2 * k) = k * ((r ^ 2 - 1) / 2) := by
      have : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (Real.log_le_sub_one_of_pos r0).trans ?_
    nlinarith [sq_nonneg (r - 1)]
  calc r ^ k * per y ≤ r ^ k * k ! :=
        mul_le_mul_of_nonneg_left (per_le_sphere hk y0 ys) (by positivity)
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left rk (by positivity)

lemma per_le_far (hk : 3 ≤ k) {x : Mat k} (hx : ∀ p, 0 ≤ x p) {ρ : ℝ} (hρ : 0 < ρ)
    (h : 640 * (k : ℝ) ^ 3 * ρ ≤ 1) (hf : ρ ^ 2 ≤ sq (x - 1)) :
    per x ≤ k ! * Real.exp ((sq x - k ^ 2) / (2 * k) - ρ ^ 2 / (256 * k)) := by
  have kR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by positivity
  have ρ1 : ρ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 640 * (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    exact (le_mul_of_one_le_left hρ.le h1).trans h
  by_cases h0 : sq x = 0
  · rw [eq_zero_of_sq h0, per_zero (by omega)]; positivity
  obtain ⟨r, y, r0, y0, ys, e⟩ := radial hk hx h0
  have sx : sq x = r ^ 2 * k ^ 2 := by rw [e, sq_smul, ys]
  have px : per x = r ^ k * per y := by rw [e, per_smul]
  have F0 : (0 : ℝ) ≤ k ! := by positivity
  have A : (sq x - k ^ 2) / (2 * k) = k * (r - 1) + k * (r - 1) ^ 2 / 2 := by
    rw [sx]; field_simp; ring
  have rk : r ^ k ≤ Real.exp (k * (r - 1)) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos r0) (Nat.cast_nonneg _)
  have gap : ρ ^ 2 / (256 * k) ≤ k * (r - 1) ^ 2 / 2 ∨ (ρ / 4) ^ 2 ≤ sq (y - 1) := by
    by_contra c
    rw [not_or, not_le, not_le] at c
    obtain ⟨c1, c2⟩ := c
    have c3 : (k * (r - 1)) ^ 2 < (ρ / 8) ^ 2 := by
      rw [div_lt_div_iff₀ two_pos (by positivity)] at c1
      nlinarith
    have c4 : |r - 1| ≤ 1 / 4 := by
      have : (r - 1) ^ 2 ≤ (1 / 4) ^ 2 := by
        have : (r - 1) ^ 2 ≤ (k * (r - 1)) ^ 2 := by
          rw [mul_pow]
          exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
        have : (ρ / 8) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        linarith
      exact abs_le_of_sq_le_sq this (by norm_num)
    have r2 : r ^ 2 ≤ (5 / 4) ^ 2 :=
      pow_le_pow_left₀ r0.le (by have := (abs_le.1 c4).2; linarith) 2
    have split : sq (x - 1) ≤ 2 * r ^ 2 * sq (y - 1) + 2 * (k * (r - 1)) ^ 2 := by
      have c5 : 2 * (k * (r - 1)) ^ 2 = ∑ _p : Fin k × Fin k, 2 * (r - 1) ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [c5]
      unfold sq
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      have : (x - 1) p = r * (y - 1) p + (r - 1) := by
        rw [e]; simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
      rw [this]
      nlinarith [sq_nonneg (r * (y - 1) p - (r - 1))]
    have m := mul_le_mul r2 c2.le (sq_nonneg' _) (by positivity)
    have := pow_pos hρ 2
    nlinarith
  rw [px, show (k ! : ℝ) * Real.exp ((sq x - k ^ 2) / (2 * k) - ρ ^ 2 / (256 * k)) =
    Real.exp (k * (r - 1)) *
      (k ! * Real.exp (k * (r - 1) ^ 2 / 2 - ρ ^ 2 / (256 * k))) by
    rw [A, mul_left_comm, ← Real.exp_add]; congr 2; ring]
  have py : 0 ≤ per y := sum_nonneg fun σ _ => prod_nonneg fun i _ => y0 _
  refine mul_le_mul rk ?_ py (Real.exp_nonneg _)
  rcases gap with g | g
  · exact (per_le_sphere hk y0 ys).trans
      (le_mul_of_one_le_right F0 (Real.one_le_exp (by linarith)))
  · have h' : 640 * (k : ℝ) ^ 3 * (ρ / 4) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h
    refine (per_le_sphere_far hk y0 (by positivity) h' ys g).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) F0)
    have : (ρ / 4) ^ 2 / (16 * k) = ρ ^ 2 / (256 * k) := by ring
    have : 0 ≤ (k : ℝ) * (r - 1) ^ 2 / 2 := by positivity
    linarith

/-! ## Cancellation for sign patterns which are not of rank one -/

lemma abs_add_of_neg {a b : ℝ} (h : a * b < 0) (ha : 1 / 2 ≤ |a|) (hb : 1 / 2 ≤ |b|) :
    |a + b| ≤ |a| + |b| - 1 := by
  rcases mul_neg_iff.1 h with ⟨a0, b0⟩ | ⟨a0, b0⟩
  · rw [abs_of_pos a0] at ha ⊢
    rw [abs_of_neg b0] at hb ⊢
    rw [abs_le]; constructor <;> linarith
  · rw [abs_of_neg a0] at ha ⊢
    rw [abs_of_pos b0] at hb ⊢
    rw [abs_le]; constructor <;> linarith

lemma cancel (hk : 2 ≤ k) {x : Mat k} {ρ : ℝ} (h : (k : ℝ) * ρ ≤ 1 / 2) (hρ : 0 ≤ ρ)
    (hx : ∀ p, |(|x p|) - 1| ≤ ρ) {i i' j j' : Fin k} (hi : i ≠ i') (hj : j ≠ j')
    (neg : x (i, j) * x (i', j') * (x (i, j') * x (i', j)) < 0) :
    |per x| ≤ (per fun p => |x p|) - (k ! : ℝ) / (k * (k - 1)) := by
  set y : Mat k := fun p => |x p| with hy
  have kR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ρ1 : ρ ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right kR hρ
    linarith
  have y1 : ∀ p, 1 - ρ ≤ y p := fun p => by
    have h1 := (abs_le.1 (hx p)).1
    change 1 - ρ ≤ |x p|
    linarith
  have half : ∀ σ : Perm (Fin k), 1 / 2 ≤ tp y σ := by
    intro σ
    have b := one_add_mul_le_pow (a := -ρ) (by linarith) k
    have : (1 - ρ) ^ k ≤ tp y σ := by
      unfold tp
      rw [show (1 - ρ) ^ k = ∏ _i : Fin k, (1 - ρ) by
        rw [prod_const, card_univ, Fintype.card_fin]]
      exact prod_le_prod₀ (fun _ _ => by linarith) fun i _ => y1 _
    rw [← sub_eq_add_neg] at b
    linarith
  have ab : ∀ σ : Perm (Fin k), |tp x σ| = tp y σ := fun σ => abs_prod _ _
  set A := univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j' with hA
  set B := univ.filter fun σ : Perm (Fin k) => σ i = j' ∧ σ i' = j with hB
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro σ a b
    rw [hA, mem_filter] at a
    rw [hB, mem_filter] at b
    exact hj (a.2.1.symm.trans b.2.1)
  have AB : ∀ f : Perm (Fin k) → ℝ, ∑ σ, f σ =
      ∑ σ ∈ A, (f σ + f (σ * swap i i')) + ∑ σ ∈ (A ∪ B)ᶜ, f σ := by
    intro f
    have eB : ∑ σ ∈ B, f σ = ∑ σ ∈ A, f (σ * swap i i') := by
      symm
      refine sum_equiv (Equiv.mulRight (swap i i')) (fun σ => ?_) (fun _ _ => rfl)
      rw [hA, hB, mem_filter, mem_filter]
      simp only [mem_univ, true_and, coe_mulRight, Perm.mul_apply, swap_apply_left,
        swap_apply_right]
      exact and_comm
    rw [← sum_add_sum_compl (A ∪ B), sum_union dis, eB, sum_add_distrib]
  have key : ∀ σ ∈ A, |tp x σ + tp x (σ * swap i i')| ≤
      (tp y σ + tp y (σ * swap i i')) - 1 := by
    intro σ hσ
    rw [hA, mem_filter] at hσ
    obtain ⟨-, s1, s2⟩ := hσ
    rw [← ab, ← ab]
    refine abs_add_of_neg ?_ (ab σ ▸ half σ) (ab _ ▸ half _)
    have split : ∀ τ : Perm (Fin k), tp x τ =
        x (i, τ i) * x (i', τ i') * ∏ a ∈ (univ.erase i).erase i', x (a, τ a) := by
      intro τ
      unfold tp
      rw [← mul_prod_erase univ (fun a => x (a, τ a)) (mem_univ i),
        ← mul_prod_erase (univ.erase i) (fun a => x (a, τ a))
          (mem_erase.2 ⟨hi.symm, mem_univ _⟩), mul_assoc]
    set R := ∏ a ∈ (univ.erase i).erase i', x (a, σ a) with hR
    have sw : ∏ a ∈ (univ.erase i).erase i', x (a, (σ * swap i i') a) = R := by
      refine prod_congr rfl fun a ha => ?_
      simp only [mem_erase] at ha
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha.2.1 ha.1]
    have si : (σ * swap i i') i = σ i' := by simp
    have si' : (σ * swap i i') i' = σ i := by simp
    have e : tp x σ * tp x (σ * swap i i') =
        x (i, j) * x (i', j') * (x (i, j') * x (i', j)) * R ^ 2 := by
      rw [split σ, split (σ * swap i i'), sw, si, si', s1, s2]
      ring
    have R0 : R ≠ 0 := by
      refine prod_ne_zero_iff.2 fun a _ e => ?_
      have := y1 (a, σ a)
      rw [hy] at this
      simp only [e, abs_zero] at this
      linarith
    rw [e]
    exact mul_neg_of_neg_of_pos neg (by positivity)
  have card : (A.card : ℝ) = (k ! : ℝ) / (k * (k - 1)) := by
    have := card_two_values hi hj
    rw [← hA] at this
    have k1 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [eq_div_iff (mul_ne_zero (by positivity) k1)]
    have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← h1]
    exact_mod_cast this
  have px : per x = ∑ σ, tp x σ := rfl
  have py : per y = ∑ σ, tp y σ := rfl
  rw [px, py, AB (tp x), AB (tp y)]
  refine (abs_add_le _ _).trans ?_
  have h1 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum key)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card] at h1
  have h2 : |∑ σ ∈ (A ∪ B)ᶜ, tp x σ| ≤ ∑ σ ∈ (A ∪ B)ᶜ, tp y σ :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun σ _ => ab σ)
  linarith

end

end OneFactorizations.GaussEstimate
