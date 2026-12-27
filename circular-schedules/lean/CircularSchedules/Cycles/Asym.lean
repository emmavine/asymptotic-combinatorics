module

public import CircularSchedules.Seq.Marginal
public import CircularSchedules.Kernel.Closing

/-! # Number of choices after a fixed number of rounds -/

@[expose] public section

namespace CircularSchedules.Cycles
open Finset Equiv Schedules Sequential Filter CircularSchedules.Seq Kernel
open scoped Classical Topology

noncomputable section

/-- For a fixed number `s` of rounds, `gg (2n) s → e^(-1/2)`. -/
lemma gg_tendsto (s : ℕ) : Tendsto (fun n : ℕ => gg (2 * n) s) atTop (𝓝 (Real.exp (-(1 / 2)))) := by
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp cast
  -- both bounds are of the form `(1 - (2n + t)⁻¹)^n`
  have base : ∀ t : ℝ, Tendsto (fun n : ℕ => (1 - ((2 * n : ℝ) + t)⁻¹) ^ n) atTop (𝓝 (Real.exp (-(1 / 2)))) := by
    intro t
    have h1 := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n : ℕ => -((2 * n : ℝ) + t)⁻¹) (t := -(1 / 2)) (by
      have h2 : Tendsto (fun n : ℕ => -(2 + t * (n : ℝ)⁻¹)⁻¹) atTop (𝓝 (-(2 + t * 0)⁻¹)) :=
        ((inv.const_mul t).const_add 2).inv₀ (by norm_num) |>.neg
      have e : -(2 + t * 0)⁻¹ = (-(1 / 2) : ℝ) := by norm_num
      rw [e] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show (2 * n : ℝ) + t = n * (2 + t * (n : ℝ)⁻¹) by field_simp, mul_inv, mul_neg, ← mul_assoc, mul_inv_cancel₀ n0, one_mul])
    refine h1.congr fun n => by rw [sub_eq_add_neg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (base (-(1 + s))) (base 2) ?_ ?_
  · filter_upwards [eventually_ge_atTop (s + 2)] with n hn
    have hj : ((2 * n - 1 - s : ℕ) : ℝ) = 2 * n + -(1 + s) := by
      rw [show 2 * n - 1 - s = 2 * n - (1 + s) by omega, Nat.cast_sub (by omega)]; push_cast; ring
    have j2 : (2 : ℝ) ≤ ((2 * n - 1 - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n - 1 - s)
    unfold gg
    rw [show 2 * n / 2 = n by omega, ← hj]
    calc _ = ∏ _i ∈ range n, (1 - ((2 * n - 1 - s : ℕ) : ℝ)⁻¹) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod₀ (fun i _ => by
            have : ((2 * n - 1 - s : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            linarith) fun i _ => by
          unfold ww
          have : 0 ≤ ((2 * i : ℕ) : ℝ) / ((2 * n - 1 - s : ℕ) : ℝ) := by positivity
          have := inv_anti₀ (by linarith : (0 : ℝ) < ((2 * n - 1 - s : ℕ) : ℝ))
            (le_add_of_nonneg_right this : ((2 * n - 1 - s : ℕ) : ℝ) ≤ _)
          linarith
  · filter_upwards [eventually_ge_atTop (2 * s + 4)] with n hn
    have hj : ((2 * n - 1 - s : ℕ) : ℝ) ≤ 2 * n - 1 := by
      have : ((2 * n - 1 - s : ℕ) : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have q : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [q] at this
    have jn : (n : ℝ) ≤ ((2 * n - 1 - s : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n - 1 - s)
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold gg
    rw [show 2 * n / 2 = n by omega]
    calc _ ≤ ∏ _i ∈ range n, (1 - ((2 * n : ℝ) + 2)⁻¹) := prod_le_prod₀ (fun i _ => by
            linarith [ww_ge (j := 2 * n - 1 - s) (i := i) (by omega)]) fun i hi => by
          unfold ww
          have i1 : ((2 * i : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by have := mem_range.1 hi; omega : 2 * i ≤ 2 * n)
          have : ((2 * i : ℕ) : ℝ) / ((2 * n - 1 - s : ℕ) : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have h0 : 0 ≤ ((2 * i : ℕ) : ℝ) / ((2 * n - 1 - s : ℕ) : ℝ) := by positivity
          have := inv_anti₀ (by linarith : (0 : ℝ) < ((2 * n - 1 - s : ℕ) : ℝ) + ((2 * i : ℕ) : ℝ) / ((2 * n - 1 - s : ℕ) : ℝ))
            (by linarith : ((2 * n - 1 - s : ℕ) : ℝ) + ((2 * i : ℕ) : ℝ) / ((2 * n - 1 - s : ℕ) : ℝ) ≤ 2 * n + 2)
          linarith
      _ = _ := by rw [prod_const, card_range]

lemma nxt_zero (n : ℕ) : nxt (N := 2 * n) (m := 0) Fin.elim0 = Om0 n := by
  ext a; rw [mem_nxt, mem_Om0]; simp

/-- The limit number of choices after `r` rounds. -/
def Z (n r : ℕ) : ℝ := (Om0 n).card * Real.exp (-(1 / 2)) ^ r

lemma Z_succ (n r : ℕ) : Z n (r + 1) = Z n r * Real.exp (-(1 / 2)) := by unfold Z; rw [pow_succ, mul_assoc]

lemma Om0_pos {n : ℕ} (hn : 1000000 ≤ n) : 0 < (Om0 n).card := by
  have := zz_pos (N := 2 * n) (n := n) (by omega) rfl (t := 0) (by omega)
  unfold zz at this
  rw [nxt_zero, prod_range_zero, mul_one] at this
  exact_mod_cast this

/-- **After a fixed number of rounds the number of choices is `(1 + o(1)) Z n r`.** -/
theorem nxt_asym (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1000000 ≤ n ∧
    ∀ ρ : Fin r → Perm (Fin (2 * n)), IsSchedule ρ → |((nxt ρ).card : ℝ) - Z n r| ≤ ε * Z n r := by
  have xl : Tendsto (fun n : ℕ => xx (2 * n) r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 10000 * (r + 1 : ℝ) * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 (10000 * (r + 1 : ℝ) * 0 ^ 2)) :=
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2).const_mul _
    rw [show 10000 * (r + 1 : ℝ) * 0 ^ 2 = 0 by ring] at h1
    refine h1.congr fun n => ?_
    unfold xx; push_cast
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp; ring
  have pl : Tendsto (fun n : ℕ => ∏ s ∈ range r, gg (2 * n) s) atTop (𝓝 (Real.exp (-(1 / 2)) ^ r)) := by
    have := tendsto_finsetProd (range r) fun s _ => gg_tendsto s
    rwa [prod_const, card_range] at this
  set E := Real.exp (-(1 / 2)) ^ r with hE
  have E0 : 0 < E := by positivity
  have lo : Tendsto (fun n : ℕ => (∏ s ∈ range r, gg (2 * n) s) * (1 - xx (2 * n) r) ^ r) atTop (𝓝 E) := by
    have := pl.mul ((xl.const_sub 1).pow r)
    simpa using this
  have hi : Tendsto (fun n : ℕ => (∏ s ∈ range r, gg (2 * n) s) * (1 + xx (2 * n) r) ^ r) atTop (𝓝 E) := by
    have := pl.mul ((xl.const_add 1).pow r)
    simpa using this
  have e1 := lo.eventually (lt_mem_nhds (by nlinarith : (1 - ε) * E < E))
  have e2 := hi.eventually (gt_mem_nhds (by nlinarith : E < (1 + ε) * E))
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (e1.and (e2.and ((xl.eventually (gt_mem_nhds one_pos)).and
    (eventually_ge_atTop (max 1000000 (1000 * (r + 1)))))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h n hn
  have h5 : 1000000 ≤ n := (le_max_left _ _).trans h4
  have h6 : 1000 * (r + 1) ≤ n := (le_max_right _ _).trans h4
  refine ⟨h5, fun ρ hρ => ?_⟩
  obtain ⟨a, b⟩ := nxt_card (N := 2 * n) (n := n) (l := r) rfl (by omega) (by omega) h3.le r le_rfl ρ hρ
  have O0 : (0 : ℝ) < (Om0 n).card := by exact_mod_cast Om0_pos h5
  unfold zz at a b
  rw [nxt_zero] at a b
  unfold Z
  have a' := mul_le_mul_of_nonneg_left h1.le O0.le
  have b' := mul_le_mul_of_nonneg_left h2.le O0.le
  rw [mul_assoc] at a b
  have k1 : ((Om0 n).card : ℝ) * ((1 - ε) * E) = (Om0 n).card * E - ε * ((Om0 n).card * E) := by ring
  have k2 : ((Om0 n).card : ℝ) * ((1 + ε) * E) = (Om0 n).card * E + ε * ((Om0 n).card * E) := by ring
  rw [k1] at a'; rw [k2] at b'
  exact abs_le.2 ⟨by linarith, by linarith⟩

end
end CircularSchedules.Cycles
