module

public import Spectre.Heavy.Sum

/-!
# The heavy triples
-/

@[expose] public section


namespace Spectre.Heavy

open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

/-- In a Latin rectangle a column and a symbol determine the row. -/
theorem sum_col_sym {h : List (Equiv.Perm (Fin n))} (rect : Intercalates.Rect h) (len : h.length = n / 1000)
    (j : Fin n) {f : Fin n → ℝ} (f0 : ∀ s, 0 ≤ f s) :
    ∑ r : Fin n, (if r.val < n / 1000 then f (Intercalates.row h r j) else 0) ≤ ∑ s, f s := by
  rw [← sum_filter, ← sum_image (s := univ.filter fun r : Fin n => r.val < n / 1000)
    (g := fun r : Fin n => Intercalates.row h r j) (f := f)]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => f0 s
  intro r hr r' hr' e
  have a := (mem_filter.1 (mem_coe.1 hr)).2
  have b := (mem_filter.1 (mem_coe.1 hr')).2
  by_contra ne
  exact Intercalates.row_ne rect (len ▸ a) (len ▸ b) (fun q => ne (Fin.ext q)) j e

/-- Outside the bad events the heavy sum is bounded. -/
theorem heavySum_le (hn : 0 < n) {h : List (Equiv.Perm (Fin n))} (rect : Intercalates.Rect h)
    (len : h.length = n / 1000) (good : ∀ i ∈ Icc 4 (top n), ¬Bad i (top n) h) {x y z : Fin n → ℝ}
    (hx : ∑ i, x i ^ 2 ≤ 1) (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1) : heavySum h x y z ≤ 1768 := by
  obtain ⟨a, ea⟩ : ∃ a : Fin n → ℕ, a = fun r => lev n (x r) := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b : Fin n → ℕ, b = fun r => lev n (y r) := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c : Fin n → ℕ, c = fun r => lev n (z r) := ⟨_, rfl⟩
  have ha : Adm a := ea ▸ adm_lev hx
  have hb : Adm b := eb ▸ adm_lev hy
  have hc : Adm c := ec ▸ adm_lev hz
  have X0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have Y0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have Z0 : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s1 : ∑ r : Fin n, (if r.val < n / 1000 then ∑ j, y j ^ 2 * z (Intercalates.row h r j) ^ 2 else 0) ≤ 1 := by
    have e : ∑ r : Fin n, (if r.val < n / 1000 then ∑ j, y j ^ 2 * z (Intercalates.row h r j) ^ 2 else 0) =
        ∑ j, y j ^ 2 * ∑ r : Fin n, if r.val < n / 1000 then z (Intercalates.row h r j) ^ 2 else 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [e]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sum_col_sym rect len j (f := fun s => z s ^ 2) fun s => sq_nonneg _) (sq_nonneg _)).trans ?_
    rw [← sum_mul]
    exact mul_le_one₀ hy Z0 hz
  have s2 : ∑ r : Fin n, (if r.val < n / 1000 then ∑ j, x r ^ 2 * z (Intercalates.row h r j) ^ 2 else 0) ≤ 1 := by
    have each : ∀ r : Fin n, (if r.val < n / 1000 then ∑ j, x r ^ 2 * z (Intercalates.row h r j) ^ 2 else 0) ≤
        x r ^ 2 * ∑ s, z s ^ 2 := by
      intro r
      split_ifs
      · rw [← mul_sum, Equiv.sum_comp (Intercalates.row h r) fun s => z s ^ 2]
      · positivity
    refine (sum_le_sum fun r _ => each r).trans ?_
    rw [← sum_mul]
    exact mul_le_one₀ hx Z0 hz
  have s3 : ∑ r : Fin n, (if r.val < n / 1000 then ∑ j, x r ^ 2 * y j ^ 2 else 0) ≤ 1 := by
    have each : ∀ r : Fin n, (if r.val < n / 1000 then ∑ j, x r ^ 2 * y j ^ 2 else 0) ≤ x r ^ 2 * ∑ s, y s ^ 2 := by
      intro r
      split_ifs
      · rw [← mul_sum]
      · positivity
    refine (sum_le_sum fun r _ => each r).trans ?_
    rw [← sum_mul]
    exact mul_le_one₀ hx Y0 hy
  have T : ∑ r : Fin n, (if r.val < n / 1000 then ∑ j, ∑ i ∈ Icc 4 (top n),
      kap n i * wt i (tr i a) (tr i b) (tr i c) r j (Intercalates.row h r j) else 0) ≤ 1756 := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_of_not_gt fun q =>
      good i hi ⟨_, tr_mem ha i, _, tr_mem hb i, _, tr_mem hc i, q⟩) (kap_nonneg n i)).trans (sum_lim hn ha hb hc))
    unfold tot
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [sum_comm]
      exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    · simp
  have each : ∀ r : Fin n, (if r.val < n / 1000 then ∑ j, (if 16 / (n : ℝ) < |x r * y j * z (Intercalates.row h r j)|
      then |x r * y j * z (Intercalates.row h r j)| else 0) else 0) ≤
      4 * ((if r.val < n / 1000 then ∑ j, y j ^ 2 * z (Intercalates.row h r j) ^ 2 else 0) +
        (if r.val < n / 1000 then ∑ j, x r ^ 2 * z (Intercalates.row h r j) ^ 2 else 0) +
        if r.val < n / 1000 then ∑ j, x r ^ 2 * y j ^ 2 else 0) +
      if r.val < n / 1000 then ∑ j, ∑ i ∈ Icc 4 (top n),
        kap n i * wt i (tr i a) (tr i b) (tr i c) r j (Intercalates.row h r j) else 0 := by
    intro r
    split_ifs
    · rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun j _ => triple_le hn ea eb ec ha r j _
    · simp
  unfold heavySum
  refine (sum_le_sum fun r _ => each r).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
  linarith

theorem heavyBound : HeavyBound := by
  refine ⟨1768, ?_⟩
  have up : Tendsto (fun n : ℕ => 4 / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 4
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ up
  · have := Schedules.Kern.E_mono (K := Intercalates.qKern n) (n := n / 1000) (h := []) (f := fun _ => (0 : ℝ))
      (g := fun h => if ∃ x y z : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ ∑ i, y i ^ 2 ≤ 1 ∧ ∑ i, z i ^ 2 ≤ 1 ∧
        1768 < heavySum h x y z then (1 : ℝ) else 0) fun _ _ => by split_ifs <;> norm_num
    rwa [Schedules.Kern.E_const] at this
  filter_upwards [eventually_ge_atTop 1000] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (Intercalates.E_mono_rect (T := n / 1000)
    (g := fun h => ∑ i ∈ Icc 4 (top n), if Bad i (top n) h then (1 : ℝ) else 0) (by omega) fun h len rect => ?_).trans ?_
  · have nn : ∀ i ∈ Icc 4 (top n), (0 : ℝ) ≤ if Bad i (top n) h then (1 : ℝ) else 0 :=
      fun i _ => by split_ifs <;> norm_num
    by_cases g : ∀ i ∈ Icc 4 (top n), ¬Bad i (top n) h
    · rw [if_neg]
      · exact sum_nonneg nn
      rintro ⟨x, y, z, hx, hy, hz, lt⟩
      exact absurd lt (not_lt.2 (heavySum_le (by omega) rect len g hx hy hz))
    · push Not at g
      obtain ⟨i, hi, b⟩ := g
      have := single_le_sum nn hi
      rw [if_pos b] at this
      refine le_trans ?_ this
      split_ifs <;> norm_num
  · rw [Schedules.Kern.E_sum]
    refine (sum_le_sum fun i hi => E_bad_le hn (I := top n) (by have := (mem_Icc.1 hi).1; omega)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have c : ((Icc 4 (top n)).card : ℝ) ≤ 4 * n := by
      have h : (Icc 4 (top n)).card ≤ 4 * n := by
        have : top n ≤ 4 * n := Nat.log_le_self 4 (4 * n)
        rw [Nat.card_Icc]; omega
      exact_mod_cast h
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
    field_simp

end Spectre.Heavy
