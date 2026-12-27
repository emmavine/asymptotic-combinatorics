module

public import Schedules.Martingale

@[expose] public section

/-!
# General lemmas: real inequalities, alternating sums, events of a finite process, elementary asymptotics
-/

namespace Schedules

section

open Finset Equiv

/-- An alternating sum vanishes when the function ignores one element. -/
theorem alt_sum_zero {α : Type*} [DecidableEq α] {H : Finset α} {i : α} (hi : i ∈ H) (f : Finset α → ℝ)
    (hf : ∀ S ⊆ H.erase i, f (insert i S) = f S) : ∑ S ∈ H.powerset, (-1 : ℝ) ^ (H \ S).card * f S = 0 := by
  have e : H = insert i (H.erase i) := (insert_erase hi).symm
  have ni : i ∉ H.erase i := notMem_erase i H
  conv_lhs => arg 1; rw [e]
  rw [sum_powerset_insert ni, ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have sub := mem_powerset.1 hS
  have niS : i ∉ S := fun q => ni (sub q)
  have c1 : (H \ S).card = (H \ insert i S).card + 1 := by
    have : H \ S = insert i (H \ insert i S) := by
      ext x
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨a, b⟩
        by_cases q : x = i
        · exact Or.inl q
        · exact Or.inr ⟨a, fun c => c.elim q b⟩
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨hi, niS⟩
        · exact ⟨a, fun c => b (Or.inr c)⟩
    rw [this, card_insert_of_notMem]
    simp
  rw [c1, hf S sub, pow_succ]; ring

end

open Finset Equiv Filter
open scoped Topology

variable {N : ℕ}

/-- From `j (s' - s)` to the ratio of two edge probabilities. -/
theorem eta_bound {N j s s' δ q D σ M : ℝ} (hN : 10000000000 ≤ N) (hj : 998 / 1000 * N ≤ j)
    (hs : s ≤ 1 / 100) (hD : |j * (s' - s) - δ * (1 - q)| ≤ D) (hσ : |δ * (s - q)| ≤ σ)
    (hM : (D + σ) * (102 / 100) ≤ M) : |(s' - s) / (1 - s) - δ / j| ≤ M / N := by
  have hN0 : 0 < N := by linarith
  have hj0 : 0 < j := by linarith
  have h1 : 0 < 1 - s := by linarith
  have e : (s' - s) / (1 - s) - δ / j = (j * (s' - s) - δ * (1 - q) + δ * (s - q)) / (j * (1 - s)) := by
    have := h1.ne'
    have := hj0.ne'
    field_simp
    ring
  have num : |j * (s' - s) - δ * (1 - q) + δ * (s - q)| ≤ D + σ := (abs_add_le _ _).trans (add_le_add hD hσ)
  have den : (100 / 102) * N ≤ j * (1 - s) := by
    have := mul_le_mul hj (show 99 / 100 ≤ 1 - s by linarith) (by norm_num) hj0.le
    linarith
  have den0 : 0 < j * (1 - s) := mul_pos hj0 h1
  rw [e, abs_div, abs_of_pos den0, div_le_div_iff₀ den0 hN0]
  have T0 : 0 ≤ D + σ := (abs_nonneg _).trans num
  have h2 := mul_le_mul_of_nonneg_right num hN0.le
  have h3 := mul_le_mul_of_nonneg_right hM den0.le
  have h4 := mul_le_mul_of_nonneg_left den T0
  nlinarith

/-- From `p (j - a + E) = 1` to the expansion of `j p`. -/
theorem solve {j p a E X a0 : ℝ} (hX : X = j * p) (hj : 0 < j) (h : p * (j - a + E) = 1) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 11 / 10) (ha : |a| ≤ a0) {E0 : ℝ} (hE : |E| ≤ E0) :
    |X - 1 - a / j| ≤ 11 / 10 * (a0 + E0) * a0 / j ^ 2 + 11 / 10 * E0 / j := by
  have h2 : X * (j - a + E) = j := by rw [hX, mul_assoc, h, mul_one]
  have key : X - 1 - a / j = X * (a - E) * a / j ^ 2 - X * E / j := by
    have := hj.ne'
    field_simp
    linear_combination (j + a) * h2
  have a00 : 0 ≤ a0 := (abs_nonneg _).trans ha
  have E00 : 0 ≤ E0 := (abs_nonneg _).trans hE
  rw [key]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (pow_pos hj 2), abs_mul, abs_mul, abs_of_nonneg hX0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul hX1 ((abs_sub _ _).trans (add_le_add ha hE)) (abs_nonneg _) (by norm_num)) ha
      (abs_nonneg _) (by positivity)
  · rw [abs_div, abs_of_pos hj, abs_mul, abs_of_nonneg hX0]
    exact div_le_div_of_nonneg_right (mul_le_mul hX1 hE (abs_nonneg _) (by norm_num)) hj.le

/-- `100^{-⌈log N⌉} ≤ 1 / N^2`, and this many steps are allowed. -/
theorem depth {N : ℕ} (hN : 10000000000 ≤ N) :
    10000 * ⌈Real.log N⌉₊ ≤ N ∧ ((1 : ℝ) / 100) ^ ⌈Real.log N⌉₊ ≤ 1 / (N : ℝ) ^ 2 := by
  have hNr : (10000000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set k := ⌈Real.log N⌉₊ with hk
  constructor
  · have l : Real.log N ≤ 2 * Real.sqrt N := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN0)
      rw [Real.log_sqrt hN0.le] at h
      linarith
    have sq : 100000 ≤ Real.sqrt N := by
      rw [show (100000 : ℝ) = Real.sqrt 10000000000 by
        rw [show (10000000000 : ℝ) = 100000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hNr
    have ss := Real.mul_self_sqrt hN0.le
    have c := Nat.ceil_lt_add_one (Real.log_nonneg (show (1 : ℝ) ≤ N by linarith))
    have : (10000 : ℝ) * k ≤ N := by
      rw [← hk] at c
      nlinarith
    exact_mod_cast this
  · rw [div_pow, one_pow]
    refine one_div_le_one_div_of_le (pow_pos hN0 2) ?_
    calc (N : ℝ) ^ 2 = Real.exp (Real.log N) ^ 2 := by rw [Real.exp_log hN0]
      _ ≤ Real.exp k ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hk ▸ Nat.le_ceil _)) 2
      _ = (Real.exp 1 ^ 2) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ 100 ^ k := by
          refine pow_le_pow_left₀ (by positivity) ?_ k
          have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
          exact this.trans (by norm_num)

theorem pr_exists_le {α : Type} [Fintype α] (K : Kern α) {ι : Type*} (I : Finset ι) (n : ℕ)
    (P : ι → List α → Prop) (Q : List α → Prop)
    (H : ∀ h : List α, h.length = n → Q h → ∃ i ∈ I, P i h) : K.pr n Q ≤ ∑ i ∈ I, K.pr n (P i) := by
  classical
  unfold Kern.pr
  rw [← K.E_sum]
  refine K.E_mono fun h hl => ?_
  have z : ∀ i ∈ I, (0 : ℝ) ≤ if P i h then 1 else 0 := fun i _ => by split_ifs <;> norm_num
  by_cases q : Q h
  · obtain ⟨i, hi, p⟩ := H h (by simpa using hl) q
    rw [if_pos q]
    exact le_trans (by rw [if_pos p]) (single_le_sum z hi)
  · rw [if_neg q]; exact sum_nonneg z

theorem pr_take {α : Type} [Fintype α] (K : Kern α) {t T : ℕ} (h : t ≤ T) (P : List α → Prop) :
    K.pr T (fun l => P (l.take t)) = K.pr t P := by
  classical
  unfold Kern.pr
  exact K.E_take (F := ℝ) h (fun l => if P l then (1 : ℝ) else 0)

theorem large_enough : ∀ᶠ N : ℕ in atTop, 10000000000 ≤ N ∧ 20 ≤ (N : ℝ) ^ ((11 : ℝ) / 20) ∧
    2 * (N : ℝ) ^ ((11 : ℝ) / 20) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) ∧
    4 * (N : ℝ) ^ 4 * Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 10)) ≤ Real.exp (-(N : ℝ) ^ ((1 : ℝ) / 20)) := by
  have cast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have big : ∀ a : ℝ, 0 < a → ∀ c : ℝ, ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ a := fun a ha c =>
    ((tendsto_rpow_atTop ha).comp cast).eventually_ge_atTop c
  have small : ∀ᶠ N : ℕ in atTop, Real.log N ≤ 1 / 10 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 20) (by norm_num)).def (show (0 : ℝ) < 1 / 10 by norm_num)
    refine (cast.eventually (this.and (eventually_ge_atTop 1))).mono fun N h => ?_
    obtain ⟨h1, h2⟩ := h
    rwa [Real.norm_of_nonneg (Real.log_nonneg h2),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  filter_upwards [eventually_ge_atTop 10000000000, big (11 / 20) (by norm_num) 20, big (1 / 20) (by norm_num) 2, small]
    with N h1 h2 h3 h4
  have hN : (10000000000 : ℝ) ≤ N := by exact_mod_cast h1
  have hN0 : (0 : ℝ) < N := by linarith
  have pow : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := fun a b => (Real.rpow_add hN0 a b).symm
  refine ⟨h1, h2, ?_, ?_⟩
  · have e : (N : ℝ) ^ ((3 : ℝ) / 5) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((11 : ℝ) / 20) := by
      rw [pow]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN0.le _)
  · have e : (N : ℝ) ^ ((1 : ℝ) / 10) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [pow]; norm_num
    set y := (N : ℝ) ^ ((1 : ℝ) / 20) with hy
    have c : 4 * (N : ℝ) ^ 4 ≤ Real.exp (5 * Real.log N) := by
      have : Real.exp (5 * Real.log N) = (N : ℝ) ^ 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hN0]
      rw [this, pow_succ (N : ℝ) 4, mul_comm ((N : ℝ) ^ 4)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine (mul_le_mul_of_nonneg_right c (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, e]
    have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ y by linarith)
    linarith

theorem bonferroni (R : Finset (Fin N × Fin N)) (P : Fin N × Fin N → Prop) [DecidablePred P] :
    1 - ∑ e ∈ R, (if P e then (1 : ℝ) else 0) ≤ (if ∀ e ∈ R, ¬P e then 1 else 0) ∧
      (if ∀ e ∈ R, ¬P e then (1 : ℝ) else 0) ≤ 1 - ∑ e ∈ R, (if P e then (1 : ℝ) else 0) +
        ∑ e ∈ R, ∑ e' ∈ R.erase e, (if P e ∧ P e' then (1 : ℝ) else 0) := by
  set n := (R.filter P).card with hn
  have s1 : ∑ e ∈ R, (if P e then (1 : ℝ) else 0) = n := by rw [sum_boole]
  have s2 : ∑ e ∈ R, ∑ e' ∈ R.erase e, (if P e ∧ P e' then (1 : ℝ) else 0) = n * ((n : ℝ) - 1) := by
    have : ∀ e ∈ R, ∑ e' ∈ R.erase e, (if P e ∧ P e' then (1 : ℝ) else 0) =
        (if P e then (1 : ℝ) else 0) * ((n : ℝ) - 1) := by
      intro e he
      by_cases pe : P e
      · simp only [pe, true_and, if_true, one_mul]
        rw [sum_boole, filter_erase]
        have m : e ∈ R.filter P := mem_filter.2 ⟨he, pe⟩
        rw [card_erase_of_mem m, ← hn, Nat.cast_sub (hn ▸ card_pos.2 ⟨e, m⟩)]
        simp
      · simp [pe]
    rw [sum_congr rfl this, ← sum_mul, s1]
  have all : (∀ e ∈ R, ¬P e) ↔ n = 0 := by
    rw [hn, card_eq_zero, filter_eq_empty_iff]
  rw [s1, s2]
  by_cases q : n = 0
  · rw [if_pos (all.2 q), q]; norm_num
  · rw [if_neg (mt all.1 q)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 q
    exact ⟨by linarith, by nlinarith [sq_nonneg ((n : ℝ) - 1)]⟩

/-- The number of moments used. -/
def kk (N : ℕ) : ℕ := Nat.sqrt N / 10

theorem exp_le_quad (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have E1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with c | c
  · have q := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le c)).2
    have m := mul_le_mul_of_nonneg_left E1 (sq_nonneg x)
    linarith
  have x2 : |x| ≤ x ^ 2 := by
    rw [← sq_abs x, sq]; exact le_mul_of_one_le_left (abs_nonneg x) c.le
  rcases le_or_gt 0 x with s | s
  · rw [abs_of_nonneg s] at c x2 ⊢
    have m := mul_le_mul_of_nonneg_right (show 1 ≤ x ^ 2 by linarith) (Real.exp_pos x).le
    linarith
  · have e1 : Real.exp x ≤ 1 := by rw [Real.exp_le_one_iff]; exact s.le
    have e2 : -x ≤ x ^ 2 := by rwa [abs_of_neg s] at x2
    have m := mul_le_mul_of_nonneg_left E1 (sq_nonneg x)
    linarith

theorem eventually_tail : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 8 ≤ 10 ^ kk N := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 16 (show (1 : ℝ) < 10 by norm_num)
  have l2 := (lim.comp (tendsto_add_atTop_nat 1)).eventually_le_const
    (show (0 : ℝ) < 1 / 10 ^ 17 by positivity)
  have kt : Tendsto kk atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨(10 * b) ^ 2, fun N hN => ?_⟩
    have : 10 * b ≤ Nat.sqrt N := Nat.le_sqrt'.2 hN
    unfold kk
    omega
  filter_upwards [kt.eventually l2] with N h
  set k := kk N with hk
  simp only [Function.comp_apply] at h
  have N1 : N ≤ (10 * (k + 1)) ^ 2 := by
    have a := Nat.lt_succ_sqrt' N
    have b : Nat.sqrt N + 1 ≤ 10 * (k + 1) := by rw [hk]; unfold kk; omega
    exact a.le.trans (Nat.pow_le_pow_left b 2)
  have N2 : (N : ℝ) ≤ (10 * ((k : ℝ) + 1)) ^ 2 := by exact_mod_cast N1
  have N3 := pow_le_pow_left₀ (Nat.cast_nonneg _) N2 8
  refine N3.trans ?_
  have p : (0 : ℝ) < 10 ^ (k + 1) := by positivity
  rw [div_le_iff₀ p] at h
  push_cast at h
  have e : ((10 * ((k : ℝ) + 1)) ^ 2) ^ 8 = 10 ^ 16 * ((k : ℝ) + 1) ^ 16 := by
    rw [← pow_mul, mul_pow]
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [pow_succ]
  ring

end Schedules
