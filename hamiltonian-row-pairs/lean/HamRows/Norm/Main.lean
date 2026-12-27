module

public import HamRows.Steps
public import HamRows.Det.Pair
public import Spectre.Row.Main

/-!
# The norm of `A - (t / n) J` under the row by row law (Lemma 3.2 of the article)

For two vectors of the net the pairs with `|y_c z_s| ≤ 1 / √n` are controlled by `Spectre.LightTail`; the others contribute at most `√n`,
because the entries of the matrix are at most `1` in absolute value.
-/

@[expose] public section

namespace HamRows.Nrm

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

variable {n : ℕ}

/-- The product `y_c z_s`, if it is small. -/
noncomputable def lt (y z : Fin n → ℝ) (c s : Fin n) : ℝ := if |y c * z s| ≤ 1 / √n then y c * z s else 0

/-- `∑ f(c,s) (A - (t/n) J)(c,s)`. -/
noncomputable def QQ (f : Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) : ℝ := ∑ c, ∑ s, f c s * Ac h c s

/-- By rows. -/
theorem QQ_rows (f : Fin n → Fin n → ℝ) (h : List (Perm (Fin n))) :
    QQ f h = ∑ r ∈ range h.length, (Spectre.along f (row h r) - (∑ c, ∑ s, f c s) / n) := by
  have e1 : ∑ c, ∑ s, f c s * cnt h c s = ∑ r ∈ range h.length, Spectre.along f (row h r) := by
    have e : ∀ c, ∑ s, f c s * cnt h c s = ∑ r ∈ range h.length, f c (row h r c) := by
      intro c
      have e : ∀ s, f c s * cnt h c s = ∑ r ∈ range h.length, if row h r c = s then f c s else 0 := by
        intro s
        unfold cnt
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rw [sum_congr rfl fun s _ => e s, sum_comm]
      exact sum_congr rfl fun r _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
    rw [sum_congr rfl fun c _ => e c, sum_comm]
    rfl
  rw [sum_sub_distrib, ← e1, sum_const, card_range, nsmul_eq_mul]
  unfold QQ Ac
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  simp only [← sum_mul]
  ring

/-- The light part of one pair of vectors. -/
theorem light {A : ℝ} {C : ℝ} {n₀ : ℕ} (L : ∀ n ≥ n₀, ∀ F : ℕ → Fin n → Fin n → ℝ, (∀ r c s, |F r c s| ≤ 16 / n) →
    ∑ r ∈ range (n / 1000), ∑ c, ∑ s, F r c s ^ 2 ≤ 1 →
      (qKern n).E (n / 1000) (fun h => if C < |Spectre.dev F h| then (1 : ℝ) else 0) [] ≤ 2 * Real.exp (-(A * n)))
    (hn : n₀ ≤ n) (n0 : 0 < n) {t : ℕ} (ht : 1000 * t ≤ n) {y z : Fin n → ℝ} (hy : ∑ i, y i ^ 2 ≤ 1) (hz : ∑ i, z i ^ 2 ≤ 1) :
    (qKern n).pr t (fun h => C * √n < |QQ (lt y z) h|) ≤ 2 * Real.exp (-(A * n)) := by
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 nR
  have ss : √(n : ℝ) * √n = n := Real.mul_self_sqrt nR.le
  have tT : t ≤ n / 1000 := by omega
  let F : ℕ → Fin n → Fin n → ℝ := fun r c s => if r < t then lt y z c s / √n else 0
  have small : ∀ c s, |lt y z c s| ≤ 1 / √n := by
    intro c s
    unfold lt
    split_ifs with q
    · exact q
    · rw [abs_zero]; positivity
  have h1 : ∀ r c s, |F r c s| ≤ 16 / n := by
    intro r c s
    simp only [F]
    split_ifs
    · rw [abs_div, abs_of_pos s0, div_le_div_iff₀ s0 nR]
      have := small c s
      rw [le_div_iff₀ s0] at this
      calc |lt y z c s| * n = |lt y z c s| * √n * √n := by rw [mul_assoc, ss]
        _ ≤ 1 * √n := mul_le_mul_of_nonneg_right this s0.le
        _ ≤ 16 * √n := by linarith
    · rw [abs_zero]; positivity
  have sq : ∑ c, ∑ s, lt y z c s ^ 2 ≤ 1 := by
    calc ∑ c, ∑ s, lt y z c s ^ 2 ≤ ∑ c, ∑ s, y c ^ 2 * z s ^ 2 := by
          refine sum_le_sum fun c _ => sum_le_sum fun s _ => ?_
          unfold lt
          split_ifs
          · rw [mul_pow]
          · rw [zero_pow two_ne_zero]; positivity
      _ = (∑ c, y c ^ 2) * ∑ s, z s ^ 2 := by rw [sum_mul_sum]
      _ ≤ 1 * 1 := mul_le_mul hy hz (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ∑ r ∈ range (n / 1000), ∑ c, ∑ s, F r c s ^ 2 ≤ 1 := by
    have e : ∀ r, ∑ c, ∑ s, F r c s ^ 2 ≤ 1 / n := by
      intro r
      by_cases q : r < t
      · have : ∀ c s, F r c s ^ 2 = lt y z c s ^ 2 / n := fun c s => by
          simp only [F, if_pos q, div_pow, Real.sq_sqrt nR.le]
        simp only [this, ← sum_div]
        exact div_le_div_of_nonneg_right sq nR.le
      · have : ∀ c s, F r c s ^ 2 = 0 := fun c s => by simp only [F, if_neg q]; norm_num
        simp only [this, sum_const_zero]; positivity
    refine (sum_le_sum fun r _ => e r).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_le_one nR]
    exact_mod_cast Nat.div_le_self n 1000
  refine le_trans (le_of_eq ?_) (L n hn F h1 h2)
  rw [← Schedules.pr_take (qKern n) tT]
  unfold Kern.pr
  refine (qKern n).E_congr fun h hl => ?_
  have hl : h.length = n / 1000 := by simpa using hl
  have len : (h.take t).length = t := by rw [List.length_take, hl]; omega
  have key : Spectre.dev F h = QQ (lt y z) (h.take t) / √n := by
    unfold Spectre.dev
    rw [QQ_rows, len, sum_div]
    symm
    refine sum_subset_zero_on_sdiff (range_subset_range.2 tT) (fun r hr => ?_) fun r hr => ?_
    · have q : ¬r < t := fun q => (mem_sdiff.1 hr).2 (mem_range.2 q)
      have : F r = fun _ _ => 0 := by funext c s; simp only [F, if_neg q]
      rw [this]; unfold Spectre.along; simp
    · have q := mem_range.1 hr
      have : F r = fun c s => lt y z c s / √n := by funext c s; simp only [F, if_pos q]
      rw [this, row_take q]
      unfold Spectre.along
      simp only [← sum_div]
      field_simp
  rw [key, abs_div, abs_of_pos s0]
  exact if_congr (lt_div_iff₀ s0).symm rfl rfl

/-- The entries of `A - (t/n) J` are at most one. -/
theorem abs_Ac {h : List (Perm (Fin n))} (hh : Rect h) (n0 : 0 < n) (hl : h.length ≤ n) (c s : Fin n) : |Ac h c s| ≤ 1 := by
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have q0 : 0 ≤ (h.length : ℝ) / n := by positivity
  have q1 : (h.length : ℝ) / n ≤ 1 := by rw [div_le_one nR]; exact_mod_cast hl
  unfold Ac
  rw [Det.cnt_eq hh]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The heavy pairs contribute at most `√n`. -/
theorem heavy {h : List (Perm (Fin n))} (hh : Rect h) (n0 : 0 < n) (hl : h.length ≤ n) {y z : Fin n → ℝ} (hy : ∑ i, y i ^ 2 ≤ 1)
    (hz : ∑ i, z i ^ 2 ≤ 1) : |QQ (fun c s => y c * z s) h - QQ (lt y z) h| ≤ √n := by
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 nR
  have e : QQ (fun c s => y c * z s) h - QQ (lt y z) h = ∑ c, ∑ s, (y c * z s - lt y z c s) * Ac h c s := by
    unfold QQ
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [e]
  have b : ∀ c s, |(y c * z s - lt y z c s) * Ac h c s| ≤ √n * (y c ^ 2 * z s ^ 2) := by
    intro c s
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_Ac hh n0 hl c s)).trans ?_
    unfold lt
    split_ifs with q
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_zero, ← mul_pow, ← sq_abs]
      have q := (not_le.1 q).le
      rw [div_le_iff₀ s0] at q
      calc |y c * z s| = 1 * |y c * z s| := (one_mul _).symm
        _ ≤ |y c * z s| * √n * |y c * z s| := mul_le_mul_of_nonneg_right q (abs_nonneg _)
        _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => b c s)).trans ?_)
  simp only [← mul_sum]
  rw [← sum_mul]
  have := mul_le_mul hy hz (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
  rw [mul_one] at this
  exact mul_le_of_le_one_right s0.le this

/-- The bound on the net gives the bound for all vectors. -/
theorem spec_of_net {S : Finset (Fin n → ℝ)} (H : ∀ (g : Fin n → ℝ) (M : ℝ), (∀ v ∈ S, |∑ i, g i * v i| ≤ M) →
    ∀ x : Fin n → ℝ, |∑ i, g i * x i| ≤ 2 * M * Spectre.norm2 x) {h : List (Perm (Fin n))} {M : ℝ}
    (b : ∀ y ∈ S, ∀ z ∈ S, |QQ (fun c s => y c * z s) h| ≤ M) (y z : Fin n → ℝ) :
    |∑ c, ∑ s, y c * Ac h c s * z s| ≤ 4 * M * (Spectre.norm2 y * Spectre.norm2 z) := by
  have one : ∀ y ∈ S, |∑ c, ∑ s, y c * Ac h c s * z s| ≤ 2 * M * Spectre.norm2 z := by
    intro y hy
    have e : ∀ z : Fin n → ℝ, ∑ c, ∑ s, y c * Ac h c s * z s = ∑ s, (∑ c, y c * Ac h c s) * z s := by
      intro z
      rw [sum_comm]
      exact sum_congr rfl fun s _ => by rw [sum_mul]
    rw [e]
    refine H _ M (fun v hv => ?_) z
    rw [← e]
    refine le_trans (le_of_eq ?_) (b y hy v hv)
    unfold QQ
    congr 1
    exact sum_congr rfl fun c _ => sum_congr rfl fun s _ => by ring
  have e : ∀ y : Fin n → ℝ, ∑ c, ∑ s, y c * Ac h c s * z s = ∑ c, (∑ s, Ac h c s * z s) * y c := by
    intro y
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun s _ => by ring
  rw [e]
  refine (H _ (2 * M * Spectre.norm2 z) (fun v hv => ?_) y).trans (le_of_eq (by ring))
  rw [← e]
  exact one v hv

theorem specTail : SpecTail := by
  obtain ⟨C, n₀, L⟩ := Spectre.Light.lightStep Spectre.Row.bernstein 11
  refine ⟨4 * (|C| + 1), by positivity, max n₀ 1, fun n hn t ht => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have n0 : 0 < n := (le_max_right _ _).trans hn
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n0
  obtain ⟨S, S1, S2, S3⟩ := Spectre.Net.net n n0
  have s0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  -- a union over the pairs of the net
  have sub : (qKern n).pr t (fun h => ¬Spec (4 * (|C| + 1)) h) ≤ ∑ p ∈ S ×ˢ S, (qKern n).pr t (fun h => C * √n < |QQ (lt p.1 p.2) h|) := by
    unfold Kern.pr
    rw [← (qKern n).E_sum]
    refine E_mono_rect (by omega) fun h hl hh => ?_
    have z : ∀ p ∈ S ×ˢ S, (0 : ℝ) ≤ if C * √n < |QQ (lt p.1 p.2) h| then 1 else 0 := fun _ _ => by split_ifs <;> norm_num
    by_cases q : Spec (4 * (|C| + 1)) h
    · rw [if_neg (not_not.2 q)]; exact sum_nonneg z
    · rw [if_pos q]
      obtain ⟨p, hp, hq⟩ : ∃ p ∈ S ×ˢ S, C * √n < |QQ (lt p.1 p.2) h| := by
        by_contra no
        push Not at no
        refine q fun y z => (spec_of_net S3 (M := (|C| + 1) * √n) (fun y hy z hz => ?_) y z).trans (le_of_eq (by ring))
        have h1 := heavy hh n0 (by omega) (S2 y hy) (S2 z hz)
        have h2 := no (y, z) (mem_product.2 ⟨hy, hz⟩)
        have h3 : C * √n ≤ |C| * √n := mul_le_mul_of_nonneg_right (le_abs_self C) s0
        have h4 := abs_add_le (QQ (fun c s => y c * z s) h - QQ (lt y z) h) (QQ (lt y z) h)
        rw [sub_add_cancel] at h4
        simp only at h2
        linarith
      exact le_trans (by rw [if_pos hq]) (single_le_sum z hp)
  refine sub.trans ((sum_le_sum fun p hp => light L hn0 n0 ht (S2 _ (mem_product.1 hp).1) (S2 _ (mem_product.1 hp).2)).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_product]
  -- `48² < e⁸`
  have c48 : (48 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (48 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 4
  have cS : ((S.card * S.card : ℕ) : ℝ) ≤ Real.exp (8 * n) := by
    have a : (S.card : ℝ) ≤ Real.exp (4 * n) := by
      calc (S.card : ℝ) ≤ 48 ^ n := by exact_mod_cast S1
        _ ≤ Real.exp 4 ^ n := pow_le_pow_left₀ (by norm_num) c48 n
        _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
    push_cast
    calc (S.card : ℝ) * S.card ≤ Real.exp (4 * n) * Real.exp (4 * n) := mul_le_mul a a (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have two : (2 : ℝ) ≤ Real.exp n := by have := Real.add_one_le_exp (n : ℝ); linarith
  calc ((S.card * S.card : ℕ) : ℝ) * (2 * Real.exp (-(11 * n))) ≤ Real.exp (8 * n) * (Real.exp n * Real.exp (-(11 * n))) :=
        mul_le_mul cS (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-(2 * n)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end HamRows.Nrm
