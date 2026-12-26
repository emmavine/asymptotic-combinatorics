module

public import Groups.Steps
public import Schedules.LotE

/-!
# Freedman's inequality for finite processes

The exponential of `l S - l² V`, `V` the sum of the conditional variances, has mean at most one for `|l| B ≤ 1`.
-/

@[expose] public section

namespace Groups.Freed

open Finset Schedules

variable {α : Type} [Fintype α] (K : Kern α)

theorem mean_exp_le {ζ : α → ℝ} {B : ℝ} {h : List α} (h0 : K.mean ζ h = 0) (hb : ∀ a, K.p h a ≠ 0 → |ζ a| ≤ B) {l : ℝ}
    (hl : |l| * B ≤ 1) : K.mean (fun a => Real.exp (l * ζ a)) h ≤ Real.exp (l ^ 2 * K.mean (fun a => ζ a ^ 2) h) := by
  calc K.mean (fun a => Real.exp (l * ζ a)) h ≤ K.mean (fun a => (1 + l * ζ a) + l ^ 2 * ζ a ^ 2) h := by
        refine K.mean_mono fun a ha => ?_
        have h1 : |l * ζ a| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hb a ha) (abs_nonneg l)).trans hl
        have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h1)
        rw [mul_pow] at h2
        linarith
    _ = l ^ 2 * K.mean (fun a => ζ a ^ 2) h + 1 := by rw [K.mean_add, K.mean_add, K.mean_const, K.mean_mul, K.mean_mul, h0]; ring
    _ ≤ _ := Real.add_one_le_exp _

theorem E_exp_le {ζ : List α → α → ℝ} {B : ℝ} (n : ℕ) (h0 : ∀ h : List α, h.length < n → K.mean (ζ h) h = 0)
    (hb : ∀ h a, h.length < n → K.p h a ≠ 0 → |ζ h a| ≤ B) {l : ℝ} (hl : |l| * B ≤ 1) :
    K.E n (fun h => Real.exp (pathSum (fun h a => l * ζ h a - l ^ 2 * K.mean (fun a => ζ h a ^ 2) h) h)) [] ≤ 1 := by
  induction n with
  | zero => simp [Kern.E_zero]
  | succ n ih =>
    rw [K.E_succ_real]
    refine le_trans (K.E_mono fun h hh => ?_) (ih (fun h hh => h0 h (by omega)) fun h a hh => hb h a (by omega))
    have hh : h.length < n + 1 := by simp at hh; omega
    set v := K.mean (fun a => ζ h a ^ 2) h with hv
    set s := pathSum (fun h a => l * ζ h a - l ^ 2 * K.mean (fun a => ζ h a ^ 2) h) h with hs
    have e : (fun a => Real.exp (pathSum (fun h a => l * ζ h a - l ^ 2 * K.mean (fun a => ζ h a ^ 2) h) (h ++ [a]))) =
        fun a => Real.exp (s - l ^ 2 * v) * Real.exp (l * ζ h a) := by
      funext a
      rw [pathSum_append, ← Real.exp_add]
      congr 1; ring
    rw [e, K.mean_mul]
    calc _ ≤ Real.exp (s - l ^ 2 * v) * Real.exp (l ^ 2 * v) :=
          mul_le_mul_of_nonneg_left (mean_exp_le K (h0 h hh) (fun a => hb h a hh) hl) (Real.exp_pos _).le
      _ = Real.exp s := by rw [← Real.exp_add]; congr 1; ring

theorem freedman : Freedman := by
  intro α _ K T ζ B W x hB hW hx h0 hb hv
  classical
  set l : ℝ := min (x / (2 * W)) (1 / B) with hl
  have l0 : 0 ≤ l := le_min (by positivity) (by positivity)
  have lB : |l| * B ≤ 1 := by
    rw [abs_of_nonneg l0]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le).trans (le_of_eq (by field_simp))
  have h1 := E_exp_le K T h0 hb lB
  have h2 := E_exp_le K T h0 hb (l := -l) (by rwa [abs_neg])
  have split : ∀ (m : ℝ) (h : List α), h.length = T →
      m * pathSum ζ h - m ^ 2 * W ≤ pathSum (fun h a => m * ζ h a - m ^ 2 * K.mean (fun a => ζ h a ^ 2) h) h := by
    intro m h hh
    have e : pathSum (fun h a => m * ζ h a - m ^ 2 * K.mean (fun a => ζ h a ^ 2) h) h =
        m * pathSum ζ h - m ^ 2 * ∑ t ∈ range T, K.mean (fun a => ζ (h.take t) a ^ 2) (h.take t) := by
      rw [sum_take (fun h => K.mean (fun a => ζ h a ^ 2) h) hh]
      unfold pathSum
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
    rw [e]
    have := mul_le_mul_of_nonneg_left (hv h hh) (sq_nonneg m)
    linarith
  have h3 : K.pr T (fun h => x ≤ |pathSum ζ h|) ≤ K.E T (fun h => Real.exp (-(l * x) + l ^ 2 * W) *
      (Real.exp (pathSum (fun h a => l * ζ h a - l ^ 2 * K.mean (fun a => ζ h a ^ 2) h) h) +
        Real.exp (pathSum (fun h a => -l * ζ h a - (-l) ^ 2 * K.mean (fun a => ζ h a ^ 2) h) h))) [] := by
    refine K.E_mono fun h hh => ?_
    have hh : h.length = T := by simpa using hh
    split_ifs with hx'
    · rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      have a1 := split l h hh
      have a2 := split (-l) h hh
      rw [neg_sq] at a2 ⊢
      rcases le_abs.1 hx' with h4 | h4
      · have q := mul_le_mul_of_nonneg_left h4 l0
        refine le_trans (Real.one_le_exp ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
        linarith
      · have q := mul_le_mul_of_nonneg_left h4 l0
        refine le_trans (Real.one_le_exp ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
        linarith
    · positivity
  refine h3.trans ?_
  rw [K.E_mul, K.E_add]
  have key : -(l * x) + l ^ 2 * W ≤ -min (x ^ 2 / (4 * W)) (x / (2 * B)) := by
    rcases le_total (x / (2 * W)) (1 / B) with c | c
    · rw [hl, min_eq_left c]
      have e : -(x / (2 * W) * x) + (x / (2 * W)) ^ 2 * W = -(x ^ 2 / (4 * W)) := by field_simp; ring
      rw [e]; exact neg_le_neg (min_le_left _ _)
    · rw [hl, min_eq_right c]
      have c' : W ≤ x * B / 2 := by
        rw [div_le_div_iff₀ hB (by positivity)] at c
        linarith
      have e : (1 / B) ^ 2 * W ≤ x / (2 * B) := by
        rw [one_div, inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e2 : 1 / B * x = 2 * (x / (2 * B)) := by field_simp
      rw [e2]
      linarith [min_le_right (x ^ 2 / (4 * W)) (x / (2 * B))]
  calc _ ≤ Real.exp (-min (x ^ 2 / (4 * W)) (x / (2 * B))) * (1 + 1) :=
        mul_le_mul (Real.exp_le_exp.2 key) (add_le_add h1 h2)
          (add_nonneg (K.E_nonneg fun _ => (Real.exp_pos _).le) (K.E_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by ring

end Groups.Freed
