module

public import RainbowMatchings.Local.Induction

@[expose] public section

/-! Fixed-size estimates and geometric error bounds. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- A common factor for the estimates with at most eight marked letters. -/
def base : ℝ := 1000000 ^ 1000000 * 100000000000 ^ 3

def R (n j r : ℕ) : ℝ := base * (1/16:ℝ)^j / (n:ℝ)^r

lemma base_ge : 1 ≤ base := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1000000)
  · exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 100000000000)

lemma R_nonneg (n j r : ℕ) : 0 ≤ R n j r := by
  have hb : 0 ≤ base := le_trans zero_le_one base_ge
  unfold R
  positivity

lemma R_step (n j r : ℕ) : R n j r = 16 * R n (j+1) r := by
  unfold R
  rw [pow_succ]
  ring

lemma R_div (n j r : ℕ) : R n j r / n = R n j (r+1) := by
  rw [R,R,pow_succ]
  ring

lemma R_mul (n j r : ℕ) : (1/(n:ℝ)) * R n j r = R n j (r+1) := by
  rw [one_div, inv_mul_eq_div, R_div]

lemma R_cancel (hn : 4 ≤ n) (j r : ℕ) : (n:ℝ) * R n j (r+1) = R n j r := by
  have ht := n_pos hn
  rw [← R_div]; field_simp

lemma R_reduce {j r : ℕ} (hn : 4 ≤ n) {x c : ℝ} (hc : 0 ≤ c)
    (hx : |x| ≤ c * R n j (r+1)) : |x| ≤ c * R n j r := by
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← R_div]
  exact div_le_self (R_nonneg _ _ _) (by linarith [n_four hn])

lemma budget_small (hn : 4 ≤ n) (j k g r : ℕ) (hr : r ≤ g) (hg : g ≤ 3) :
    budget n j k g ≤ R n j r := by
  have ht : (1:ℝ) ≤ n := by linarith [n_four hn]
  have h₁ : (1000000:ℝ)^(min j 1000000) ≤ 1000000^1000000 :=
    pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  have h₂ : (1/128:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₃ : (100000000000 / (n:ℝ))^g ≤ 100000000000^3 / (n:ℝ)^r := by
    rw [div_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hg)
      (by have := n_pos hn; positivity) (pow_le_pow_right₀ ht hr)
  unfold budget scale cost
  calc
    _ ≤ (1000000^1000000 * (1/16:ℝ)^j) * (1 * (100000000000^3 / (n:ℝ)^r)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul h₂ h₃ (by positivity) (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [one_mul, ← mul_div_assoc, R, base]
      congr 1
      ac_rfl

structure Work (s : Fin n) (χ : Coloring n) (j : ℕ) : Prop where
  hn : 200000000000 ≤ n
  fac : Factorization s χ
  small : j ≤ n / 40000000000

variable {j : ℕ}

lemma Work.four (w : Work s χ j) : 4 ≤ n := by have := w.hn; omega
lemma Work.pos (w : Work s χ j) : (0:ℝ) < n := n_pos w.four
lemma Work.prev (w : Work s χ (j+1)) : Work s χ j :=
  ⟨w.hn, w.fac, by have := w.small; omega⟩

lemma Work.prev_le (w : Work s χ j) {l : ℕ} (hl : l ≤ j) : Work s χ l :=
  ⟨w.hn,w.fac,hl.trans w.small⟩

lemma Work.win (w : Work s χ j) {k : ℕ} (hk : k ≤ 8) : window n j k := by
  have hn := w.hn
  have hs := w.small
  unfold window
  omega

lemma Work.X (w : Work s χ j) (S : VSet n) (r : ℕ)
    (hk : S.card ≤ 8) (hr : r ≤ gx S.card) :
    |Local.X s χ j S| ≤ R n j r := by
  have hw := in_window (show 100000000000 ≤ n by have := w.hn; omega) w.fac j
  exact (hw.x S (w.win hk)).trans (budget_small w.four _ _ _ _ hr
    (by unfold gx; split <;> omega))

lemma Work.Y (w : Work s χ j) (c : Fin n) (S : VSet n) (r : ℕ)
    (hk : S.card ≤ 7) (hr : r ≤ gy S.card) :
    |Local.Y s χ j c S| ≤ R n j r := by
  have hw := in_window (show 100000000000 ≤ n by have := w.hn; omega) w.fac j
  exact (hw.y c S (w.win (by omega))).trans (budget_small w.four _ _ _ _ hr
    (by unfold gy; split <;> omega))

lemma Work.Z (w : Work s χ j) (c : Fin n) (S : VSet n) (r : ℕ)
    (hk : S.card ≤ 7) (hr : r ≤ gx S.card) (hr' : r ≤ gy S.card) :
    |Local.Z s χ j c S| ≤ 2 * R n j r :=
  abs_two (w.X _ _ (by omega) hr) (w.Y _ _ _ hk hr')

lemma Work.b (w : Work s χ j) : |RainbowMatchings.b s χ j| ≤ R n j 0 := by
  rw [← X_empty]
  exact w.X _ _ (by simp) (Nat.zero_le _)

lemma Work.back (w : Work s χ j) (d : ℕ) :
    |RainbowMatchings.back (RainbowMatchings.b s χ) d j| ≤ (16:ℝ)^d * R n j 0 := by
  unfold RainbowMatchings.back
  split
  · rename_i h
    refine (w.prev_le (Nat.sub_le j d)).b.trans_eq ?_
    have he : (16:ℝ)^d * (1/16:ℝ)^j = (1/16:ℝ)^(j-d) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le h, pow_add]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    simp only [R,pow_zero,div_one]
    rw [← he]
    ac_rfl
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (R_nonneg _ _ _)

lemma back_succ (f : ℕ → ℝ) (i j : ℕ) : back f (i+1) (j+1) = back f i j := by
  simp [back]

lemma back_one (f : ℕ → ℝ) (j : ℕ) : back f 1 (j+1) = f j := by simp [back]
lemma back_zero (f : ℕ → ℝ) (i : ℕ) : back f (i+1) 0 = 0 := by simp [back]

lemma bound_hits (t f : Fin n → Fin n → ℝ) (S : VSet n)
    (ht : ∀ u, ∑ v, |t u v| ≤ 2 / n) (ht' : ∀ v, ∑ u, |t u v| ≤ 2 / n)
    {r : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ u v, t u v ≠ 0 → u ∉ S → v ∉ S → |f u v| ≤ a * R n j (r+1))
    (hg : ∀ u v, t u v ≠ 0 → u ∈ S ∨ v ∈ S → |f u v| ≤ b * R n j r) :
    |∑ u, ∑ v, t u v * f u v| ≤ (2*a + 4*S.card*b) * R n j (r+1) := by
  refine (with_hits t f S ht ht' (mul_nonneg ha (R_nonneg _ _ _))
    (mul_nonneg hb (R_nonneg _ _ _)) hf hg).trans_eq ?_
  rw [← R_div]
  ring

end

end RainbowMatchings.Local
