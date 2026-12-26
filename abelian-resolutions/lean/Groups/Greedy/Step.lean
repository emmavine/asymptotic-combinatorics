module

public import Groups.Greedy.Process

/-!
# One step of the greedy procedure

For a count `cnt c A` whose objects have `e` vertices (`e = 1` or `3`), normalised by `p_j ^ e`: the drift, the size of the
increments and their variance, when the probabilities of removal of the living vertices are `(η / p) (1 ± ρ)`.
-/

@[expose] public section

namespace Groups.Grd

open Finset Schedules

theorem alg_drift {e : ℕ} (he : e = 1 ∨ e = 3) {p x C L E : ℝ} (p0 : 0 < p) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (C0 : 0 ≤ C)
    (hC : C ≤ 2 * p ^ e) (E0 : 0 ≤ E) (hL : |L - e * x * C| ≤ C * E) :
    |(C - L) / (p * (1 - x)) ^ e - C / p ^ e| ≤ 48 * x ^ 2 + 16 * E := by
  have pe : 0 < p ^ e := pow_pos p0 e
  have q0 : 0 < 1 - x := by linarith
  set y := C / p ^ e with hy
  set l := L / p ^ e with hl
  have y0 : 0 ≤ y := by positivity
  have y2 : y ≤ 2 := by rw [hy, div_le_iff₀ pe]; exact hC
  have h1 : |l - e * x * y| ≤ 2 * E := by
    have : l - e * x * y = (L - e * x * C) / p ^ e := by rw [hl, hy]; ring
    rw [this, abs_div, abs_of_pos pe]
    calc _ ≤ C * E / p ^ e := div_le_div_of_nonneg_right hL pe.le
      _ = y * E := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right y2 E0
  have e1 : (C - L) / (p * (1 - x)) ^ e = (y - l) / (1 - x) ^ e := by
    rw [mul_pow, hy, hl, ← sub_div, div_div]
  rw [e1]
  have a := abs_le.1 h1
  rcases he with rfl | rfl
  · have e2 : (y - l) / (1 - x) ^ 1 - y = (x * y - l) / (1 - x) := by field_simp; ring
    rw [e2, abs_div, abs_of_pos q0, div_le_iff₀ q0]
    push_cast at a
    have : |x * y - l| ≤ 2 * E := by rw [abs_le]; constructor <;> linarith [a.1, a.2]
    nlinarith [sq_nonneg x]
  · have q3 : (1 / 8 : ℝ) ≤ (1 - x) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ 1 - x) 3
      norm_num at this ⊢; exact this
    have q3' : 0 < (1 - x) ^ 3 := by linarith
    have e2 : (y - l) / (1 - x) ^ 3 - y = (3 * x * y - l + y * (x ^ 3 - 3 * x ^ 2)) / (1 - x) ^ 3 := by field_simp; ring
    rw [e2, abs_div, abs_of_pos q3', div_le_iff₀ q3']
    push_cast at a
    have b1 : -(6 * x ^ 2) ≤ y * (x ^ 3 - 3 * x ^ 2) := by
      have : 0 ≤ x ^ 3 := by positivity
      nlinarith [mul_nonneg y0 this, mul_le_mul_of_nonneg_right y2 (sq_nonneg x)]
    have b2 : y * (x ^ 3 - 3 * x ^ 2) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos y0 ?_
      nlinarith [sq_nonneg x]
    have : |3 * x * y - l + y * (x ^ 3 - 3 * x ^ 2)| ≤ 2 * E + 6 * x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [a.1, a.2, sq_nonneg x]
    nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ 48 * x ^ 2 + 16 * E)]

/-- The variance is at most the second moment about any point. -/
theorem var_le {α : Type} [Fintype α] (K : Kern α) (f : α → ℝ) (c : ℝ) (h : List α) :
    K.mean (fun a => (f a - K.mean f h) ^ 2) h ≤ K.mean (fun a => (f a - c) ^ 2) h := by
  have e : ∀ d : ℝ, K.mean (fun a => (f a - d) ^ 2) h = K.mean (fun a => f a ^ 2) h - 2 * d * K.mean f h + d ^ 2 := by
    intro d
    have : (fun a => (f a - d) ^ 2) = fun a => (f a ^ 2 - (2 * d) * f a) + d ^ 2 := by funext a; ring
    rw [this, K.mean_add, K.mean_sub, K.mean_mul, K.mean_const]
  rw [e, e]
  nlinarith [sq_nonneg (c - K.mean f h)]

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] {X : Hyp V F}
variable {κ : Type} {Y : κ → List (Option F) → ℝ} {δ : ℝ} {w : F → ℝ} {η : ℝ} (w0 : ∀ f, 0 ≤ w f) (η0 : 0 ≤ η)
variable {O : Type} [Fintype O] {c : O → ℝ} {A : O → Finset V} {e : ℕ} {ω κ₀ ρ : ℝ} {h : List (Option F)}

/-- The expected loss. -/
noncomputable def mloss (X : Hyp V F) (w : F → ℝ) (η : ℝ) (c : O → ℝ) (A : O → Finset V) (h : List (Option F)) : ℝ :=
  ∑ o, if A o ⊆ alive X h then c o * hit X w η h (A o) else 0

theorem mloss_eq : mloss X w η c A h = ∑ f, rate X w η h f * loss X c A h f := by
  unfold mloss loss hit
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  by_cases h1 : A o ⊆ alive X h
  · rw [if_pos h1]
    refine sum_congr rfl fun f _ => ?_
    by_cases h2 : Disjoint (A o) (vs X f)
    · rw [if_neg (not_not.2 h2), if_neg fun q => q.2 h2]; ring
    · rw [if_pos h2, if_pos ⟨h1, h2⟩]; ring
  · rw [if_neg h1]
    exact (sum_eq_zero fun f _ => by rw [if_neg fun q => h1 q.1, mul_zero]).symm

theorem loss_le (c0 : ∀ o, 0 ≤ c o) (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ₀) (f : F) : loss X c A h f ≤ 4 * κ₀ := by
  calc loss X c A h f ≤ ∑ o, ∑ v ∈ vs X f, if v ∈ A o then c o else 0 := by
        unfold loss
        refine sum_le_sum fun o _ => ?_
        have z : ∀ v ∈ vs X f, 0 ≤ if v ∈ A o then c o else 0 := fun v _ => by split_ifs <;> [exact c0 o; exact le_rfl]
        split_ifs with q
        · obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 q.2
          exact (le_of_eq (if_pos hv).symm).trans (single_le_sum z hv')
        · exact sum_nonneg z
    _ = ∑ v ∈ vs X f, ∑ o, if v ∈ A o then c o else 0 := sum_comm
    _ ≤ ∑ v ∈ vs X f, κ₀ := sum_le_sum fun v _ => hκ v
    _ = 4 * κ₀ := by rw [sum_const, card_vs, nsmul_eq_mul]; norm_num

theorem cnt_step (a : Option F) : cnt X c A (h ++ [a]) = cnt X c A h - a.elim 0 (loss X c A h) := by
  rcases a with _ | f
  · rw [cnt_none]; simp
  · rw [cnt_some]; rfl

theorem pj_succ (hp : pj η h.length ≠ 0) (a : Option F) :
    pj η (h ++ [a]).length = pj η h.length * (1 - η / pj η h.length) := by
  have : pj η (h ++ [a]).length = pj η h.length - η := by
    unfold pj; rw [List.length_append, List.length_singleton]; push_cast; ring
  rw [this]; field_simp

include w0 η0

theorem mloss_bounds (hw : ∀ f, w f ≤ ω) (ω0 : 0 ≤ ω) (c0 : ∀ o, 0 ≤ c o) (he : e ≤ 3)
    (cA : ∀ o, c o ≠ 0 → (A o).card = e) (hp : 0 < pj η h.length) (ρ0 : 0 ≤ ρ)
    (hρ : ∀ v ∈ alive X h, |rem X w η h v - η / pj η h.length| ≤ η / pj η h.length * ρ) :
    |mloss X w η c A h - e * (η / pj η h.length) * cnt X c A h| ≤
      cnt X c A h * (η / pj η h.length * (3 * ρ + 9 * (ω / pj η h.length ^ 3))) := by
  set p := pj η h.length with hpd
  set x := η / p with hx
  have x0 : 0 ≤ x := div_nonneg η0 hp.le
  have e1 : mloss X w η c A h - e * x * cnt X c A h =
      ∑ o, if A o ⊆ alive X h then c o * (hit X w η h (A o) - e * x) else 0 := by
    unfold mloss cnt
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    split_ifs <;> ring
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold cnt
  rw [sum_mul]
  refine sum_le_sum fun o _ => ?_
  split_ifs with al
  · rw [abs_mul, abs_of_nonneg (c0 o)]
    rcases eq_or_ne (c o) 0 with z | z
    · rw [z, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (c0 o)
    have card := cA o z
    have u1 := hit_le (X := X) w0 η0 h (A o)
    have u2 := le_hit (X := X) hw w0 ω0 η0 h (A o) (by omega)
    have u3 : |∑ v ∈ A o, rem X w η h v - e * x| ≤ e * (x * ρ) := by
      have : ∑ v ∈ A o, rem X w η h v - e * x = ∑ v ∈ A o, (rem X w η h v - x) := by
        rw [sum_sub_distrib, sum_const, card, nsmul_eq_mul]
      rw [this]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v hv => hρ v (al hv)).trans (le_of_eq ?_))
      rw [sum_const, card, nsmul_eq_mul]
    have u4 : (e : ℝ) * (x * ρ) ≤ 3 * (x * ρ) := mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)
    have u5 : η * ω / p ^ 4 = x * (ω / p ^ 3) := by rw [hx]; field_simp
    rw [← hpd, u5] at u2
    have u6 := abs_le.1 u3
    have u7 : 0 ≤ x * (ω / p ^ 3) := by positivity
    rw [abs_le]
    constructor <;> nlinarith [u6.1, u6.2]
  · rw [abs_zero, zero_mul]

theorem mean_cnt_div (g : Go Y δ X w η h) (q : ℝ) :
    (ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a]) / q) h = (cnt X c A h - mloss X w η c A h) / q := by
  have : (fun a => cnt X c A (h ++ [a]) / q) = fun a => q⁻¹ * cnt X c A (h ++ [a]) := by funext a; ring
  rw [this, Kern.mean_mul, mean_cnt w0 η0 g]
  unfold mloss; ring

/-- **The drift.** -/
theorem drift_le (g : Go Y δ X w η h) (hw : ∀ f, w f ≤ ω) (ω0 : 0 ≤ ω) (c0 : ∀ o, 0 ≤ c o) (he : e = 1 ∨ e = 3)
    (cA : ∀ o, c o ≠ 0 → (A o).card = e) (hp : 0 < pj η h.length) (hη : η / pj η h.length ≤ 1 / 2) (ρ0 : 0 ≤ ρ)
    (hρ : ∀ v ∈ alive X h, |rem X w η h v - η / pj η h.length| ≤ η / pj η h.length * ρ)
    (hy : cnt X c A h ≤ 2 * pj η h.length ^ e) :
    |(ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a]) / pj η (h ++ [a]).length ^ e) h -
      cnt X c A h / pj η h.length ^ e| ≤
      48 * (η / pj η h.length) * (ρ + η / pj η h.length + 3 * (ω / pj η h.length ^ 3)) := by
  simp only [pj_succ hp.ne']
  rw [mean_cnt_div w0 η0 g]
  have b := mloss_bounds w0 η0 hw ω0 c0 (by omega) cA hp ρ0 hρ
  have q0 : 0 ≤ ω / pj η h.length ^ 3 := by positivity
  refine (alg_drift he hp (by positivity) hη (cnt_nonneg X c A c0 h) hy (by positivity) b).trans (le_of_eq ?_)
  ring

theorem mloss_le (g : Go Y δ X w η h) (c0 : ∀ o, 0 ≤ c o) (κ0 : 0 ≤ κ₀)
    (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ₀) : 0 ≤ mloss X w η c A h ∧ mloss X w η c A h ≤ 4 * κ₀ := by
  rw [mloss_eq]
  constructor
  · exact sum_nonneg fun f _ => mul_nonneg (rate_nonneg X w η w0 η0 h f) (loss_nonneg X c A c0 h f)
  · calc _ ≤ ∑ f, rate X w η h f * (4 * κ₀) :=
          sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (loss_le c0 hκ f) (rate_nonneg X w η w0 η0 h f)
      _ = (∑ f, rate X w η h f) * (4 * κ₀) := by rw [sum_mul]
      _ ≤ 1 * (4 * κ₀) := mul_le_mul_of_nonneg_right g.2 (by positivity)
      _ = _ := one_mul _

/-- **The increments.** -/
theorem jump_le (g : Go Y δ X w η h) (c0 : ∀ o, 0 ≤ c o) (κ0 : 0 ≤ κ₀)
    (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ₀) {q : ℝ} (q0 : 0 < q) (a : Option F) :
    |cnt X c A (h ++ [a]) / q - (ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a]) / q) h| ≤ 4 * κ₀ / q := by
  rw [mean_cnt_div w0 η0 g, cnt_step, ← sub_div, abs_div, abs_of_pos q0]
  refine div_le_div_of_nonneg_right ?_ q0.le
  have m := mloss_le w0 η0 g c0 κ0 hκ
  have l : 0 ≤ a.elim 0 (loss X c A h) ∧ a.elim 0 (loss X c A h) ≤ 4 * κ₀ := by
    rcases a with _ | f
    · simpa using κ0
    · exact ⟨loss_nonneg X c A c0 h f, loss_le c0 hκ f⟩
  rw [abs_le]; constructor <;> linarith [m.1, m.2, l.1, l.2]

/-- **The variance.** -/
theorem var_cnt_le (g : Go Y δ X w η h) (c0 : ∀ o, 0 ≤ c o) (κ0 : 0 ≤ κ₀)
    (hκ : ∀ v, ∑ o, (if v ∈ A o then c o else 0) ≤ κ₀) {q : ℝ} (q0 : 0 < q) :
    (ker Y δ X w η w0 η0).mean (fun a => (cnt X c A (h ++ [a]) / q -
      (ker Y δ X w η w0 η0).mean (fun a => cnt X c A (h ++ [a]) / q) h) ^ 2) h ≤ 4 * κ₀ * mloss X w η c A h / q ^ 2 := by
  refine (var_le _ _ (cnt X c A h / q) h).trans ?_
  rw [mean_ker w0 η0 g, cnt_none, sub_self, mloss_eq, mul_sum, sum_div]
  rw [zero_pow two_ne_zero, zero_add]
  refine sum_le_sum fun f _ => ?_
  rw [cnt_some]
  have l0 := loss_nonneg X c A c0 h f
  have l1 := loss_le (X := X) (h := h) c0 hκ f
  have r := rate_nonneg X w η w0 η0 h f
  have : ((cnt X c A h - loss X c A h f) / q - cnt X c A h / q) ^ 2 = loss X c A h f * loss X c A h f / q ^ 2 := by ring
  rw [this, sub_zero, mul_div_assoc', ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc _ ≤ rate X w η h f * (4 * κ₀ * loss X c A h f) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 l0) r
    _ = _ := by ring

end Groups.Grd
