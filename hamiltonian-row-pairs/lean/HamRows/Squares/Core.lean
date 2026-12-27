module

public import HamRows.Squares.Mart

/-!
# The reversed sum of the squares is close to `V` in mean

`core_bound`: `E |∑ D_s² - V|` is bounded by explicit terms, all small with respect to `m² / n`.
-/

@[expose] public section

namespace HamRows.Squares

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

variable {n m : ℕ} {q b : ℝ} {a : ℕ → ℕ → ℝ} {h : List (Perm (Fin n))}

/-- `∑_{r > s} |p_{s,r} - e / n|`. -/
def Gs (h : List (Perm (Fin n))) (s : ℕ) : ℝ :=
  ∑ r ∈ range h.length, if s < r then |pH (h.take r) s - Real.exp 1 / n| else 0

theorem Gs_nonneg (h : List (Perm (Fin n))) (s : ℕ) : 0 ≤ Gs h s := sum_nonneg fun r _ => by split_ifs <;> positivity

theorem sum_Gs (h : List (Perm (Fin n))) : ∑ s ∈ range h.length, Gs h s = DeltaL h := by
  unfold Gs DeltaL
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  exact (sum_lt_ite (fun s => |pH (h.take r) s - Real.exp 1 / n|) (mem_range.1 hr).le).symm

theorem Dd_sub (ha : ∀ r s, |a r s| ≤ 1) (h : List (Perm (Fin n))) (s : ℕ) : |Dd a h s - Dt a h s| ≤ Gs h s := by
  unfold Dd Dt Gs
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  split_ifs with sr
  · have e : a r s * (hamI (row h s) (row h r) - Real.exp 1 / n) - a r s * chi (h.take r) s (row h r) =
        a r s * (pH (h.take r) s - Real.exp 1 / n) := by unfold chi; rw [row_take sr]; ring
    rw [e, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha r s)
  · simp

/-- The conditional probabilities are close to `e / n`. -/
def Near (n m : ℕ) (q : ℝ) : Prop :=
  ∀ h : List (Perm (Fin n)), Rect h → h.length ≤ m → ∀ s < h.length, |pH h s - Real.exp 1 / n| ≤ q

theorem take_len {r : ℕ} (hr : r < h.length) : (h.take r).length = r := by rw [List.length_take]; omega

theorem Gs_le (N : Near n m q) (q0 : 0 ≤ q) (hh : Rect h) (hl : h.length ≤ m) (s : ℕ) : Gs h s ≤ m * q := by
  unfold Gs
  have : ∀ r ∈ range h.length, (if s < r then |pH (h.take r) s - Real.exp 1 / n| else 0) ≤ q := by
    intro r hr
    have hr := mem_range.1 hr
    split_ifs with sr
    · exact N _ (rect_take hh r) (by rw [take_len hr]; omega) s (by rw [take_len hr]; exact sr)
    · exact q0
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hl) q0

theorem squares_close (N : Near n m q) (q0 : 0 ≤ q) (ha : ∀ r s, |a r s| ≤ 1) (hh : Rect h) (hl : h.length ≤ m) {η : ℝ} (hη : 0 < η) :
    |∑ s ∈ range h.length, Dd a h s ^ 2 - S2 a h| ≤ η * S2 a h + (1 + 1 / η) * (m * q) * DeltaL h := by
  unfold S2
  rw [← sum_sub_distrib, ← sum_Gs, mul_sum, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  set d := Dt a h s
  set g := Dd a h s - d with hg
  have e : Dd a h s ^ 2 - d ^ 2 = g ^ 2 + 2 * g * d := by rw [hg]; ring
  have g1 : |g| ≤ Gs h s := Dd_sub ha h s
  have g2 : g ^ 2 ≤ m * q * Gs h s := by
    rw [← sq_abs, sq]
    exact mul_le_mul (g1.trans (Gs_le N q0 hh hl s)) g1 (abs_nonneg _) (by positivity)
  have am : |2 * g * d| ≤ η * d ^ 2 + 1 / η * g ^ 2 := by
    have h1 : 0 ≤ (η * |d| - |g|) ^ 2 / η := by positivity
    have h2 : (η * |d| - |g|) ^ 2 / η = η * |d| ^ 2 + 1 / η * |g| ^ 2 - 2 * |g| * |d| := by field_simp; ring
    rw [sq_abs, sq_abs] at h2
    rw [abs_mul, abs_mul, abs_two]
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg g)]
  have := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 1 + 1 / η)
  linarith

/-- The limit variance, with the reversed coefficients. -/
def Va (a : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ := Real.exp 1 / n * ∑ r ∈ range m, ∑ s ∈ range r, a r s ^ 2

theorem brackets_close (H : Hyp n m q b) (ha : ∀ r s, |a r s| ≤ 1) (hh : Rect h) (hl : h.length = m) :
    |Vt a h - Va a m n| ≤ DeltaL h + m * (m * q ^ 2) := by
  have q0 := H.q0
  unfold Vt Va DeltaL
  rw [hl, mul_sum, ← sum_sub_distrib]
  have one : ∀ r ∈ range m, |∑ s ∈ range r, a r s ^ 2 * (pH (h.take r) s * (1 - pH (h.take r) s)) - Real.exp 1 / n * ∑ s ∈ range r, a r s ^ 2| ≤
      ∑ s ∈ range r, |pH (h.take r) s - Real.exp 1 / n| + m * q ^ 2 := by
    intro r hr
    have hr := mem_range.1 hr
    rw [mul_sum, ← sum_sub_distrib]
    have two : ∀ s ∈ range r, |a r s ^ 2 * (pH (h.take r) s * (1 - pH (h.take r) s)) - Real.exp 1 / n * a r s ^ 2| ≤
        |pH (h.take r) s - Real.exp 1 / n| + q ^ 2 := by
      intro s hs
      set p := pH (h.take r) s
      have p0 : 0 ≤ p := pH_nonneg _ _
      have tl : (h.take r).length = r := take_len (by omega)
      have p1 : p ≤ q := H.one _ (rect_take hh r) (by omega) s (by rw [tl]; exact mem_range.1 hs)
      have e : a r s ^ 2 * (p * (1 - p)) - Real.exp 1 / n * a r s ^ 2 = a r s ^ 2 * ((p - Real.exp 1 / n) - p ^ 2) := by ring
      have a1 : a r s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (ha _ _)
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) a1).trans ((abs_sub _ _).trans ?_)
      rw [abs_of_nonneg (sq_nonneg p)]
      exact add_le_add le_rfl (pow_le_pow_left₀ p0 p1 2)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum two).trans ?_)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr.le) (sq_nonneg q))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

/-- **The reversed sum of the squares.** -/
theorem core_bound (H : Hyp n m q b) (N : Near n m q) (ha : ∀ r s, |a r s| ≤ 1) {η : ℝ} (hη : 0 < η) :
    (qKern n).E m (fun h => |∑ s ∈ range m, Dd a h s ^ 2 - Va a m n|) [] ≤
      η * (m * (m * q)) + ((1 + 1 / η) * (m * q) + 1) * (qKern n).E m DeltaL [] + m * (m * q ^ 2) +
        √(m * ((q + m * (b + q ^ 2)) * (8 * (m * (m * q)) + 2 * m))) := by
  have small := H.small
  have q0 := H.q0
  have key : (qKern n).E m (fun h => |∑ s ∈ range m, Dd a h s ^ 2 - Va a m n|) [] ≤
      (qKern n).E m (fun h => η * S2 a h + (((1 + 1 / η) * (m * q) + 1) * DeltaL h + (m * (m * q ^ 2) + |Rr a h|))) [] := by
    refine E_mono_rect (by omega) fun h hl hh => ?_
    have x := squares_close N q0 ha hh hl.le hη
    have y := brackets_close H ha hh hl
    rw [hl] at x
    have e : ∑ s ∈ range m, Dd a h s ^ 2 - Va a m n = (∑ s ∈ range m, Dd a h s ^ 2 - S2 a h) + (Rr a h + (Vt a h - Va a m n)) := by
      unfold Rr; ring
    rw [e]
    have t1 := abs_add_le (∑ s ∈ range m, Dd a h s ^ 2 - S2 a h) (Rr a h + (Vt a h - Va a m n))
    have t2 := abs_add_le (Rr a h) (Vt a h - Va a m n)
    linarith
  refine key.trans ?_
  rw [Kern.E_add, Kern.E_mul, Kern.E_add, Kern.E_mul, Kern.E_add, Kern.E_const]
  have s := mul_le_mul_of_nonneg_left (S2_E H ha m le_rfl) hη.le
  have r := (Kern.E_abs_le_sqrt (qKern n) m (Rr a) []).trans (Real.sqrt_le_sqrt (Rr_E H ha))
  linarith

end

end HamRows.Squares
