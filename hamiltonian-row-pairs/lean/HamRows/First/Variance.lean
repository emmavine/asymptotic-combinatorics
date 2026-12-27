module

public import HamRows.First.Moments

/-!
# The sum of the conditional variances

`M2 u m h` is the sum of the conditional variances of the first `m` rows. Two bounds for `E |M2 - V|`:
* `case_direct`, from the covariances only (enough for `m ≤ n^(1 - 7 δ)`);
* `case_squares`, through the sum of the squares `Φ` (for the larger `m`), with `l1_close`: `Φ → 1` in mean, by the reversal of the rows.
-/

@[expose] public section

namespace HamRows.First

open Finset Equiv Intercalates HamRows.Squares
open Schedules (Kern pathSum)
open Intercalates.Blocks (pathSum_range)
open scoped Classical

noncomputable section

variable {n m : ℕ} {q b : ℝ} {u : ℕ → ℕ → ℝ}

def M2 (u : ℕ → ℕ → ℝ) (m : ℕ) (h : List (Perm (Fin n))) : ℝ := ∑ s ∈ range m, cv u (h.take s)

theorem Vu_eq (u : ℕ → ℕ → ℝ) (m n : ℕ) : Vu u m n = ∑ s ∈ range m, tv u n s := by
  unfold Vu tv; rw [mul_sum]

theorem EDelta (m : ℕ) : (qKern n).E m DeltaL [] = ∑ s ∈ range m, (qKern n).E s Gh [] := by
  have : (qKern n).E m DeltaL [] = (qKern n).E m (fun h => ∑ s ∈ range m, Gh (h.take s)) [] :=
    Kern.E_congr _ fun h hl => by rw [DeltaL_eq]; simp only [List.length_nil, zero_add] at hl; rw [hl]
  rw [this, Kern.E_sum]
  exact sum_congr rfl fun s hs => Kern.E_take _ (mem_range.1 hs).le Gh

theorem case_direct (H : Hyp n m q b) (hu : Coef u) :
    (qKern n).E m (fun h => |M2 u m h - Vu u m n|) [] ≤ (qKern n).E m DeltaL [] + m * (m * q ^ 2 + (m : ℝ) ^ 2 * (b + q ^ 2)) := by
  have small := H.small
  have pt : (qKern n).E m (fun h => |M2 u m h - Vu u m n|) [] ≤
      (qKern n).E m (fun h => DeltaL h + m * (m * q ^ 2 + (m : ℝ) ^ 2 * (b + q ^ 2))) [] := by
    refine E_mono_rect (by omega) fun h hl hh => ?_
    unfold M2
    rw [Vu_eq, ← sum_sub_distrib, DeltaL_eq, hl]
    have one : ∀ s ∈ range m, |cv u (h.take s) - tv u n s| ≤ Gh (h.take s) + (m * q ^ 2 + (m : ℝ) ^ 2 * (b + q ^ 2)) := by
      intro s hs
      have hs := mem_range.1 hs
      have tl : (h.take s).length = s := take_len (by omega)
      have := var_close H hu (rect_take hh s) (by omega)
      rwa [tl] at this
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans (le_of_eq ?_))
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  refine pt.trans (le_of_eq ?_)
  rw [Kern.E_add, Kern.E_const]

/-! ## Through the squares -/

/-- The variance is at most the second moment. -/
theorem mean_center_sq (K : Kern (Perm (Fin n))) (f : Perm (Fin n) → ℝ) (h : List (Perm (Fin n))) :
    K.mean (fun σ => (f σ - K.mean f h) ^ 2) h ≤ K.mean (fun σ => f σ ^ 2) h := by
  have e : (fun σ => (f σ - K.mean f h) ^ 2) = fun σ => (f σ ^ 2 + -(2 * K.mean f h) * f σ) + K.mean f h ^ 2 := funext fun σ => by ring
  rw [e, Kern.mean_add, Kern.mean_add, Kern.mean_mul, Kern.mean_const]
  nlinarith [sq_nonneg (K.mean f h)]

/-- The sum of the squares of the increments. -/
def N2 (u : ℕ → ℕ → ℝ) (h : List (Perm (Fin n))) : ℝ := pathSum (fun h σ => xi u h σ ^ 2) h

theorem squares_var (hu : Coef u) (hm : 2 * m ≤ n) {F : ℝ}
    (four : ∀ h : List (Perm (Fin n)), Rect h → h.length < m → (qKern n).mean (fun σ => xi u h σ ^ 4) h ≤ F) :
    (qKern n).E m (fun h => |N2 u h - M2 u m h|) [] ≤ √(m * F) := by
  set z : List (Perm (Fin n)) → Perm (Fin n) → ℝ := fun h σ => xi u h σ ^ 2 - cv u h with hz
  have e : (qKern n).E m (fun h => |N2 u h - M2 u m h|) [] = (qKern n).E m (fun h => |pathSum z h|) [] := by
    refine Kern.E_congr _ fun h hl => ?_
    have hl : h.length = m := by simpa using hl
    unfold N2 M2
    rw [pathSum_range, pathSum_range, hl, ← sum_sub_distrib]
  rw [e]
  refine (Kern.E_abs_le_sqrt _ m _ _).trans (Real.sqrt_le_sqrt ?_)
  have z0 : ∀ h : List (Perm (Fin n)), h.length < m → (qKern n).mean (z h) h = 0 := fun h _ => by
    rw [hz]; dsimp only; rw [Kern.mean_sub, Kern.mean_const]; exact sub_self _
  rw [Schedules.Kern.E_pathSum_sq (qKern n) m z z0]
  have one : ∀ s ∈ range m, (qKern n).E s (fun h => (qKern n).mean (fun σ => z h σ ^ 2) h) [] ≤ F := by
    intro s hs
    have hs := mem_range.1 hs
    refine (E_mono_rect (g := fun _ => F) (by omega) fun h hl hh => ?_).trans (Kern.E_const _ _ _ _).le
    refine (mean_center_sq (qKern n) (fun σ => xi u h σ ^ 2) h).trans (le_trans (le_of_eq ?_) (four h hh (by omega)))
    refine congrArg (fun f => (qKern n).mean f h) (funext fun σ => ?_)
    ring
  refine (sum_le_sum one).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

theorem squares_phi (H : Hyp n m q b) (hu : Coef u) (he : Real.exp 1 / n ≤ q) (V0 : 0 < Vu u m n) :
    (qKern n).E m (fun h => |N2 u h - PhiL u h * Vu u m n|) [] ≤ 4 * (m * q) * (qKern n).E m DeltaL [] := by
  have small := H.small
  have q0 := H.q0
  have mq : 0 ≤ (m : ℝ) * q := mul_nonneg (Nat.cast_nonneg m) q0
  set ψ : List (Perm (Fin n)) → Perm (Fin n) → ℝ := fun h σ => Gh h * (2 * Wh h σ + 2 * (m * q)) with hψ
  have pt : (qKern n).E m (fun h => |N2 u h - PhiL u h * Vu u m n|) [] ≤ (qKern n).E m (pathSum ψ) [] := by
    refine E_mono_rect (by omega) fun h hl hh => ?_
    have e : PhiL u h * Vu u m n = ∑ s ∈ range m, (Yu u (h.take s) (row h s) - Real.exp 1 / n * ∑ r ∈ range s, u r s) ^ 2 := by
      unfold PhiL; rw [hl]; exact div_mul_cancel₀ _ V0.ne'
    unfold N2
    rw [e, pathSum_range, pathSum_range, hl, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
    have hs := mem_range.1 hs
    have tl : (h.take s).length = s := take_len (by omega)
    have hr := rect_take hh s
    have ne := H.next hr (by omega)
    set g := h.take s
    set σ := row h s
    set t := Real.exp 1 / n * ∑ r ∈ range s, u r s with ht
    have a : |mu u g - t| ≤ Gh g := by have := mu_close (u := u) ne hu; rwa [tl] at this
    have b1 := abs_Yu_le hu g σ
    have b2 := abs_mu_le H hu hr (by omega)
    have b3 : |t| ≤ m * q := by
      rw [ht, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      refine mul_le_mul ?_ he (by positivity) (Nat.cast_nonneg m)
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hu r s).trans ?_)
      rw [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.2 hs.le
    have e : xi u g σ ^ 2 - (Yu u g σ - t) ^ 2 = -(mu u g - t) * (2 * Yu u g σ - mu u g - t) := by unfold xi; ring
    rw [e, abs_mul, abs_neg]
    refine mul_le_mul a ?_ (abs_nonneg _) (Gh_nonneg _)
    have c1 := abs_sub (2 * Yu u g σ - mu u g) t
    have c2 := abs_sub (2 * Yu u g σ) (mu u g)
    rw [abs_mul, abs_two] at c2
    linarith
  refine pt.trans ?_
  rw [Schedules.Kern.E_pathSum, EDelta, mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hs := mem_range.1 hs
  rw [← Kern.E_mul]
  refine E_mono_rect (by omega) fun h hl hh => ?_
  have ne := H.next hh (by omega)
  have e : ψ h = fun σ => 2 * Gh h * Wh h σ + 2 * Gh h * (m * q) := funext fun σ => by rw [hψ]; ring
  rw [e, mean_ex ne, ex_add, ex_const ne, ex_const_mul]
  have w1 : ex (hostG h) (fun σ => Wh h σ) ≤ m * q := (ex_Wh h).le.trans (sum_pH_le H hh (by omega))
  have := mul_le_mul_of_nonneg_left w1 (by have := Gh_nonneg h; positivity : 0 ≤ 2 * Gh h)
  linarith

theorem case_squares (H : Hyp n m q b) (hu : Coef u) (he : Real.exp 1 / n ≤ q) (V0 : 0 < Vu u m n) {F : ℝ}
    (four : ∀ h : List (Perm (Fin n)), Rect h → h.length < m → (qKern n).mean (fun σ => xi u h σ ^ 4) h ≤ F) :
    (qKern n).E m (fun h => |M2 u m h - Vu u m n|) [] ≤
      √(m * F) + 4 * (m * q) * (qKern n).E m DeltaL [] + Vu u m n * (qKern n).E m (fun h => |PhiL u h - 1|) [] := by
  have small := H.small
  refine le_trans (Kern.E_mono (qKern n) (g := fun h => (|N2 u h - M2 u m h| + |N2 u h - PhiL u h * Vu u m n|) +
    Vu u m n * |PhiL u h - 1|) fun h _ => ?_) ?_
  · have e : M2 u m h - Vu u m n = -(N2 u h - M2 u m h) + (N2 u h - PhiL u h * Vu u m n) + Vu u m n * (PhiL u h - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
    · rw [abs_neg]
    · rw [abs_mul, abs_of_pos V0]
  · rw [Kern.E_add, Kern.E_add, Kern.E_mul]
    exact add_le_add (add_le_add (squares_var hu (by omega) four) (squares_phi H hu he V0)) le_rfl

/-! ## The sum of the squares in mean -/

/-- `E |Φ - 1|`, from the reversed sum, the distance of the laws and the tail of the row sums. -/
theorem l1_close (hu : Coef u) (hm : 2 * m ≤ n) (m0 : 0 < m) (n3 : 3 ≤ n) {c w P ε d : ℝ} (hc : 0 < c)
    (hV : c * m ≤ Vu u m n) (hw : 3 ≤ w) (hB : 1 ≤ 4 * w ^ 2 / c) (H : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
      ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ P) (core : (qKern n).E m (fun h => |PhiL u h.reverse - 1|) [] ≤ ε)
    (hd : LatinSeq.tvDist n m ≤ d) :
    (qKern n).E m (fun h => |PhiL u h - 1|) [] ≤ ε + 4 * (4 * w ^ 2 / c) * d + 4 * (n : ℝ) ^ 2 / c * (m * P) := by
  set B := 4 * w ^ 2 / c with hBd
  have B0 : 0 < B := by linarith
  have mn : m ≤ n := by omega
  have n3r : (3 : ℝ) ≤ n := by exact_mod_cast n3
  have rev := rev_close mn (fun h => B⁻¹ * |min (PhiL u h) B - 1|) fun h => by
    have a : 0 ≤ min (PhiL u h) B := le_min (PhiL_nonneg u h) B0.le
    have a' : min (PhiL u h) B ≤ B := min_le_right _ _
    rw [abs_of_nonneg (by positivity), inv_mul_le_iff₀ B0, mul_one]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [Kern.E_mul, Kern.E_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 B0), inv_mul_le_iff₀ B0] at rev
  have near : (qKern n).E m (fun h => |min (PhiL u h.reverse) B - 1|) [] ≤ ε :=
    (Kern.E_mono _ fun h _ => min_close hB).trans core
  have pt : (qKern n).E m (fun h => |PhiL u h - 1|) [] ≤ (qKern n).E m (fun h => |min (PhiL u h) B - 1| + 4 * (n : ℝ) ^ 2 / c *
      ∑ s ∈ range m, if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0) [] := by
    refine Kern.E_mono _ fun h hl => ?_
    have hl : h.length = m := by simpa using hl
    have z : ∀ s ∈ range m, (0 : ℝ) ≤ if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0 := fun s _ => by split_ifs <;> norm_num
    by_cases c1 : ∃ s < m, w ≤ Wh (h.take s) (row h s)
    · obtain ⟨s, hs, c1⟩ := c1
      have a : (1 : ℝ) ≤ ∑ s ∈ range m, if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0 :=
        le_trans (by rw [if_pos c1]) (single_le_sum z (mem_range.2 hs))
      have b := PhiL_le hu (h := h) (by omega) (by omega) hc (by rw [hl]; exact hV) n3r fun s hs => by
        unfold Wh
        refine (sum_le_sum fun r _ => hamI_le_one _ _).trans ?_
        rw [sum_const, card_range, nsmul_eq_mul, mul_one, List.length_take]
        exact_mod_cast (by omega : min s h.length ≤ n)
      have g : 0 ≤ 4 * (n : ℝ) ^ 2 / c := by positivity
      have a' := mul_le_mul_of_nonneg_left a g
      have p0 := PhiL_nonneg u h
      have m1 : 0 ≤ min (PhiL u h) B := le_min p0 B0.le
      rcases le_total (PhiL u h) B with c2 | c2
      · rw [min_eq_left c2]
        exact le_add_of_nonneg_right (mul_nonneg g (sum_nonneg z))
      · have x := abs_nonneg (min (PhiL u h) B - 1)
        have y : |PhiL u h - 1| ≤ PhiL u h := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith
    · push Not at c1
      have b := PhiL_le hu (h := h) (by omega) (by omega) hc (by rw [hl]; exact hV) hw fun s hs => (c1 s (by omega)).le
      rw [min_eq_left b]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg z))
  refine pt.trans ?_
  rw [Kern.E_add, Kern.E_mul, Kern.E_sum]
  have tail : ∑ s ∈ range m, (qKern n).E m (fun h => if w ≤ Wh (h.take s) (row h s) then (1 : ℝ) else 0) [] ≤ m * P := by
    refine (sum_le_sum fun s hs => row_tail (w := w) (P := P) hm H (mem_range.1 hs)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have t := mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ 4 * (n : ℝ) ^ 2 / c)
  have r := (abs_le.1 rev).2
  have dd := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 * B)
  linarith

end

end HamRows.First
