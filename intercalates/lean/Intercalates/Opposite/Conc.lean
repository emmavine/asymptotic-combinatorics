module

public import Intercalates.Opposite.Drift

@[expose] public section

/-!
# Lemma 9, first part: `V^A` is concentrated
-/

namespace Intercalates.Opposite

open Finset Equiv
open Intercalates Intercalates.Cov
open Schedules (Kern)

variable {n : ℕ}

theorem Rn_pow {n : ℕ} (n0 : (0 : ℝ) < n) : (n : ℝ) * Rn n ≤ (n : ℝ) ^ ((9 : ℝ) / 5) ∨ (n : ℝ) < 1 := by
  rcases lt_or_ge (n : ℝ) 1 with q | q
  · exact Or.inr q
  left
  unfold Rn
  have e : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 5) = (n : ℝ) ^ ((8 : ℝ) / 5) := by
    rw [show (8 : ℝ) / 5 = 1 + 3 / 5 by norm_num, Real.rpow_add n0, Real.rpow_one]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le q (by norm_num)

theorem sqrt_scale {n : ℕ} {V1 : ℝ} (V0 : 0 ≤ V1) (n0 : (0 : ℝ) < n) :
    Real.sqrt (n * (V1 * ((n : ℝ) ^ 2 * Rn n))) = Real.sqrt V1 * (n : ℝ) ^ ((9 : ℝ) / 5) := by
  have e : (n : ℝ) * (V1 * ((n : ℝ) ^ 2 * Rn n)) = V1 * ((n : ℝ) ^ ((9 : ℝ) / 5)) ^ 2 := by
    have : ((n : ℝ) ^ ((9 : ℝ) / 5)) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 * Rn n) := by
      unfold Rn
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((9 : ℝ) / 5)) 2, ← Real.rpow_mul n0.le, ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_add n0]
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add n0]
      norm_num
    rw [this]; ring
  rw [e, Real.sqrt_mul V0, Real.sqrt_sq (Real.rpow_nonneg n0.le _)]

set_option maxHeartbeats 1600000 in
/-- **Lemma 9**, first part, with all the inputs. -/
theorem conc (hExp : Expansion) (hVar : VarianceBound) (hReg : RegularWhp) (hCod : CodegreeSum)
    (hCol : CollisionVariance) (hSq : SquaresConc) (hAny : VarianceAny) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A : Finset ℕ, ∃ v : ℕ → ℝ, ∀ t ≤ n / 1000,
      (qKern n).E t (fun h => |VA A h - v t|) [] ≤ C * (n : ℝ) ^ ((9 : ℝ) / 5) := by
  obtain ⟨Cr₀, n₁, mr⟩ := stepMeanRow hExp
  obtain ⟨Ce₀, n₂, exp⟩ := hExp
  obtain ⟨C4₀, n₃, var⟩ := hVar
  obtain ⟨n₄, big⟩ := bigOf hReg
  obtain ⟨C5₀, n₅, cod⟩ := hCod
  obtain ⟨C10₀, n₆, col⟩ := hCol
  obtain ⟨C8₀, n₇, sqc⟩ := hSq
  obtain ⟨C7₀, n₈, any⟩ := hAny
  set Cr := max Cr₀ 0 with hCr
  set Ce := max Ce₀ 0 with hCe
  set C4 := max C4₀ 0 with hC4
  set C5 := max C5₀ 0 with hC5
  set C10 := max C10₀ 0 with hC10
  set C8 := max C8₀ 0 with hC8
  set C7 := max C7₀ 0 with hC7
  have Cr0 : 0 ≤ Cr := le_max_right _ _
  have Ce0 : 0 ≤ Ce := le_max_right _ _
  have C40 : 0 ≤ C4 := le_max_right _ _
  have C50 : 0 ≤ C5 := le_max_right _ _
  have C100 : 0 ≤ C10 := le_max_right _ _
  have C80 : 0 ≤ C8 := le_max_right _ _
  have C70 : 0 ≤ C7 := le_max_right _ _
  obtain ⟨n₉, hn₉⟩ := exists_nat_ge (23 + 8 * C8)
  set E1 := 6 * Ce + Cr + 4 + 8 * C8 with hE1
  set V1 := 3 * (C4 * C5 + C7 + C10) with hV1
  have E10 : 0 ≤ E1 := by positivity
  have V10 : 0 ≤ V1 := by positivity
  refine ⟨2 * E1 + 2 * Real.sqrt V1 + 1, n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + n₉, fun n hn A => ?_⟩
  have b := big n (by omega)
  obtain ⟨R1, RN, -⟩ := Rn_bounds b
  have R0 : 0 ≤ Rn n := by linarith
  have nL : (10000000000 : ℝ) ≤ n := by exact_mod_cast b.large
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n9 : 23 + 8 * C8 ≤ n := hn₉.trans (by exact_mod_cast (show n₉ ≤ n by omega))
  obtain ⟨k, hk⟩ := sqc n (by omega)
  have hk' : ∀ t ≤ n / 1000, (qKern n).E t (fun h => |(squares (hostG h) : ℝ) - k t|) [] ≤ C8 * ((n : ℝ) ^ 2 * Rn n) :=
    fun t ht => (hk t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- the deterministic values `k t` are at most `(1 + C8) n^4`
  have kb : ∀ t ≤ n / 1000, |k t| ≤ (1 + C8) * (n : ℝ) ^ 4 := by
    intro t ht
    have d := (abs_E_sub_le (qKern n) t (fun h => (squares (hostG h) : ℝ)) (k t)).trans (hk' t ht)
    have u : (qKern n).E t (fun h => (squares (hostG h) : ℝ)) [] ≤ (n : ℝ) ^ 4 := by
      refine ((qKern n).E_mono fun h _ => squares_le (hostG h)).trans (le_of_eq ?_)
      exact (qKern n).E_const _ _ _
    have l : 0 ≤ (qKern n).E t (fun h => (squares (hostG h) : ℝ)) [] := (qKern n).E_nonneg fun h => Nat.cast_nonneg _
    have w : (n : ℝ) ^ 2 * Rn n ≤ (n : ℝ) ^ 4 := by
      have h1 : (n : ℝ) ^ 2 * Rn n ≤ (n : ℝ) ^ 2 * n := mul_le_mul_of_nonneg_left RN (by positivity)
      have h2 : (n : ℝ) ^ 2 * n = (n : ℝ) ^ 3 := by ring
      exact (h1.trans_eq h2).trans (pow_le_pow_right₀ n1 (by norm_num))
    have w' := mul_le_mul_of_nonneg_left w C80
    obtain ⟨d1, d2⟩ := abs_le.1 d
    rw [abs_le]; constructor <;> linarith [pow_nonneg n0.le 4]
  have facts : ∀ t : ℕ, t ≤ n / 1000 → 0 < (n : ℝ) - t ∧ (n : ℝ) / 2 ≤ (n : ℝ) - t ∧ 1000 * (t : ℝ) ≤ n ∧
      1 / ((n : ℝ) - t) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
    intro t ht
    have s := sizes_of b ht
    have i := inv_j_sq s (x := 1) zero_le_one
    rw [mul_one] at i
    exact ⟨s.j.1, s.j.2.1, s.small, i⟩
  set ε : List (Perm (Fin n)) → ℝ := fun h =>
    (6 * Ce + Cr + 4) * Rn n + 8 * |(squares (hostG h) : ℝ) - k h.length| / (n : ℝ) ^ 2 with hε
  set v : List (Perm (Fin n)) → ℝ := fun h => 3 * (C4 / n *
    (∑ e ∈ edges (hostG h), ((cA A h e : ℝ) - aA A h.length * ((h.length : ℝ) / n)) ^ 2) + C7 * n +
      C10 * ((n : ℝ) ^ 2 * Rn n)) with hv
  have small : ∀ t < n / 1000, (qKern n).E t ε [] ≤ E1 * Rn n := by
    intro t ht
    have e : (qKern n).E t ε [] = (6 * Ce + Cr + 4) * Rn n +
        8 / (n : ℝ) ^ 2 * (qKern n).E t (fun h => |(squares (hostG h) : ℝ) - k t|) [] := by
      rw [← (qKern n).E_mul, ← (qKern n).E_const t ((6 * Ce + Cr + 4) * Rn n) [], ← (qKern n).E_add]
      refine (qKern n).E_congr fun h hl => ?_
      have hl' : h.length = t := by simpa using hl
      simp only [hε, hl']; ring
    rw [e]
    have r := mul_le_mul_of_nonneg_left (hk' t ht.le) (show 0 ≤ 8 / (n : ℝ) ^ 2 by positivity)
    have q : 8 / (n : ℝ) ^ 2 * (C8 * ((n : ℝ) ^ 2 * Rn n)) = 8 * C8 * Rn n := by field_simp
    rw [q] at r
    rw [hE1]; linarith
  have vsmall : ∀ t < n / 1000, (qKern n).E t v [] ≤ V1 * ((n : ℝ) ^ 2 * Rn n) := by
    intro t ht
    have e : (qKern n).E t v [] = 3 * (C4 / n * (qKern n).E t (fun h => ∑ e ∈ edges (hostG h),
        ((cA A h e : ℝ) - aA A t * ((t : ℝ) / n)) ^ 2) [] + (C7 * n + C10 * ((n : ℝ) ^ 2 * Rn n))) := by
      rw [← (qKern n).E_mul, ← (qKern n).E_const t (C7 * n + C10 * ((n : ℝ) ^ 2 * Rn n)) [], ← (qKern n).E_add,
        ← (qKern n).E_mul]
      refine (qKern n).E_congr fun h hl => ?_
      have hl' : h.length = t := by simpa using hl
      simp only [hv, hl']; ring
    rw [e]
    have r := (cod n (by omega) A t ht.le).trans
      (mul_le_mul_of_nonneg_right (le_max_left C5₀ 0) (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3))
    have r' := mul_le_mul_of_nonneg_left r (show 0 ≤ C4 / n by positivity)
    have q : C4 / n * (C5 * (n : ℝ) ^ 3) = C4 * C5 * (n : ℝ) ^ 2 := by field_simp
    rw [← hC5, q] at r'
    have p1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Rn n := le_mul_of_one_le_right (by positivity) R1
    have p2 : (n : ℝ) ≤ (n : ℝ) ^ 2 * Rn n := le_trans (by nlinarith) p1
    have m1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg C40 C50)
    have m2 := mul_le_mul_of_nonneg_left p2 C70
    rw [hV1]; linarith
  have lb : ∀ t < n / 1000, 0 ≤ lamV n t ∧ lamV n t ≤ 5 / n := by
    intro t ht
    obtain ⟨j0, j1, -, -⟩ := facts t ht.le
    unfold lamV
    set j := (n : ℝ) - t
    have h1 : 1 / j ^ 2 ≤ 1 / j := by
      refine one_div_le_one_div_of_le j0 ?_
      rw [sq]; exact le_mul_of_one_le_left j0.le (by linarith)
    have h2 : 0 ≤ 1 / j ^ 2 := by positivity
    have h3 : 2 / j ≤ 5 / n := by rw [div_le_div_iff₀ j0 n0]; linarith
    have h4 : 2 / j = 2 * (1 / j) := by ring
    have h5 : 0 ≤ 1 / j := by positivity
    exact ⟨by linarith, by linarith⟩
  have db : ∀ t < n / 1000, |dV n A k t| ≤ (n : ℝ) ^ 4 := by
    intro t ht
    obtain ⟨j0, j1, tn, i2⟩ := facts t ht.le
    have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have a0 := aA_nonneg A t
    have an : aA A t ≤ n := (aA_le A t).trans (by linarith)
    have t1 : (t : ℝ) ≤ n := by linarith
    have kt := kb t ht.le
    unfold dV
    set j := (n : ℝ) - t
    set a := aA A t
    have ij0 : 0 ≤ 1 / j ^ 2 := by positivity
    have b1 : |a * ((t : ℝ) - 1) * n / j| ≤ 2 * (n : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos j0, div_le_iff₀ j0, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_pos n0]
      have q : |(t : ℝ) - 1| ≤ n := by rw [abs_le]; constructor <;> linarith
      have h1 : a * |(t : ℝ) - 1| * n ≤ n * n * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul an q (abs_nonneg _) n0.le) n0.le
      have h2 := mul_le_mul_of_nonneg_left j1 (show (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 by positivity)
      linarith [show (n : ℝ) * n * n = 2 * (n : ℝ) ^ 2 * (n / 2) by ring]
    have b2 : |a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) / j ^ 2| ≤ (n : ℝ) ^ 2 := by
      have q : |(n : ℝ) - 2 * t + 1| ≤ 2 * n := by rw [abs_le]; constructor <;> linarith
      have e : a * ((n : ℝ) * ((n : ℝ) - 2 * t + 1) / 2) / j ^ 2 =
          a * (n * ((n : ℝ) - 2 * t + 1) / 2) * (1 / j ^ 2) := by ring
      rw [e, abs_mul, abs_of_nonneg ij0, abs_mul, abs_of_nonneg a0, abs_div, abs_mul, abs_of_pos n0,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h1 : a * (n * |(n : ℝ) - 2 * t + 1| / 2) ≤ n * (n * (2 * n) / 2) :=
        mul_le_mul an (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q n0.le) (by norm_num)) (by positivity) n0.le
      refine (mul_le_mul h1 i2 ij0 (by positivity)).trans ?_
      have : (n : ℝ) * (n * (2 * n) / 2) * (4 / (n : ℝ) ^ 2) = 4 * n := by field_simp
      rw [this, sq]
      exact mul_le_mul_of_nonneg_right (by linarith) n0.le
    have b3 : |(if t ∈ A then (Wd n t + 4 * k t) / 2 * (1 - 1 / n) / j ^ 2 else 0)| ≤ (20 + 8 * C8) * (n : ℝ) ^ 2 := by
      split_ifs
      swap
      · rw [abs_zero]; positivity
      have W : |Wd n t| ≤ 6 * (n : ℝ) ^ 4 := by
        have p2 : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ t0 t1 2
        have p3 : (t : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ t0 t1 3
        have q1 : (n : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 :=
          (mul_le_mul_of_nonneg_left p2 (by positivity)).trans (le_of_eq (by ring))
        have q2 : (n : ℝ) * (t : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 :=
          (mul_le_mul_of_nonneg_left p3 n0.le).trans (le_of_eq (by ring))
        have q3 : (n : ℝ) * (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 :=
          ((mul_le_mul_of_nonneg_left p2 n0.le).trans (le_of_eq (by ring : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3))).trans
            (pow_le_pow_right₀ n1 (by norm_num))
        have q4 : (n : ℝ) * t ≤ (n : ℝ) ^ 4 :=
          ((mul_le_mul_of_nonneg_left t1 n0.le).trans (le_of_eq (by ring : (n : ℝ) * n = (n : ℝ) ^ 2))).trans
            (pow_le_pow_right₀ n1 (by norm_num))
        have z1 : 0 ≤ (n : ℝ) ^ 2 * (t : ℝ) ^ 2 := by positivity
        have z2 : 0 ≤ (n : ℝ) * (t : ℝ) ^ 3 := by positivity
        have z3 : 0 ≤ (n : ℝ) * (t : ℝ) ^ 2 := by positivity
        have z4 : 0 ≤ (n : ℝ) * t := by positivity
        have z5 : 0 ≤ (n : ℝ) ^ 4 := by positivity
        unfold Wd
        rw [abs_le]; constructor <;> linarith
      have e : (Wd n t + 4 * k t) / 2 * (1 - 1 / n) / j ^ 2 =
          (Wd n t + 4 * k t) / 2 * (1 - 1 / n) * (1 / j ^ 2) := by ring
      have in1 : 0 ≤ 1 / (n : ℝ) := by positivity
      have in2 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; exact n1
      rw [e, abs_mul, abs_of_nonneg ij0, abs_mul, abs_of_nonneg (show 0 ≤ 1 - 1 / (n : ℝ) by linarith), abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have h1 : |Wd n t + 4 * k t| / 2 * (1 - 1 / n) ≤ (5 + 2 * C8) * (n : ℝ) ^ 4 := by
        have h2 : |Wd n t + 4 * k t| ≤ 6 * (n : ℝ) ^ 4 + 4 * ((1 + C8) * (n : ℝ) ^ 4) := by
          refine (abs_add_le _ _).trans (add_le_add W ?_)
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
          exact mul_le_mul_of_nonneg_left kt (by norm_num)
        refine (mul_le_of_le_one_right (by positivity) (by linarith)).trans ?_
        linarith
      refine (mul_le_mul h1 i2 ij0 (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
    have h1 : (23 + 8 * C8) * (n : ℝ) ^ 2 ≤ n * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right n9 (by positivity)
    have h2 : (n : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 :=
      (le_of_eq (by ring : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3)).trans (pow_le_pow_right₀ n1 (by norm_num))
    linarith
  have main := recursion b (VA A) (lamV n) (dV n A k) ε v (E1 * Rn n) (V1 * ((n : ℝ) ^ 2 * Rn n)) lb db
    (fun h hl _ => by
      obtain ⟨-, -, tn, -⟩ := facts h.length hl
      rw [abs_of_nonneg (VA_nonneg A h)]
      refine (VA_le A h).trans ?_
      have : (h.length : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) h.length]
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      exact (le_of_eq (by ring : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3)).trans (pow_le_pow_right₀ n1 (by norm_num)))
    (fun h => by simp only [hε]; positivity) (fun h => by simp only [hv]; positivity) vsmall
    (fun h hl g => by
      have host := isHost_of_rect g.1
      have ht : 1000 * h.length ≤ n := by omega
      refine drift Ce0 Cr0 b hl.le g (fun S hS hm h8 => ?_) ?_ k
      · exact ((exp n (by omega) (hostG h) h.length host ht S hS hm h8).2 (Rn n) R1 RN g.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · refine (mr n (by omega) A h g.1 ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
        have := aA_nonneg A h.length
        positivity)
    small
    (fun h hl g => by
      have host := isHost_of_rect g.1
      have ht : 1000 * h.length ≤ n := by omega
      refine var_step C70 C100 b hl.le g (fun w c => ?_) ?_ ?_
      · exact (var n (by omega) (hostG h) h.length host ht w c).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_max_left _ _) n0.le) (sum_nonneg fun _ _ => sq_nonneg _))
      · exact (any n (by omega) A h g.1 ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n0.le)
      · exact (col n (by omega) (hostG h) h.length host ht (Rn n) R1 RN g.2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  refine ⟨zrec (VA A []) (lamV n) (dV n A k), fun t ht => (main t ht).trans ?_⟩
  have tn : (t : ℝ) ≤ n := by
    obtain ⟨-, -, tn, -⟩ := facts t ht
    linarith [Nat.cast_nonneg (α := ℝ) t]
  set P := (n : ℝ) ^ ((9 : ℝ) / 5) with hP
  have P1 : 1 ≤ P := Real.one_le_rpow n1 (by norm_num)
  have h1 : (t : ℝ) * (E1 * Rn n) ≤ E1 * P := by
    have q := (Rn_pow n0).resolve_right (not_lt.2 n1)
    have h2 : (t : ℝ) * (E1 * Rn n) ≤ n * (E1 * Rn n) := mul_le_mul_of_nonneg_right tn (by positivity)
    have h3 := mul_le_mul_of_nonneg_left q E10
    linarith
  have h2 : Real.sqrt (t * (V1 * ((n : ℝ) ^ 2 * Rn n))) ≤ Real.sqrt V1 * P := by
    rw [hP, ← sqrt_scale V10 n0]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right tn (by positivity))
  linarith

end Intercalates.Opposite
