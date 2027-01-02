module

public import Duplex.Weights.Perron
public import Duplex.Closure.Core

@[expose] public section

/-!
# Spectral gap of a density with small variance

A bounded density with sums `n` at all letters and with variance at most `1/4 + 10^(-6)` has a spectral gap. At the bound for
the variance alone, equality would force the products of the values of an eigenfunction at two letters of a cell to be equal for
the three pairs of letters. This is not possible for bounded functions which are centered on each type.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense Duplex.Closure

noncomputable section

variable {n : ℕ} {L : Square n} {p : Cell n → ℝ}

/-- A density on the whole square, with sums `n` at all letters. -/
structure Profile (L : Square n) (p : Cell n → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ p e
  sum : ∀ v, ∑ e with v ∈ latin L e, p e = n
  le : ∀ e, p e ≤ 6.01
  var : ∑ e, (p e - 1) ^ 2 ≤ (1 / 4 + 1 / 10 ^ 6) * (n : ℝ) ^ 2

theorem Perron.profile {P : Finset (Cell n)} {w : Cell n → ℝ} {Λ : ℝ} (h : Perron L P w Λ) (hL : Duplex.IsLatin L)
    (hn : 0 < n) (hP : NearHalf P) : Profile L (half L w) :=
  ⟨h.half_nonneg hL hn hP, h.half_sum hL hn, h.half_le hL hn hP, h.variance_le hL hn hP⟩

/-- The values at the three letters. -/
theorem products_le {a b c T : ℝ} (ha : |a| ≤ 7) (hb : |b| ≤ 7) : -(a * b * (a - b) ^ 2) ≤
    14 * ((a ^ 2 + b ^ 2) / 64 + 64 * ((a * b - T) ^ 2 + (b * c - T) ^ 2 + (a * c - T) ^ 2)) := by
  have h1 : -(a * b * (a - b) ^ 2) = -((a - b) * (a * (a * b - b * c) - b * (a * b - a * c))) := by ring
  have h2 : |a - b| ≤ 14 := (abs_sub _ _).trans (by linarith)
  have h3 : |a * (a * b - b * c) - b * (a * b - a * c)| ≤
      (a ^ 2 + b ^ 2) / 64 + 16 * ((a * b - b * c) ^ 2 + (a * b - a * c) ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a / 8 + 4 * (a * b - b * c)), sq_nonneg (a / 8 - 4 * (a * b - b * c)),
      sq_nonneg (b / 8 + 4 * (a * b - a * c)), sq_nonneg (b / 8 - 4 * (a * b - a * c))]
  have h4 : (a * b - b * c) ^ 2 + (a * b - a * c) ^ 2 ≤ 4 * ((a * b - T) ^ 2 + (b * c - T) ^ 2 + (a * c - T) ^ 2) := by
    nlinarith [sq_nonneg (a * b - T + (b * c - T)), sq_nonneg (a * b - T + (a * c - T))]
  rw [h1]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact mul_le_mul h2 (h3.trans (by linarith)) (abs_nonneg _) (by norm_num)

/-- No eigenfunction has an eigenvalue close to `n`. The number `ε` is a sign. -/
theorem no_eigenfunction (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) {ε μ : ℝ} (hε : ε ^ 2 = 1) {X : Letter n → ℝ}
    (hX : ∑ v, X v ^ 2 = 3 * n) (heq : ∀ v, ε * ∑ e with v ∈ latin L e, (p e - 1) * cellSum (latin L) X e = μ * X v)
    (hμ : (1 - refGap) * n < μ) : False := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [refGap] at hμ
  have hμ0 : 0 < μ := lt_trans (by norm_num; linarith) hμ
  have hstar (v : Letter n) : ∑ e with v ∈ latin L e, (p e - 1) = 0 := by
    rw [sum_sub_distrib, hp.sum v, sum_const, card_star hL]
    simp
  -- the function is centered
  have h0 (i : Fin 3) : ∑ x, X (i, x) = 0 := by
    have h1 : μ * ∑ x, X (i, x) = ε * ∑ e, (p e - 1) * cellSum (latin L) X e := by
      rw [mul_sum, sum_congr rfl fun x _ => (heq (i, x)).symm, ← mul_sum]
      congr 1
      exact sums_total (L := L) univ (fun e => (p e - 1) * cellSum (latin L) X e) i
    have h2 := pairing (L := L) univ (fun e => p e - 1) X
    simp only [sums_univ, hstar, mul_zero, sum_const_zero] at h2
    rw [← h2, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hμ0.ne'
  -- the function is bounded
  have hsup (v : Letter n) : |X v| ≤ 7 := by
    have h1 : μ * X v = ε * ∑ e with v ∈ latin L e, (p e - 1) * ∑ u ∈ (latin L e).erase v, X u := by
      rw [← heq v]
      congr 1
      have h2 : ∑ e with v ∈ latin L e, (p e - 1) * ∑ u ∈ (latin L e).erase v, X u =
          ∑ e with v ∈ latin L e, (p e - 1) * cellSum (latin L) X e - (∑ e with v ∈ latin L e, (p e - 1)) * X v := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun e he => ?_
        rw [cellSum, ← add_sum_erase _ _ (mem_filter.mp he).2]
        ring
      rw [h2, hstar, zero_mul, sub_zero]
    have h2 : ∑ e with v ∈ latin L e, (p e - 1) ^ 2 ≤ 5.01 * (n : ℝ) := by
      have h3 : ∑ e with v ∈ latin L e, (p e - 1) ^ 2 ≤ ∑ e with v ∈ latin L e, (4.01 * p e + 1) :=
        sum_le_sum fun e _ => by nlinarith [mul_nonneg (hp.nonneg e) (sub_nonneg.mpr (hp.le e))]
      rw [sum_add_distrib, ← mul_sum, hp.sum v, sum_const, card_star hL] at h3
      simp only [nsmul_eq_mul, mul_one] at h3
      linarith
    have h3 : ∑ e with v ∈ latin L e, (∑ u ∈ (latin L e).erase v, X u) ^ 2 ≤ 6 * n := by
      have h4 := others_le hL v (s := {e | v ∈ latin L e}) (fun e he => (mem_filter.mp he).2) (fun u => sq_nonneg (X u))
      rw [hX] at h4
      have h5 : ∑ e with v ∈ latin L e, (∑ u ∈ (latin L e).erase v, X u) ^ 2 ≤
          ∑ e with v ∈ latin L e, 2 * ∑ u ∈ (latin L e).erase v, X u ^ 2 := by
        refine sum_le_sum fun e he => ?_
        have h6 := sq_sum_le_card_mul_sum_sq (s := (latin L e).erase v) (f := X)
        rw [card_erase_of_mem (mem_filter.mp he).2, three] at h6
        exact_mod_cast h6
      rw [← mul_sum] at h5
      linarith
    have h4 : (μ * X v) ^ 2 ≤ 5.01 * n * (6 * n) := by
      rw [h1, mul_pow, hε, one_mul]
      exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul h2 h3 (sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity))
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h5 : ((1 - 1 / 10 ^ 4) * n) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) hμ.le 2
    rw [mul_pow] at h4
    have h6 := (mul_le_mul_of_nonneg_right h5 (sq_nonneg (X v))).trans h4
    have h7 : (n : ℝ) ^ 2 * ((1 - 1 / 10 ^ 4) ^ 2 * X v ^ 2) ≤ n ^ 2 * 30.06 := by linarith
    have h8 := le_of_mul_le_mul_left h7 (by positivity)
    norm_num at h8 ⊢
    linarith
  -- the three squares
  let U (i : Fin 3) : ℝ := ∑ x, X (i, x) ^ 2
  have hU : U 0 + U 1 + U 2 = 3 * n := by
    rw [← hX, Fintype.sum_prod_type, Fin.sum_univ_three]
  let R : ℝ := ∑ e, ((X (0, label L 0 e) * X (1, label L 1 e) - 2 * ε * (p e - 1)) ^ 2 +
    (X (1, label L 1 e) * X (2, label L 2 e) - 2 * ε * (p e - 1)) ^ 2 +
      (X (0, label L 0 e) * X (2, label L 2 e) - 2 * ε * (p e - 1)) ^ 2)
  have hpair {i j : Fin 3} (hij : i ≠ j) : ∑ e, X (i, label L i e) ^ 2 * X (j, label L j e) ^ 2 = U i * U j :=
    sum_pair hL hij (fun x => X (i, x) ^ 2) fun y => X (j, y) ^ 2
  have hform : ε * ∑ e, (p e - 1) * cross L X e = μ * (3 * n) := by
    have h1 : ∑ e, (p e - 1) * ∑ v ∈ latin L e, X v ^ 2 = 0 := by
      have h2 := pairing (L := L) univ (fun e => p e - 1) fun v => X v ^ 2
      simp only [sums_univ, hstar, mul_zero, sum_const_zero] at h2
      exact h2.symm
    have h2 : ∑ e, (p e - 1) * cross L X e = ∑ e, (p e - 1) * cellSum (latin L) X e * cellSum (latin L) X e := by
      rw [← sub_zero (∑ e, _ * cellSum (latin L) X e), ← h1, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by rw [cross]; ring
    rw [h2, ← pairing univ (fun e => (p e - 1) * cellSum (latin L) X e) X, ← hX, mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have := heq v
    rw [sums_univ]
    linear_combination X v * this
  have hR : R = U 0 * U 1 + U 1 * U 2 + U 0 * U 2 - 2 * (μ * (3 * n)) + 12 * ∑ e, (p e - 1) ^ 2 := by
    rw [← hpair (by decide : (0 : Fin 3) ≠ 1), ← hpair (by decide : (1 : Fin 3) ≠ 2), ← hpair (by decide : (0 : Fin 3) ≠ 2),
      ← hform]
    simp only [R, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [cross_eq]
    linear_combination 12 * (p e - 1) ^ 2 * hε
  have hvar := hp.var
  have h1 : R + ((U 0 - n) ^ 2 + (U 1 - n) ^ 2 + (U 2 - n) ^ 2) / 2 ≤ 0.00062 * (n : ℝ) ^ 2 := by
    have h2 : U 0 * U 1 + U 1 * U 2 + U 0 * U 2 + ((U 0 - n) ^ 2 + (U 1 - n) ^ 2 + (U 2 - n) ^ 2) / 2 = 3 * n ^ 2 := by
      have h3 : U 2 = 3 * n - U 0 - U 1 := by linarith
      rw [h3]
      ring
    have h3 := mul_le_mul_of_nonneg_right hμ.le hn'.le
    rw [hR]
    linarith [sq_nonneg (n : ℝ)]
  have hR0 : 0 ≤ R := sum_nonneg fun e _ => by positivity
  have hclose (i : Fin 3) (hi : (U i - n) ^ 2 ≤ 0.00124 * (n : ℝ) ^ 2) : |U i - n| ≤ 0.04 * n :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (n : ℝ)]) (by positivity)
  have hU0 := abs_le.mp (hclose 0 (by linarith [sq_nonneg (U 1 - n), sq_nonneg (U 2 - n)]))
  have hU1 := abs_le.mp (hclose 1 (by linarith [sq_nonneg (U 0 - n), sq_nonneg (U 2 - n)]))
  -- the contradiction
  have h2 : ∑ e, -(X (0, label L 0 e) * X (1, label L 1 e) * (X (0, label L 0 e) - X (1, label L 1 e)) ^ 2) =
      2 * (U 0 * U 1) := by
    have h3 := sum_pair hL (by decide : (0 : Fin 3) ≠ 1) (fun x => X (0, x) ^ 3) fun y => X (1, y)
    have h4 := sum_pair hL (by decide : (0 : Fin 3) ≠ 1) (fun x => X (0, x)) fun y => X (1, y) ^ 3
    rw [h0, mul_zero] at h3
    rw [h0, zero_mul] at h4
    have h5 : 2 * (U 0 * U 1) = 2 * (U 0 * U 1) - 0 - 0 := by ring
    rw [h5]
    nth_rw 1 [← h3]
    rw [← h4, ← hpair (by decide : (0 : Fin 3) ≠ 1), mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h3 : ∑ e, -(X (0, label L 0 e) * X (1, label L 1 e) * (X (0, label L 0 e) - X (1, label L 1 e)) ^ 2) ≤
      14 * ((n * U 0 + n * U 1) / 64 + 64 * R) := by
    refine (sum_le_sum fun e _ => products_le (c := X (2, label L 2 e)) (T := 2 * ε * (p e - 1)) (hsup _) (hsup _)).trans_eq ?_
    have h4 (i : Fin 3) : ∑ e, X (i, label L i e) ^ 2 = n * U i := by
      have h5 := sums_total (L := L) univ (fun e => X (i, label L i e) ^ 2) i
      rw [← h5]
      simp only [U, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sums_univ, sum_congr rfl fun e he => by rw [show label L i e = x from mem_label.mp (mem_filter.mp he).2],
        sum_const, card_star hL, nsmul_eq_mul]
    rw [← mul_sum, sum_add_distrib, ← sum_div, sum_add_distrib, h4, h4, ← mul_sum]
  rw [h2] at h3
  have h4 : 0.96 * n * (0.96 * n) ≤ U 0 * U 1 := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left hU0.2 hn'.le
  have h6 := mul_le_mul_of_nonneg_left hU1.2 hn'.le
  nlinarith [sq_nonneg (U 0 - n), sq_nonneg (U 1 - n), sq_nonneg (U 2 - n), pow_pos hn' 2]

/-- One side of the gap, for the sign `ε`. -/
theorem form_le (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) {ε : ℝ} (hε : ε ^ 2 = 1) (Y : Letter n → ℝ) :
    ε * ∑ e, (p e - 1) * cross L Y e ≤ (1 - refGap) * n * ∑ v, Y v ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Letter n) := ⟨(0, ⟨0, hn⟩)⟩
  let T : (Letter n → ℝ) →ₗ[ℝ] (Letter n → ℝ) := ε • act_map L univ fun e => p e - 1
  have hT (x : Letter n → ℝ) (v) : T x v = ε * act_map L univ (fun e => p e - 1) x v := rfl
  have hform (x : Letter n → ℝ) : ∑ v, x v * T x v = ε * ∑ e, (p e - 1) * cross L x e := by
    have h1 := quad (L := L) univ (fun e => p e - 1) x x
    have h2 := pairing (L := L) univ (fun e => p e - 1) fun v => x v ^ 2
    have hstar (v : Letter n) : sums L univ (fun e => p e - 1) v = 0 := by
      rw [sums_univ, sum_sub_distrib, hp.sum v, sum_const, card_star hL]
      simp
    simp only [hstar, mul_zero, sum_const_zero] at h2
    have h3 : ∑ e, (p e - 1) * cross L x e = ∑ v, x v * act_map L univ (fun e => p e - 1) x v := by
      rw [h1, ← sub_zero (∑ e, _ * (cellSum (latin L) x e * _)), h2, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [cross, cellSum, cellSum]
      ring
    rw [h3, mul_sum]
    exact sum_congr rfl fun v _ => by rw [hT]; ring
  have hsymm : ∀ x y, ∑ v, x v * T y v = ∑ v, y v * T x v := fun x y => by
    have h1 := quad_symm (L := L) univ (fun e => p e - 1) x y
    calc _ = ε * ∑ v, x v * act_map L univ (fun e => p e - 1) y v := by
          rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hT]; ring
      _ = _ := by rw [h1, mul_sum]; exact sum_congr rfl fun v _ => by rw [hT]; ring
  obtain ⟨μ, x, hx0, hmax, hx⟩ := exists_top T
  by_contra! hY
  have h1 := hmax Y
  rw [hform] at h1
  have hμ : (1 - refGap) * n < μ := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (sum_nonneg fun v _ => sq_nonneg (Y v) : 0 ≤ ∑ v, Y v ^ 2)
    linarith
  have hpos : 0 < ∑ v, x v ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    exact sum_pos' (fun v _ => sq_nonneg _) ⟨v, mem_univ v, by have : x v ≠ 0 := hv; positivity⟩
  set c := Real.sqrt (3 * n / ∑ v, x v ^ 2) with hc
  have hc2 : c ^ 2 = 3 * n / ∑ v, x v ^ 2 := Real.sq_sqrt (by positivity)
  refine no_eigenfunction hp hL hn hε (X := c • x) ?_ (fun v => ?_) hμ
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [hc2, div_mul_cancel₀ _ hpos.ne']
  · have h2 := stationary hsymm hmax hx v
    have h3 : T (c • x) v = c * T x v := by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [h2] at h3
    have h4 : T (c • x) v = ε * ∑ e with v ∈ latin L e, (p e - 1) * cellSum (latin L) (c • x) e := rfl
    rw [← h4, h3, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Spectral gap.** -/
theorem Profile.gap (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) (X : Letter n → ℝ) :
    |∑ e, (p e - 1) * cross L X e| ≤ (1 - refGap) * n * ∑ v, X v ^ 2 :=
  abs_le.mpr ⟨by linarith [form_le hp hL hn (ε := -1) (by norm_num) X], by
    linarith [form_le hp hL hn (ε := 1) (by norm_num) X]⟩

end

end Duplex.Weights
