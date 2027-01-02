module

public import Duplex.Weights.Top
public import Duplex.Dense.Bridges

@[expose] public section

/-!
# The Perron weight of a set of cells

For a set `P` of cells of a Latin square, consider the quadratic form which sums the squares of the sums at the letters, on
functions supported by `P`. A function at which the maximum on the sphere is attained can be taken nonnegative. This is the
weight `w`, normalized to have mean one. For a set of density at least `1/2 - 10^(-7)`, it has small sums at the letters, and
half of the difference between the additive function of its means and `w` has sums `n` at all letters and a small variance.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense

noncomputable section

variable {n : ℕ} {L : Square n} {P : Finset (Cell n)} {w : Cell n → ℝ} {Λ : ℝ}

/-! ## Sums at the letters -/

theorem sums_univ (w : Cell n → ℝ) (v : Letter n) : sums L univ w v = ∑ e with v ∈ latin L e, w e := rfl

/-- The sum of an additive function at a letter. -/
theorem star_cell (hL : Duplex.IsLatin L) (b : Letter n → ℝ) (v : Letter n) :
    ∑ e with v ∈ latin L e, cellSum (latin L) b e = n * b v + ∑ j ∈ univ.erase v.1, ∑ y, b (j, y) := by
  simp only [cell_total]
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ v.1)]
  congr 1
  · rw [sum_congr rfl fun e he => by rw [mem_label.mp (mem_filter.mp he).2], sum_const, card_star hL, nsmul_eq_mul]
  · exact sum_congr rfl fun j hj => star_total hL (i := v.1) (b := j) (ne_of_mem_erase hj).symm v.2 fun y => b (j, y)

theorem star_cell_eq (hL : Duplex.IsLatin L) {b : Letter n → ℝ} {t : ℝ} (h : ∀ i, ∑ x, b (i, x) = t) (v : Letter n) :
    ∑ e with v ∈ latin L e, cellSum (latin L) b e = n * b v + 2 * t := by
  rw [star_cell hL, sum_congr rfl fun j _ => h j, sum_const, card_erase_of_mem (mem_univ _), nsmul_eq_mul]
  norm_num

/-- On functions of sum zero, the additive part is an orthogonal projection. -/
theorem sums_sq_le (hL : Duplex.IsLatin L) (hn : 0 < n) {u : Cell n → ℝ} (hu : ∑ e, u e = 0) :
    ∑ v, sums L univ u v ^ 2 ≤ n * ∑ e, u e ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := sums L univ u with hs
  have h1 : ∑ v, s v * s v = ∑ e, u e * cellSum (latin L) s e := pairing univ u s
  have h2 : ∑ e, cellSum (latin L) s e * cellSum (latin L) s e = n * ∑ v, s v * s v := by
    rw [← pairing univ (cellSum (latin L) s) s, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [sums_univ, star_cell_eq hL (t := 0) (fun i => by rw [hs, sums_total, hu]) v]
    ring
  have h3 : 0 ≤ ∑ e, (n * u e - cellSum (latin L) s e) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : ∑ e, (n * u e - cellSum (latin L) s e) ^ 2 =
      n ^ 2 * ∑ e, u e ^ 2 - 2 * n * ∑ e, u e * cellSum (latin L) s e + ∑ e, cellSum (latin L) s e * cellSum (latin L) s e := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h4, h2, ← h1] at h3
  simp only [pow_two (s _)]
  have h5 : 0 ≤ n * (n * ∑ e, u e ^ 2 - ∑ v, s v * s v) := by linarith
  linarith [nonneg_of_mul_nonneg_right h5 hn']

theorem sums_sq_ge (u : Cell n → ℝ) : 3 * (∑ e, u e) ^ 2 ≤ n * ∑ v, sums L univ u v ^ 2 := by
  have h1 (i : Fin 3) : (∑ e, u e) ^ 2 ≤ n * ∑ x, sums L univ u (i, x) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x => sums L univ u (i, x))
    rwa [sums_total, card_univ, Fintype.card_fin] at this
  rw [Fintype.sum_prod_type (fun v : Letter n => sums L univ u v ^ 2), mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h1 i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ## Existence -/

/-- A nonnegative function on `P` of mean one which satisfies the eigenvalue equation on `P`. -/
structure Perron (L : Square n) (P : Finset (Cell n)) (w : Cell n → ℝ) (Λ : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  off : ∀ e ∉ P, w e = 0
  total : ∑ e, w e = (n : ℝ) ^ 2
  eig : ∀ e ∈ P, cellSum (latin L) (sums L univ w) e = n * Λ * w e
  top : 3 * (#P : ℝ) ≤ Λ * n ^ 2

/-- Restriction to `P`, sums at the letters, additive function, restriction to `P`. -/
def compress (L : Square n) (P : Finset (Cell n)) : (Cell n → ℝ) →ₗ[ℝ] (Cell n → ℝ) where
  toFun u e := if e ∈ P then cellSum (latin L) (sums L P u) e else 0
  map_add' a b := by
    ext e
    rw [map_add, cell_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c b := by
    ext e
    rw [map_smul, RingHom.id_apply, Pi.smul_apply]
    split_ifs
    · simp [cellSum, mul_sum]
    · simp

theorem compress_form (u y : Cell n → ℝ) :
    ∑ e, y e * compress L P u e = ∑ v, sums L P u v * sums L P y v := by
  rw [pairing]
  change ∑ e, y e * (if e ∈ P then cellSum (latin L) (sums L P u) e else 0) = _
  simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter]

theorem exists_perron (hn : 0 < n) (hP : P.Nonempty) : ∃ w Λ, Perron L P w Λ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Cell n) := ⟨hP.choose⟩
  obtain ⟨μ, x, hx0, hmax, hx⟩ := exists_top (compress L P)
  have hsymm : ∀ x y, ∑ e, x e * compress L P y e = ∑ e, y e * compress L P x e := fun x y => by
    rw [compress_form, compress_form]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hp : (0 : ℝ) < #P := by exact_mod_cast hP.card_pos
  have hμ : 3 * (#P : ℝ) ≤ μ * n := by
    have h1 := hmax fun e => if e ∈ P then 1 else 0
    rw [compress_form] at h1
    have h2 : ∑ e, (if e ∈ P then (1 : ℝ) else 0) ^ 2 = #P := by simp
    have h3 := sums_sq_ge (L := L) fun e => if e ∈ P then (1 : ℝ) else 0
    have h4 (v : Letter n) : sums L univ (fun e => if e ∈ P then (1 : ℝ) else 0) v =
        sums L P (fun e => if e ∈ P then (1 : ℝ) else 0) v := by
      rw [sums_univ, sums_apply, ← sum_filter_add_sum_filter_not _ (· ∈ P), filter_filter, filter_filter]
      rw [sum_eq_zero (s := {e | v ∈ latin L e ∧ e ∉ P}) fun e he => if_neg (mem_filter.mp he).2.2, add_zero]
      exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
    simp only [h4, pow_two (sums _ _ _ _)] at h3
    rw [h2] at h1
    have h5 : ∑ e, (if e ∈ P then (1 : ℝ) else 0) = #P := by simp
    rw [h5] at h3
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h1 hn'.le)
    have h7 : 0 ≤ #P * (μ * n - 3 * (#P : ℝ)) := by linarith
    linarith [nonneg_of_mul_nonneg_right h7 hp]
  have hμ0 : 0 < μ := by
    by_contra! h
    nlinarith
  let u : Cell n → ℝ := fun e => |x e|
  have hu : μ * ∑ e, u e ^ 2 ≤ ∑ e, u e * compress L P u e := by
    simp only [u, sq_abs]
    refine hx.trans ?_
    rw [compress_form, compress_form]
    refine sum_le_sum fun v _ => ?_
    rw [← pow_two, ← pow_two, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2
  have heq := stationary hsymm hmax hu
  have hoff : ∀ e ∉ P, u e = 0 := fun e he => by
    have h1 := heq e
    rw [show compress L P u e = 0 from if_neg he] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hμ0.ne'
  have hpos : 0 < ∑ e, u e := by
    obtain ⟨e, he⟩ := Function.ne_iff.mp hx0
    exact sum_pos' (fun e _ => abs_nonneg _) ⟨e, mem_univ e, abs_pos.mpr he⟩
  have hsums : sums L univ u = sums L P u := by
    ext v
    rw [sums_univ, sums_apply, ← sum_filter_add_sum_filter_not _ (· ∈ P), filter_filter, filter_filter,
      sum_eq_zero (s := {e | v ∈ latin L e ∧ e ∉ P}) fun e he => hoff e (mem_filter.mp he).2.2, add_zero]
    exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
  set c : ℝ := n ^ 2 / ∑ e, u e with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c • u, μ / n, fun e => mul_nonneg hc0.le (abs_nonneg _), fun e he => ?_, ?_, fun e he => ?_, ?_⟩
  · rw [Pi.smul_apply, hoff e he, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    rw [hc, div_mul_cancel₀ _ hpos.ne']
  · have h1 := heq e
    rw [show compress L P u e = cellSum (latin L) (sums L P u) e from if_pos he, ← hsums] at h1
    rw [map_smul]
    have h2 : cellSum (latin L) (c • sums L univ u) e = c * cellSum (latin L) (sums L univ u) e := by
      simp [cellSum, mul_sum]
    rw [h2, h1, Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    nlinarith

/-! ## Bounds -/

/-- The mean of a function at the cells of a letter. -/
def mean (L : Square n) (w : Cell n → ℝ) (v : Letter n) : ℝ := sums L univ w v / n

/-- Half of the additive function of the means minus the function. -/
def half (L : Square n) (w : Cell n → ℝ) (e : Cell n) : ℝ := (cellSum (latin L) (mean L w) e - w e) / 2

/-- The set contains almost one half of the cells. -/
def NearHalf (P : Finset (Cell n)) : Prop := (1 / 2 - 1 / 10 ^ 7) * (n : ℝ) ^ 2 ≤ #P

theorem cell_mean (w : Cell n → ℝ) (e : Cell n) :
    cellSum (latin L) (mean L w) e = cellSum (latin L) (sums L univ w) e / n := by
  simp only [cellSum, mean, sum_div]

theorem mean_total (w : Cell n → ℝ) (i : Fin 3) : ∑ x, mean L w (i, x) = (∑ e, w e) / n := by
  simp only [mean, ← sum_div, sums_total]

namespace Perron

theorem mean_nonneg (h : Perron L P w Λ) (v : Letter n) : 0 ≤ mean L w v :=
  div_nonneg (sum_nonneg fun _ _ => h.nonneg _) (Nat.cast_nonneg _)

theorem cell_nonneg (h : Perron L P w Λ) (e : Cell n) : 0 ≤ cellSum (latin L) (mean L w) e :=
  sum_nonneg fun _ _ => h.mean_nonneg _

theorem low (h : Perron L P w Λ) (hn : 0 < n) (hP : NearHalf P) : 3 / 2 - 3 / 10 ^ 7 ≤ Λ := by
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h1 := h.top
  rw [NearHalf] at hP
  refine le_of_mul_le_mul_right ?_ hn'
  linarith

theorem eig' (h : Perron L P w Λ) (hn : 0 < n) {e : Cell n} (he : e ∈ P) :
    cellSum (latin L) (mean L w) e = Λ * w e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [cell_mean, h.eig e he]
  field_simp

theorem star_add (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (v : Letter n) :
    ∑ e with v ∈ latin L e, cellSum (latin L) (mean L w) e = n * (mean L w v + 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [star_cell_eq hL (t := n) (fun i => by rw [mean_total, h.total]; field_simp)]
  ring

theorem star_eq (w : Cell n → ℝ) (hn : 0 < n) (v : Letter n) : ∑ e with v ∈ latin L e, w e = n * mean L w v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mean, sums_univ]
  field_simp

variable (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P)
include h hL hn hP

theorem mean_mul_le (v : Letter n) : (Λ - 1) * mean L w v ≤ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ e with v ∈ latin L e, Λ * w e ≤ ∑ e with v ∈ latin L e, cellSum (latin L) (mean L w) e := by
    refine sum_le_sum fun e _ => ?_
    by_cases he : e ∈ P
    · exact (h.eig' hn he).ge
    · rw [h.off e he, mul_zero]
      exact h.cell_nonneg e
  rw [h.star_add hL hn, ← mul_sum, star_eq w hn] at h1
  have h2 : n * ((Λ - 1) * mean L w v) ≤ n * 2 := by linarith
  exact le_of_mul_le_mul_left h2 hn'

theorem mean_le (v : Letter n) : mean L w v ≤ 4.0001 := by
  have h1 := h.mean_mul_le hL hn hP v
  have h2 := h.low hn hP
  have h3 := h.mean_nonneg v
  nlinarith

theorem cell_le (e : Cell n) : cellSum (latin L) (mean L w) e ≤ 12.0003 := by
  refine (sum_le_sum fun v _ => h.mean_le hL hn hP v).trans_eq ?_
  rw [sum_const, three, nsmul_eq_mul]
  norm_num

theorem le (e : Cell n) : w e ≤ 8.0003 := by
  by_cases he : e ∈ P
  · have h1 := h.eig' hn he
    have h2 := h.cell_le hL hn hP e
    have h3 := h.low hn hP
    nlinarith [h.nonneg e]
  · rw [h.off e he]
    norm_num

/-- The weight is bounded by one seventh of the density. -/
theorem cell_le_half (e : Cell n) : cellSum (latin L) (mean L w) e ≤ 7 * half L w e := by
  have h3 := h.low hn hP
  rw [half]
  by_cases he : e ∈ P
  · rw [h.eig' hn he]
    nlinarith [h.nonneg e]
  · rw [h.off e he]
    linarith [h.cell_nonneg e]

theorem half_nonneg (e : Cell n) : 0 ≤ half L w e := by
  linarith [h.cell_le_half hL hn hP e, h.cell_nonneg e]

omit hL hP in
theorem half_le' (e : Cell n) : half L w e ≤ cellSum (latin L) (mean L w) e / 2 := by
  rw [half]
  linarith [h.nonneg e]

theorem half_le (e : Cell n) : half L w e ≤ 6.01 := by
  linarith [h.half_le' hn e, h.cell_le hL hn hP e]

omit hP in
theorem half_sum (v : Letter n) : ∑ e with v ∈ latin L e, half L w e = n := by
  simp only [half, ← sum_div, sum_sub_distrib]
  rw [h.star_add hL hn, star_eq w hn]
  ring

omit hP in
/-- The variance, exactly. -/
theorem variance : ∑ e, (half L w e - 1) ^ 2 = (2 * n ^ 2 - (Λ - 1) * ∑ e, w e ^ 2) / 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := cellSum (latin L) (mean L w) with hS
  have h1 : ∑ e, w e * S e = Λ * ∑ e, w e ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ P
    · rw [hS, h.eig' hn he]
      ring
    · rw [h.off e he]
      ring
  have h2 : ∑ v, mean L w v * (n * mean L w v) = Λ * ∑ e, w e ^ 2 := by
    rw [← h1, hS, ← pairing univ w (mean L w)]
    exact sum_congr rfl fun v _ => by rw [sums_univ, star_eq w hn]
  have h3 : ∑ v, mean L w v = 3 * n := by
    rw [Fintype.sum_prod_type, sum_congr rfl fun i _ => by rw [mean_total, h.total]]
    simp
    field_simp
  have h4 : ∑ e, S e * S e = Λ * ∑ e, w e ^ 2 + 6 * n ^ 2 := by
    rw [hS, ← pairing univ _ (mean L w), sum_congr rfl fun v _ => by rw [sums_univ, h.star_add hL hn], ← h2]
    calc _ = ∑ v, mean L w v * (n * mean L w v) + 2 * n * ∑ v, mean L w v := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h3]; ring
  have h5 : ∑ e, S e = 3 * n ^ 2 := by
    have := pairing (L := L) univ (fun _ => 1) (mean L w)
    simp only [one_mul] at this
    rw [hS, ← this, sum_congr rfl fun v _ => by rw [sums_univ, sum_const, card_star hL, nsmul_eq_mul, mul_one], ← sum_mul, h3]
    ring
  have h6 : ∑ e, (half L w e - 1) ^ 2 =
      (∑ e, S e * S e + ∑ e, w e ^ 2 + ∑ _e : Cell n, (4 : ℝ) - 2 * ∑ e, w e * S e - 4 * ∑ e, S e + 4 * ∑ e, w e) / 4 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [half, ← hS]
    ring
  rw [h6, h4, h1, h5, h.total]
  simp
  ring

theorem variance_le : ∑ e, (half L w e - 1) ^ 2 ≤ (1 / 4 + 1 / 10 ^ 6) * (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h1 := h.top
  have h2 : ((n : ℝ) ^ 2) ^ 2 ≤ #P * ∑ e, w e ^ 2 := by
    have h3 := sq_sum_le_card_mul_sum_sq (s := P) (f := w)
    rw [sum_subset (subset_univ P) fun e _ he => h.off e he, h.total] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ P) fun _ _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))
  rw [h.variance hL hn]
  rw [NearHalf] at hP
  set N := (n : ℝ) ^ 2
  set W := ∑ e, w e ^ 2
  have hW : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < (#P : ℝ) := lt_of_lt_of_le (by positivity) hP
  have hl := h.low hn hP
  -- `(3 p - 1) W ≥ (3 - 1/p) N` with `p = #P / N`
  have h4 : (3 * #P - N) * W ≤ (Λ - 1) * W * N := by nlinarith [mul_nonneg hW (sub_nonneg.mpr h1)]
  have h5 : (1 - 5 / 10 ^ 7) * N * N ≤ (3 * #P - N) * W := by
    have h6 : 0 ≤ 3 * #P - N := by linarith
    have h7 : (3 * #P - N) * N ^ 2 ≤ (3 * #P - N) * W * #P := by nlinarith [mul_le_mul_of_nonneg_left h2 h6]
    have h8 : (1 - 5 / 10 ^ 7) * N * N * #P ≤ (3 * #P - N) * N ^ 2 := by
      have h9 : (1 - 5 / 10 ^ 7) * #P ≤ 3 * #P - N := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg N)]
    exact le_of_mul_le_mul_right (h8.trans h7) hp
  have h6 : (1 - 5 / 10 ^ 7) * N ≤ (Λ - 1) * W := le_of_mul_le_mul_right (h5.trans h4) hn'
  linarith

/-- The second moment of the weight. -/
theorem second : ∑ e, w e ^ 2 ≤ 2.7 * (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h1 := h.variance hL hn
  have h2 : 0 ≤ ∑ e, (half L w e - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  let I : Cell n → ℝ := fun e => if e ∈ P then 1 else 0
  let c : ℝ := #P / n ^ 2
  have hc : c * n ^ 2 = #P := div_mul_cancel₀ _ hn'.ne'
  have hI : ∑ e, I e = #P := by simp [I]
  have hI2 : ∑ e, I e ^ 2 = #P := by simp [I]
  have hIw : ∑ e, I e * w e = n ^ 2 := by
    rw [← h.total]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ P
    · simp [I, he]
    · simp [I, he, h.off e he]
  have h3 := sums_sq_le hL hn (u := I - c • w) (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
    rw [hI, h.total, hc, sub_self])
  have hsw (u : Cell n → ℝ) : ∑ v, sums L univ w v * sums L univ u v = ∑ e, u e * cellSum (latin L) (sums L univ w) e :=
    pairing univ u (sums L univ w)
  have h4 : ∑ v, sums L univ w v * sums L univ I v = n * Λ * n ^ 2 := by
    rw [hsw, ← hIw, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ P
    · rw [h.eig e he]
      ring
    · simp [I, he]
  have h5 : ∑ v, sums L univ w v * sums L univ w v = n * Λ * ∑ e, w e ^ 2 := by
    rw [hsw, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ P
    · rw [h.eig e he]
      ring
    · simp [h.off e he]
  have h6 := sums_sq_ge (L := L) I
  rw [hI] at h6
  have h7 : ∑ v, sums L univ (I - c • w) v ^ 2 =
      ∑ v, sums L univ I v ^ 2 - 2 * c * (n * Λ * n ^ 2) + c ^ 2 * (n * Λ * ∑ e, w e ^ 2) := by
    rw [← h4, ← h5, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h8 : ∑ e, (I - c • w) e ^ 2 = #P - 2 * c * n ^ 2 + c ^ 2 * ∑ e, w e ^ 2 := by
    rw [← hI2, ← hIw, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h7, h8] at h3
  rw [NearHalf] at hP
  have hl := h.low hn hP
  have hW : 0 ≤ ∑ e, w e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h9 := mul_le_mul_of_nonneg_left h3 hn0.le
  have hp : 0 < (#P : ℝ) := lt_of_lt_of_le (by positivity) hP
  have hc0 : 1 / 2 - 1 / 10 ^ 7 ≤ c := by
    refine le_of_mul_le_mul_right ?_ hn'
    rw [hc]
    exact hP
  set W := ∑ e, w e ^ 2
  have h10 : #P * (3 * #P + n ^ 2 + c * ((Λ - 1) * W)) ≤ #P * (2 * Λ * (n : ℝ) ^ 2) := by
    have h11 : c ^ 2 * (n : ℝ) ^ 2 = c * #P := by rw [← hc]; ring
    have h12 : c * (n : ℝ) ^ 2 * n ^ 2 = #P * n ^ 2 := by rw [hc]
    have h13 : c ^ 2 * (n : ℝ) ^ 2 * W = c * #P * W := by rw [h11]
    have h14 : c ^ 2 * (n : ℝ) ^ 2 * (Λ * W) = c * #P * (Λ * W) := by rw [h11]
    have h15 : c * (n : ℝ) ^ 2 * n ^ 2 * Λ = #P * n ^ 2 * Λ := by rw [hc]
    linear_combination h9 + h6 + 2 * h15 - 2 * h12 - h14 + h13
  have h11 := le_of_mul_le_mul_left h10 hp
  have h12 : (Λ - 1) * W ≤ 2 * n ^ 2 := by linarith
  have ha : 0 ≤ (Λ - 1) * W := mul_nonneg (by linarith) hW
  have h13 := mul_le_mul_of_nonneg_right hc0 ha
  by_contra! h14
  have h15 := mul_le_mul_of_nonneg_left h14.le (show 0 ≤ Λ - 1 by linarith)
  nlinarith

/-- The moment against a function with sums zero. -/
theorem moment {y : Cell n → ℝ} (hy : ∀ v, ∑ e with v ∈ latin L e, y e = 0) :
    ∑ e, half L w e * y e = -(∑ e, w e * y e) / 2 := by
  have h1 := pairing (L := L) univ y (mean L w)
  simp only [sums_univ, hy, mul_zero, sum_const_zero] at h1
  have h2 : ∑ e, half L w e * y e = (∑ e, y e * cellSum (latin L) (mean L w) e - ∑ e, w e * y e) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun e _ => by rw [half]; ring
  rw [h2, ← h1]
  ring

end Perron

end

end Duplex.Weights
