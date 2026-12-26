module

public import Spectre.Steps

/-!
# The net

The points `k / (2√n)`, `k` integral, of the unit ball. For a linear form no convex hull is needed: round each
coordinate of `u` (with `‖u‖ ≤ 1/2`) in the direction of the coefficient.
-/

@[expose] public section


namespace Spectre.Net

open Finset

variable {n : ℕ}

theorem geom (m : ℕ) : ∑ k ∈ Icc (-(m : ℤ)) m, (1 / 2 : ℝ) ^ k.natAbs = 3 - 2 * (1 / 2) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have e : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Icc (-(m : ℤ)) m)) := by
      ext k
      simp only [mem_insert, mem_Icc]
      omega
    have h1 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Icc (-(m : ℤ)) m) := by
      simp only [mem_insert, mem_Icc]; omega
    have h2 : ((m + 1 : ℕ) : ℤ) ∉ Icc (-(m : ℤ)) m := by
      simp only [mem_Icc]; omega
    rw [e, sum_insert h1, sum_insert h2, ih, Int.natAbs_neg, Int.natAbs_natCast, pow_succ]
    ring

/-- The integer points. -/
noncomputable def pts (n : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ)).filter
    fun k => ∑ i, (k i) ^ 2 ≤ 4 * (n : ℤ)

theorem card_pts : (pts n).card ≤ 48 ^ n := by
  have low : ∀ k ∈ pts n, (1 / 2 : ℝ) ^ (3 * n) ≤ ∏ i, (1 / 2 : ℝ) ^ (k i).natAbs := by
    intro k hk
    rw [prod_pow_eq_pow_sum]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have h := (mem_filter.1 hk).2
    have each : ∀ i, 2 * ((k i).natAbs : ℤ) ≤ (k i) ^ 2 + 1 := by
      intro i
      have s : (k i) ^ 2 = ((k i).natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
      rw [s]
      nlinarith [sq_nonneg (((k i).natAbs : ℤ) - 1)]
    have s := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => each i
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at s
    have : ((∑ i, (k i).natAbs : ℕ) : ℤ) ≤ 3 * n := by
      push_cast
      simp only [Int.natCast_natAbs] at s ⊢
      omega
    exact_mod_cast this
  have up : ∑ k ∈ pts n, ∏ i, (1 / 2 : ℝ) ^ (k i).natAbs ≤ 3 ^ n := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun _ _ => by positivity).trans ?_
    rw [← prod_univ_sum (fun _ : Fin n => Icc (-((2 * n : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ))
      (fun _ k => (1 / 2 : ℝ) ^ k.natAbs)]
    rw [prod_const, card_univ, Fintype.card_fin, geom]
    refine pow_le_pow_left₀ ?_ ?_ n
    · have : (1 / 2 : ℝ) ^ (2 * n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have : (0 : ℝ) ≤ (1 / 2) ^ (2 * n) := by positivity
      linarith
  have h := (sum_le_sum low).trans up
  rw [sum_const, nsmul_eq_mul, pow_mul] at h
  have e : ((pts n).card : ℝ) ≤ 24 ^ n := by
    have h8 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 8 ^ n by positivity)
    rw [mul_assoc, ← mul_pow, ← mul_pow, show ((1 / 2 : ℝ) ^ 3 * 8) = 1 by norm_num, one_pow, mul_one,
      show (3 : ℝ) * 8 = 24 by norm_num] at h8
    exact h8
  have : (pts n).card ≤ 24 ^ n := by exact_mod_cast e
  exact this.trans (Nat.pow_le_pow_left (by norm_num) n)

theorem net : Net := by
  intro n n0
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  set c : ℝ := 2 * Real.sqrt n with hc
  have sn : 0 < Real.sqrt n := Real.sqrt_pos.2 nR
  have c0 : 0 < c := by positivity
  have c2 : c ^ 2 = 4 * n := by
    rw [hc, mul_pow, Real.sq_sqrt nR.le]; ring
  refine ⟨(pts n).image fun k i => (k i : ℝ) / c, card_image_le.trans card_pts, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    have h : ∑ i, (k i : ℝ) ^ 2 ≤ 4 * n := by exact_mod_cast (mem_filter.1 hk).2
    simp only [div_pow, ← sum_div]
    rw [div_le_one (pow_pos c0 2), c2]
    exact h
  intro g M H x
  -- the ball of radius 1/2
  have half : ∀ g' : Fin n → ℝ, (∀ v ∈ (pts n).image fun k i => (k i : ℝ) / c, |∑ i, g' i * v i| ≤ M) →
      ∀ u : Fin n → ℝ, ∑ i, u i ^ 2 ≤ 1 / 4 → ∑ i, g' i * u i ≤ M := by
    intro g' H' u hu
    set k : Fin n → ℤ := fun i => if 0 ≤ g' i then ⌈c * u i⌉ else ⌊c * u i⌋ with hk
    have near : ∀ i, |(k i : ℝ) / c - u i| ≤ 1 / c := by
      intro i
      have e : (k i : ℝ) / c - u i = ((k i : ℝ) - c * u i) / c := by
        have := c0.ne'
        field_simp
      rw [e, abs_div, abs_of_pos c0]
      refine div_le_div_of_nonneg_right ?_ c0.le
      simp only [hk]
      split_ifs
      · rw [abs_le]
        constructor <;> linarith [Int.le_ceil (c * u i), Int.ceil_lt_add_one (c * u i)]
      · rw [abs_le]
        constructor <;> linarith [Int.floor_le (c * u i), Int.lt_floor_add_one (c * u i)]
    have dist : ∑ i, ((k i : ℝ) / c - u i) ^ 2 ≤ 1 / 4 := by
      have each : ∀ i, ((k i : ℝ) / c - u i) ^ 2 ≤ 1 / (4 * n) := by
        intro i
        have h := pow_le_pow_left₀ (abs_nonneg _) (near i) 2
        rwa [sq_abs, div_pow, one_pow, c2] at h
      refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := nR.ne'
      field_simp
    have nw : ∑ i, ((k i : ℝ) / c) ^ 2 ≤ 1 := by
      have each : ∀ i, ((k i : ℝ) / c) ^ 2 ≤ 2 * ((k i : ℝ) / c - u i) ^ 2 + 2 * u i ^ 2 := by
        intro i
        nlinarith [sq_nonneg ((k i : ℝ) / c - 2 * u i)]
      refine (sum_le_sum fun i _ => each i).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith
    have mem : k ∈ pts n := by
      have sq : ∑ i, (k i : ℝ) ^ 2 ≤ 4 * n := by
        simp only [div_pow, ← sum_div] at nw
        rwa [div_le_one (pow_pos c0 2), c2] at nw
      have sqZ : ∑ i, (k i) ^ 2 ≤ 4 * (n : ℤ) := by exact_mod_cast sq
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, sqZ⟩
      have one : (k i) ^ 2 ≤ 4 * (n : ℤ) :=
        (single_le_sum (f := fun j => (k j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans sqZ
      have nZ : (1 : ℤ) ≤ n := by exact_mod_cast n0
      have a : |k i| ≤ 2 * (n : ℤ) := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        refine one.trans ?_
        nlinarith
      rw [mem_Icc]
      push_cast
      exact abs_le.1 a
    have up : ∑ i, g' i * u i ≤ ∑ i, g' i * ((k i : ℝ) / c) := by
      refine sum_le_sum fun i _ => ?_
      have e : u i = c * u i / c := by
        have := c0.ne'
        field_simp
      by_cases q : 0 ≤ g' i
      · refine mul_le_mul_of_nonneg_left ?_ q
        conv_lhs => rw [e]
        refine div_le_div_of_nonneg_right ?_ c0.le
        simp only [hk, if_pos q]
        exact Int.le_ceil _
      · refine mul_le_mul_of_nonpos_left ?_ (not_le.1 q).le
        conv_rhs => rw [e]
        refine div_le_div_of_nonneg_right ?_ c0.le
        simp only [hk, if_neg q]
        exact Int.floor_le _
    exact up.trans ((le_abs_self _).trans (H' _ (mem_image.2 ⟨k, mem, rfl⟩)))
  have M0 : 0 ≤ M := by
    have h := half g H (fun _ => 0) (by simp)
    simpa using h
  set N := norm2 x with hN
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have N2 : N ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rcases N0.eq_or_lt with z | pos
  · have x0 : ∀ i, x i = 0 := by
      intro i
      have s : ∑ i, x i ^ 2 = 0 := by rw [← N2, ← z]; ring
      exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s i (mem_univ _))
    simp only [x0, mul_zero, sum_const_zero, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two M0) N0
  set u : Fin n → ℝ := fun i => x i / (2 * N) with hu
  have u4 : ∑ i, u i ^ 2 ≤ 1 / 4 := by
    simp only [hu, div_pow, ← sum_div, ← N2]
    refine le_of_eq ?_
    have := pos.ne'
    field_simp
    ring
  have scale : ∀ g' : Fin n → ℝ, ∑ i, g' i * x i = 2 * N * ∑ i, g' i * u i := by
    intro g'
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hu]
    have := pos.ne'
    field_simp
  have p := half g H u u4
  have m := half (fun i => -g i) (fun v hv => by
    simp only [neg_mul, sum_neg_distrib, abs_neg]; exact H v hv) u u4
  simp only [neg_mul, sum_neg_distrib] at m
  have a : |∑ i, g i * u i| ≤ M := abs_le.2 ⟨by linarith, p⟩
  rw [scale g, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans (le_of_eq (by ring))

end Spectre.Net
