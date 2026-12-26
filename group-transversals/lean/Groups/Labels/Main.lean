module

public import Groups.Labels.Finish
public import Groups.Labels.Asym

/-!
# Lists of balanced operations: `StepLabels`
-/

@[expose] public section

namespace Groups.Labels

open Finset Filter

/-- The inequalities used below, for `u = n^(1 - 33 a / 100)`. -/
structure Large (a C : ℝ) (n : ℕ) : Prop where
  n1 : 1 ≤ n
  log : 32 * C ≤ Real.log n
  e1 : 20000 * C ^ 6 * Real.log n ^ 6 * (n : ℝ) ^ (1 - 33 / 100 * a) ≤ (n : ℝ) ^ (1 - a / 4)
  e5 : 30000 * C ^ 6 * Real.log n ^ 6 * (n : ℝ) ^ (1 - a / 12) ≤ (n : ℝ) ^ (1 - a / 13)

theorem large (a C : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, Large a C n := by
  filter_upwards [log_ge (32 * C), log_pow_mul_le (20000 * C ^ 6) 6 (show 1 - 33 / 100 * a < 1 - a / 4 by linarith),
    log_pow_mul_le (30000 * C ^ 6) 6 (show 1 - a / 12 < 1 - a / 13 by linarith), eventually_ge_atTop 1] with n h1 h2 h3 h4
  exact ⟨h4, h1, h2, h3⟩

/-- The numbers of the construction. `cs`: the number of digits; `L₀`: rectangles in a row; `L₁`: occurrences in a row; `gr`, `gc`:
used and forbidden places in a row, in a column; `N`: pairs of each digit; `cap`: occurrences of a pair. -/
structure Budget (a C : ℝ) (n cs L₀ d R L₁ gr gc N cap : ℕ) : Prop where
  l1 : L₀ * cs + cs * d * R ≤ L₁
  assign : n * L₁ + cap * (4 * gr + 2 * L₁) < cap * N
  pairs : 4 * (cs * N) < n
  N_le : N ≤ n
  le_N : (n : ℝ) ≤ N * Real.log n ^ 2
  r1 : (L₁ : ℝ) ≤ (n : ℝ) ^ (1 - a / 4)
  r2 : ((2 * cap : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - a / 4)
  r3 : ((2 * gr : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - a / 4)
  r4 : ((2 * gc : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - a / 4)
  row : 3 * (C * ((n : ℝ) ^ (1 - 33 / 100 * a) * Real.log n ^ 2)) + 2 * (L₁ + cs * (C * ((n : ℝ) ^ (1 - a / 12) * Real.log n ^ 2))) ≤
    (n : ℝ) ^ (1 - a / 13)
  col : C * ((n : ℝ) ^ (1 - 33 / 100 * a) * Real.log n ^ 2) + (2 * cap + C * ((n : ℝ) ^ (1 - a / 12) * Real.log n ^ 2)) ≤
    (n : ℝ) ^ (1 - a / 13)

set_option maxHeartbeats 1000000 in
theorem budget {a C : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hC : 1 ≤ C) {n : ℕ} (h : Large a C n) {cs L₀ d R gr gc : ℕ}
    (hcs : (cs : ℝ) ≤ C * Real.log n) (hR : (R : ℝ) ≤ C * Real.log n)
    (hL : (L₀ : ℝ) ≤ 4 * C ^ 2 * Real.log n ^ 2 * (n : ℝ) ^ (1 - 33 / 100 * a))
    (hd : (d : ℝ) ≤ 64 * C ^ 3 * Real.log n ^ 3 * (n : ℝ) ^ (1 - 33 / 100 * a))
    (hgr : (gr : ℝ) ≤ 5 * C * Real.log n ^ 2 * (n : ℝ) ^ (1 - 33 / 100 * a))
    (hgc : (gc : ℝ) ≤ 3 * C * Real.log n ^ 2 * (n : ℝ) ^ (1 - 33 / 100 * a)) :
    Budget a C n cs L₀ d R (L₀ * cs + cs * d * R) gr gc (n / (8 * (cs + 1)))
      (⌈64 * C * Real.log n * ((L₀ * cs + cs * d * R : ℕ) : ℝ)⌉₊ + 1) := by
  obtain ⟨n1, hlog, e1, e5⟩ := h
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  set ℓ := Real.log n with hℓ
  set u := (n : ℝ) ^ (1 - 33 / 100 * a) with hu
  set v := (n : ℝ) ^ (1 - a / 12) with hv
  have C0 : 0 < C := by linarith
  have ℓ1 : 1 ≤ ℓ := by linarith
  have ℓ0 : 0 < ℓ := by linarith
  have u1 : 1 ≤ u := Real.one_le_rpow n1' (by linarith)
  have u0 : 0 < u := by linarith
  have uv : u ≤ v := Real.rpow_le_rpow_of_exponent_le n1' (by linarith)
  have v0 : 0 < v := by linarith
  have q4 : (n : ℝ) ^ (1 - a / 4) ≤ n := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le n1' (by linarith)
  -- all monomials are at most `Ω = C⁶ ℓ⁶ u`
  have mono : ∀ (w : ℝ), 0 ≤ w → ∀ i j : ℕ, i ≤ 6 → j ≤ 6 → C ^ i * ℓ ^ j * w ≤ C ^ 6 * ℓ ^ 6 * w := by
    intro w w0 i j hi hj
    refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hC hi) (pow_le_pow_right₀ ℓ1 hj) (by positivity)
      (by positivity)) w0
  set Ω := C ^ 6 * ℓ ^ 6 * u with hΩ
  have e1' : 20000 * Ω ≤ (n : ℝ) ^ (1 - a / 4) := by rw [hΩ]; linarith
  have Ω1 : 1 ≤ Ω := by
    have k := mono u u0.le 0 0 (by norm_num) (by norm_num)
    rw [pow_zero, pow_zero, one_mul, one_mul] at k
    exact u1.trans k
  set L₁ := L₀ * cs + cs * d * R with hL₁
  have L1 : (L₁ : ℝ) ≤ 68 * (C ^ 5 * ℓ ^ 5 * u) := by
    have a1 : (L₀ : ℝ) * cs ≤ 4 * C ^ 2 * ℓ ^ 2 * u * (C * ℓ) := mul_le_mul hL hcs (Nat.cast_nonneg _) (by positivity)
    have a2 : (cs : ℝ) * d * R ≤ C * ℓ * (64 * C ^ 3 * ℓ ^ 3 * u) * (C * ℓ) :=
      mul_le_mul (mul_le_mul hcs hd (Nat.cast_nonneg _) (by positivity)) hR (Nat.cast_nonneg _) (by positivity)
    have a3 : C ^ 3 * ℓ ^ 3 * u ≤ C ^ 5 * ℓ ^ 5 * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hC (by norm_num)) (pow_le_pow_right₀ ℓ1 (by norm_num))
        (by positivity) (by positivity)) u0.le
    rw [hL₁]; push_cast
    calc (L₀ : ℝ) * cs + cs * d * R ≤ 4 * C ^ 2 * ℓ ^ 2 * u * (C * ℓ) + C * ℓ * (64 * C ^ 3 * ℓ ^ 3 * u) * (C * ℓ) :=
          add_le_add a1 a2
      _ = 4 * (C ^ 3 * ℓ ^ 3 * u) + 64 * (C ^ 5 * ℓ ^ 5 * u) := by ring
      _ ≤ _ := by linarith
  have L1Ω : (L₁ : ℝ) ≤ 68 * Ω := L1.trans (by linarith [mono u u0.le 5 5 (by norm_num) (by norm_num)])
  set N := n / (8 * (cs + 1)) with hN
  have hcs1 : (cs : ℝ) + 1 ≤ 2 * (C * ℓ) := by nlinarith
  have Cℓ : 1 ≤ C * ℓ := by nlinarith
  -- the number of pairs
  have big : 64 * (C * ℓ) ≤ n := by
    have := mono u u0.le 1 1 (by norm_num) (by norm_num)
    have h2 : C * ℓ ≤ C ^ 1 * ℓ ^ 1 * u := by rw [pow_one, pow_one]; nlinarith
    linarith
  have hN1 : (n : ℝ) ≤ 32 * (C * ℓ) * N := by
    have h1 : n < (N + 1) * (8 * (cs + 1)) := by
      have := Nat.lt_div_mul_add (a := n) (b := 8 * (cs + 1)) (by positivity)
      rw [← hN] at this
      linarith
    have h2 : (n : ℝ) ≤ (N + 1) * (8 * (cs + 1)) := by exact_mod_cast h1.le
    have h3 : ((N : ℝ) + 1) * (8 * (cs + 1)) ≤ (N + 1) * (16 * (C * ℓ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  set cap := ⌈64 * C * ℓ * (L₁ : ℝ)⌉₊ + 1 with hcap
  have cap1 : 64 * C * ℓ * (L₁ : ℝ) + 1 ≤ cap := by
    rw [hcap]; push_cast; linarith [Nat.le_ceil (64 * C * ℓ * (L₁ : ℝ))]
  have cap2 : (cap : ℝ) ≤ 4354 * Ω := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 64 * C * ℓ * (L₁ : ℝ) by positivity)).le
    have h2 : 64 * C * ℓ * (L₁ : ℝ) ≤ 64 * C * ℓ * (68 * (C ^ 5 * ℓ ^ 5 * u)) := mul_le_mul_of_nonneg_left L1 (by positivity)
    have h3 : 64 * C * ℓ * (68 * (C ^ 5 * ℓ ^ 5 * u)) = 4352 * Ω := by rw [hΩ]; ring
    rw [hcap]; push_cast; linarith
  have g2 : C ^ 1 * ℓ ^ 2 * u ≤ Ω := mono u u0.le 1 2 (by norm_num) (by norm_num)
  rw [pow_one] at g2
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the greedy choice of the pairs is possible
    have h1 : (4 * gr + 2 * L₁ : ℝ) * (64 * (C * ℓ)) ≤ n := by
      have k1 : (4 * gr + 2 * L₁ : ℝ) ≤ 156 * (C ^ 5 * ℓ ^ 5 * u) := by
        have : C ^ 1 * ℓ ^ 2 * u ≤ C ^ 5 * ℓ ^ 5 * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hC (by norm_num)) (pow_le_pow_right₀ ℓ1 (by norm_num))
            (by positivity) (by positivity)) u0.le
        rw [pow_one] at this
        linarith
      have k2 := mul_le_mul_of_nonneg_right k1 (show 0 ≤ 64 * (C * ℓ) by positivity)
      have k3 : 156 * (C ^ 5 * ℓ ^ 5 * u) * (64 * (C * ℓ)) = 9984 * Ω := by rw [hΩ]; ring
      linarith
    have h2 : (4 * gr + 2 * L₁ : ℝ) * (64 * (C * ℓ)) ≤ N * (32 * (C * ℓ)) := by linarith
    have h3 : (4 * gr + 2 * L₁ : ℝ) * 2 ≤ N := by
      have : 0 < 32 * (C * ℓ) := by positivity
      refine le_of_mul_le_mul_right ?_ this
      linarith
    have h4 : (n : ℝ) * L₁ ≤ N * (32 * C * ℓ * L₁) := by
      have := mul_le_mul_of_nonneg_right hN1 (Nat.cast_nonneg L₁)
      linarith
    have N0 : (0 : ℝ) < N := by
      by_contra q
      have : (N : ℝ) = 0 := le_antisymm (not_lt.1 q) (Nat.cast_nonneg _)
      rw [this, mul_zero] at hN1; linarith
    have h5 : (n : ℝ) * L₁ + cap * (4 * gr + 2 * L₁) < cap * N := by
      have k1 : (cap : ℝ) * (4 * gr + 2 * L₁) ≤ cap * (N / 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have k2 : (N : ℝ) * (64 * C * ℓ * L₁ + 1) ≤ N * cap := mul_le_mul_of_nonneg_left cap1 N0.le
      have k3 : (N : ℝ) * (32 * C * ℓ * L₁) = N * (64 * C * ℓ * L₁ + 1) / 2 - N / 2 := by ring
      have k4 : (cap : ℝ) * (N / 2) = N * cap / 2 := by ring
      have k5 : (cap : ℝ) * N = N * cap := by ring
      rw [k3] at h4; rw [k4] at k1; rw [k5]
      linarith
    exact_mod_cast h5
  · have h1 : N * (8 * (cs + 1)) ≤ n := Nat.div_mul_le_self _ _
    have h2 : N * (8 * (cs + 1)) = 8 * (cs * N) + 8 * N := by ring
    rw [h2] at h1
    omega
  · exact Nat.div_le_self _ _
  · have h1 : 32 * (C * ℓ) * N ≤ ℓ * ℓ * N := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      nlinarith
    calc (n : ℝ) ≤ ℓ * ℓ * N := hN1.trans h1
      _ = N * ℓ ^ 2 := by ring
  · linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · have k1 : cs * (C * (v * ℓ ^ 2)) ≤ C * ℓ * (C * (v * ℓ ^ 2)) := mul_le_mul_of_nonneg_right hcs (by positivity)
    have k2 := mono v v0.le 2 3 (by norm_num) (by norm_num)
    have k3 : Ω ≤ C ^ 6 * ℓ ^ 6 * v := mul_le_mul_of_nonneg_left uv (by positivity)
    linarith
  · have k2 := mono v v0.le 1 2 (by norm_num) (by norm_num)
    rw [pow_one] at k2
    have k3 : Ω ≤ C ^ 6 * ℓ ^ 6 * v := mul_le_mul_of_nonneg_left uv (by positivity)
    linarith

/-! ## The theorem -/

theorem card_H_le (M : Model) (h : 1 ≤ M.n) : Fintype.card M.H ≤ M.n := by
  have e := M.fib 0
  have c0 : 0 < (univ.filter fun x => M.π x = 0).card := by
    by_contra q
    rw [Nat.eq_zero_of_not_pos q, zero_mul] at e
    unfold Model.n at h
    omega
  calc Fintype.card M.H ≤ (univ.filter fun x => M.π x = 0).card * Fintype.card M.H := Nat.le_mul_of_pos_left _ c0
    _ = M.n := e

section Numbers

variable {a C : ℝ} {n : ℕ} (ha : 0 < a) (ha1 : a ≤ 1) (hC : 1 ≤ C) (h : Large a C n)

include ha ha1 hC h

theorem num_u : 1 ≤ Real.log n ∧ 1 ≤ (n : ℝ) ^ (1 - 33 / 100 * a) ∧ (n : ℝ) ^ (1 - 99 / 100 * a) ≤ (n : ℝ) ^ (1 - 33 / 100 * a) ∧
    (n : ℝ) ^ (1 - 33 / 100 * a) ≤ C * ((n : ℝ) ^ (1 - 33 / 100 * a) * Real.log n ^ 2) := by
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast h.n1
  have ℓ1 : 1 ≤ Real.log n := by linarith [h.log]
  have u1 : 1 ≤ (n : ℝ) ^ (1 - 33 / 100 * a) := Real.one_le_rpow n1' (by linarith)
  refine ⟨ℓ1, u1, Real.rpow_le_rpow_of_exponent_le n1' (by linarith), ?_⟩
  exact (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ℓ1)).trans (le_mul_of_one_le_left (by positivity) hC)

/-- The number of rectangles in a row. -/
theorem num_L {C₁ : ℝ} (c1 : 0 ≤ C₁) (c1' : C₁ ≤ C) :
    ((⌈3 * (C₁ * ((n : ℝ) ^ (1 - 33 / 100 * a) * Real.log n ^ 2)) * C₁⌉₊ : ℕ) : ℝ) ≤
      4 * C ^ 2 * Real.log n ^ 2 * (n : ℝ) ^ (1 - 33 / 100 * a) := by
  obtain ⟨ℓ1, u1, -, -⟩ := num_u ha ha1 hC h
  set ℓ := Real.log n
  set u := (n : ℝ) ^ (1 - 33 / 100 * a)
  have uC : 1 ≤ C ^ 2 * (u * ℓ ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_mul_of_one_le_of_one_le u1 (one_le_pow₀ ℓ1))
  have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 3 * (C₁ * (u * ℓ ^ 2)) * C₁ by positivity)).le
  have h2 : 3 * (C₁ * (u * ℓ ^ 2)) * C₁ ≤ 3 * (C * (u * ℓ ^ 2)) * C := by gcongr
  have h3 : 3 * (C * (u * ℓ ^ 2)) * C = 3 * (C ^ 2 * (u * ℓ ^ 2)) := by ring
  have h4 : 4 * C ^ 2 * ℓ ^ 2 * u = 4 * (C ^ 2 * (u * ℓ ^ 2)) := by ring
  rw [h4]; linarith

/-- The number of arcs of a carry at an index. -/
theorem num_d {L₀ : ℕ} (hL : (L₀ : ℝ) ≤ 4 * C ^ 2 * Real.log n ^ 2 * (n : ℝ) ^ (1 - 33 / 100 * a)) {C₄ : ℝ} (hC₄ : C₄ ≤ C) :
    C₄ * ((((5 * L₀ : ℕ) : ℝ) + 1) * Real.log (2 * n * (((5 * L₀ : ℕ) : ℝ) + 1))) ≤
      64 * C ^ 3 * Real.log n ^ 3 * (n : ℝ) ^ (1 - 33 / 100 * a) := by
  obtain ⟨ℓ1, u1, -, -⟩ := num_u ha ha1 hC h
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast h.n1
  have n0 : (0 : ℝ) < n := by linarith
  have e1 := h.e1
  set ℓ := Real.log n with hℓ
  set u := (n : ℝ) ^ (1 - 33 / 100 * a) with hu
  have k0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  have uC : 1 ≤ C ^ 2 * ℓ ^ 2 * u :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ ℓ1)) u1
  push_cast
  have k1 : (5 : ℝ) * L₀ + 1 ≤ 21 * (C ^ 2 * ℓ ^ 2 * u) := by linarith
  have k2 : 42 * (C ^ 2 * ℓ ^ 2 * u) ≤ (n : ℝ) ^ 2 := by
    have q4 : (n : ℝ) ^ (1 - a / 4) ≤ n := by
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le n1' (by linarith)
    have q5 : C ^ 2 * ℓ ^ 2 * u ≤ C ^ 6 * ℓ ^ 6 * u := by gcongr <;> norm_num
    have q7 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left n0.le n1'
    have q8 : 20000 * C ^ 6 * ℓ ^ 6 * u = 20000 * (C ^ 6 * ℓ ^ 6 * u) := by ring
    rw [q8] at e1
    have q9 : 0 ≤ C ^ 6 * ℓ ^ 6 * u := by positivity
    linarith
  have k3 : Real.log (2 * n * (5 * L₀ + 1)) ≤ 3 * ℓ := by
    have e : 3 * ℓ = Real.log ((n : ℝ) ^ 3) := by rw [Real.log_pow, hℓ]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    calc 2 * (n : ℝ) * (5 * L₀ + 1) ≤ 2 * n * (21 * (C ^ 2 * ℓ ^ 2 * u)) := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = n * (42 * (C ^ 2 * ℓ ^ 2 * u)) := by ring
      _ ≤ n * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left k2 n0.le
      _ = (n : ℝ) ^ 3 := by ring
  have k4 : 0 ≤ Real.log (2 * n * (5 * L₀ + 1)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  calc C₄ * ((5 * L₀ + 1) * Real.log (2 * n * (5 * L₀ + 1))) ≤ C * ((21 * (C ^ 2 * ℓ ^ 2 * u)) * (3 * ℓ)) :=
        mul_le_mul hC₄ (mul_le_mul k1 k3 k4 (by positivity)) (by positivity) (by linarith)
    _ = 63 * (C ^ 3 * ℓ ^ 3 * u) := by ring
    _ ≤ 64 * C ^ 3 * ℓ ^ 3 * u := by
      have : 0 ≤ C ^ 3 * ℓ ^ 3 * u := by positivity
      linarith

end Numbers

/-- The places which are already used, with their numbers in a row and in a column. -/
theorem used_G {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι × M.Nam → ℤ} {Φ : Finset (ι × M.Nam)} {C m x : ℝ}
    {l : Finset (Rect ι M.Nam)} (hs : Signs sg x) (hf : Forbidden sg Φ x) (hl : BlockList sg Φ C m l) :
    ∃ G : Finset (ι × M.Nam), (∀ r ∈ l, ∀ p, r.Pos p ∨ r.Neg p → p ∈ G) ∧ (∀ p ∉ G, sg p = 0 ∧ p ∉ Φ) ∧
      (∀ i, ((univ.filter fun v => (i, v) ∈ G).card : ℝ) ≤ 2 * x + 3 * m) ∧
      ∀ v, ((univ.filter fun i => (i, v) ∈ G).card : ℝ) ≤ 2 * x + m := by
  classical
  refine ⟨(univ.filter fun p => sg p ≠ 0) ∪ (Φ ∪ univ.filter fun p => 0 < uses l p), fun r hr p h => ?_, fun p h => ?_,
    fun i => ?_, fun v => ?_⟩
  · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, card_pos.2 ⟨r, mem_filter.2 ⟨hr, h⟩⟩⟩))
  · rw [mem_union, mem_union, not_or, not_or] at h
    refine ⟨?_, h.2.1⟩
    by_contra q
    exact h.1 (mem_filter.2 ⟨mem_univ _, q⟩)
  · have sub : (univ.filter fun v => (i, v) ∈ (univ.filter fun p => sg p ≠ 0) ∪ (Φ ∪ univ.filter fun p => 0 < uses l p)) ⊆
        (univ.filter fun v => sg (i, v) ≠ 0) ∪ ((univ.filter fun v => (i, v) ∈ Φ) ∪ univ.filter fun v => 0 < uses l (i, v)) := by
      intro v hv
      simpa using hv
    have c := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))
    push_cast at c
    have h3 := card_blocks (fun v : M.Nam => 0 < uses l (i, v)) (hl.row i)
    rw [Fintype.card_fin] at h3
    push_cast at h3
    linarith [hs.row i, hf.row i]
  · have sub : (univ.filter fun i => (i, v) ∈ (univ.filter fun p => sg p ≠ 0) ∪ (Φ ∪ univ.filter fun p => 0 < uses l p)) ⊆
        (univ.filter fun i => sg (i, v) ≠ 0) ∪ ((univ.filter fun i => (i, v) ∈ Φ) ∪ univ.filter fun i => 0 < uses l (i, v)) := by
      intro i hi
      simpa using hi
    have c := (Nat.cast_le (α := ℝ)).2 ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)))
    push_cast at c
    linarith [hs.col v, hf.col v, hl.col v]

set_option maxHeartbeats 1000000 in
theorem stepLabels : StepLabels := by
  classical
  intro RL AL CL a ha
  obtain ⟨a0, a1⟩ := ha
  have a1' : a ≤ 1 := a1.trans (by norm_num)
  obtain ⟨C₁, c1, n₁, H₁⟩ := blockLists RL (α := 99 / 100 * a) (by linarith) (by linarith)
  obtain ⟨C₂, c2, n₂, H₂⟩ := blockLists RL (α := a / 4) (by linarith) (by linarith)
  obtain ⟨C₃, HA⟩ := AL
  obtain ⟨C₄, HC⟩ := CL
  obtain ⟨C, C1, c1', c2', c3', c4', c12⟩ : ∃ C, 1 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C ∧ C₁ + (1 + C₂) ≤ 3 * C := by
    have b3 := abs_nonneg C₃
    have b4 := abs_nonneg C₄
    refine ⟨1 + C₁ + C₂ + |C₃| + |C₄|, by linarith, by linarith, by linarith, ?_, ?_, by linarith⟩
    · linarith [le_abs_self C₃]
    · linarith [le_abs_self C₄]
  obtain ⟨n₃, H₃⟩ := eventually_atTop.1 (large a C a0)
  refine ⟨3 * C, max (max n₁ n₂) n₃, fun M ι _ _ sg Φ hn hι hsg hs hf => ?_⟩
  have hn1 : n₁ ≤ M.n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ M.n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have lg := H₃ M.n ((le_max_right _ _).trans hn)
  have n0 : (0 : ℝ) < M.n := by exact_mod_cast lg.n1
  obtain ⟨ℓ1, u1, small, uCu⟩ := num_u a0 a1' C1 lg
  have hLr1 : Lr (99 / 100 * a) M.n = (M.n : ℝ) ^ (1 - 33 / 100 * a) * Real.log M.n ^ 2 := by unfold Lr; congr 2; ring
  have hLr2 : Lr (a / 4) M.n = (M.n : ℝ) ^ (1 - a / 12) * Real.log M.n ^ 2 := by unfold Lr; congr 2; ring
  -- the rectangles on the names
  obtain ⟨lA, hA⟩ := H₁ ι (Fin 3) M.α sg Φ (by rw [hι]; exact hn1) (by rw [hι]) (by
      rw [hι]; exact le_mul_of_one_le_right n0.le (one_le_pow₀ ℓ1))
    (fun k => signs_block (by rw [hι]; exact hs) k) (fun k => forb_block (by rw [hι]; exact hf) k)
  rw [hι, hLr1] at hA
  -- the alphabet
  obtain ⟨S, _, _, val, dig, rel, co, s1, s2, s3, s4, s5, s6, s7⟩ := HA M.H
  have lH : Real.log (Fintype.card M.H) ≤ Real.log M.n :=
    Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast card_H_le M lg.n1)
  have lH0 : 0 ≤ Real.log (Fintype.card M.H) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hlogH : C₃ * Real.log (Fintype.card M.H) ≤ C * Real.log M.n := mul_le_mul c3' lH lH0 (by linarith)
  have hcs : (Fintype.card S : ℝ) ≤ C * Real.log M.n := s1.trans hlogH
  obtain ⟨R, hR', hrel⟩ : ∃ R : ℕ, (R : ℝ) ≤ C * Real.log M.n ∧ ∀ r, ∑ s, (rel r s).natAbs ≤ R := by
    refine ⟨⌊C * Real.log M.n⌋₊, Nat.floor_le (by positivity), fun r => Nat.le_floor (le_trans (le_of_eq ?_) ((s5 r).trans hlogH))⟩
    push_cast
    exact sum_congr rfl fun s _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  -- the rectangles in a row, and the carries
  obtain ⟨L₀, hL₀, hrow⟩ : ∃ L₀ : ℕ, (L₀ : ℝ) ≤ 4 * C ^ 2 * Real.log M.n ^ 2 * (M.n : ℝ) ^ (1 - 33 / 100 * a) ∧
      ∀ i, rowUses lA i ≤ L₀ := by
    refine ⟨_, num_L a0 a1' C1 lg c1 c1', fun i => ?_⟩
    have h := rowUses_le c1 hA i
    rw [Fintype.card_fin] at h
    push_cast at h
    exact Nat.cast_le.1 (h.trans (Nat.le_ceil _))
  obtain ⟨A, _, _, s, t, t1, t2, t3⟩ := HC ι (5 * L₀)
  obtain ⟨d, hd, hdeg⟩ : ∃ d : ℕ, (d : ℝ) ≤ 64 * C ^ 3 * Real.log M.n ^ 3 * (M.n : ℝ) ^ (1 - 33 / 100 * a) ∧
      ∀ i, (univ.filter fun e => s e = i ∨ t e = i).card ≤ d := by
    refine ⟨_, Nat.floor_le (by positivity), fun i => Nat.le_floor ((t2 i).trans ?_)⟩
    rw [hι]
    exact num_d a0 a1' C1 lg hL₀ c4'
  -- the places which are already used
  obtain ⟨G, hG, hout, rowG, colG⟩ := used_G hs hf hA
  have m1 : C₁ * ((M.n : ℝ) ^ (1 - 33 / 100 * a) * Real.log M.n ^ 2) ≤ C * ((M.n : ℝ) ^ (1 - 33 / 100 * a) * Real.log M.n ^ 2) :=
    mul_le_mul_of_nonneg_right c1' (by positivity)
  have m2 : C₂ * ((M.n : ℝ) ^ (1 - a / 12) * Real.log M.n ^ 2) ≤ C * ((M.n : ℝ) ^ (1 - a / 12) * Real.log M.n ^ 2) :=
    mul_le_mul_of_nonneg_right c2' (by positivity)
  obtain ⟨gr, hgr, rowG'⟩ : ∃ gr : ℕ, (gr : ℝ) ≤ 5 * C * Real.log M.n ^ 2 * (M.n : ℝ) ^ (1 - 33 / 100 * a) ∧
      ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr := by
    refine ⟨_, Nat.floor_le (by positivity), fun i => Nat.le_floor ((rowG i).trans ?_)⟩
    linarith
  obtain ⟨gc, hgc, colG'⟩ : ∃ gc : ℕ, (gc : ℝ) ≤ 3 * C * Real.log M.n ^ 2 * (M.n : ℝ) ^ (1 - 33 / 100 * a) ∧
      ∀ v, (univ.filter fun i => (i, v) ∈ G).card ≤ gc := by
    refine ⟨_, Nat.floor_le (by positivity), fun i => Nat.le_floor ((colG i).trans ?_)⟩
    linarith
  -- the numbers, the pairs, and the base
  have bud := budget a0 a1' C1 lg hcs hR' hL₀ hd hgr hgc
  generalize L₀ * Fintype.card S + Fintype.card S * d * R = L₁ at bud
  generalize M.n / (8 * (Fintype.card S + 1)) = N at bud
  generalize ⌈64 * C * Real.log M.n * ((L₁ : ℕ) : ℝ)⌉₊ + 1 = cap at bud
  obtain ⟨zp, zm, inj, zval⟩ := exists_pairs M val s2 N bud.pairs
  have ht : ∀ i, (touch (mk s3 inj zval hsg hA s4 t1) i).card ≤ L₁ := fun i =>
    (touch_le (mk s3 inj zval hsg hA s4 t1) (L₀ := L₀) (σ := Fintype.card S) (d := Fintype.card S * d) (R := R) hrow le_rfl
      (fun w => hrel w.1) (fun i => mk_deg hdeg i) i).trans bud.l1
  have k2 : 1 + C * Real.log M.n ≤ 3 * C * Real.log M.n := by
    have : 1 ≤ C * Real.log M.n := one_le_mul_of_one_le_of_one_le C1 ℓ1
    linarith
  have HB : ∀ (sg : ι × (S × Fin N) → ℤ) (Φ : Finset (ι × (S × Fin N))),
      (∀ k, Signs (fun p : ι × Fin N => sg (p.1, (k, p.2))) ((M.n : ℝ) ^ (1 - a / 4))) →
      (∀ k, Forbidden (fun p : ι × Fin N => sg (p.1, (k, p.2))) (univ.filter fun p : ι × Fin N => (p.1, (k, p.2)) ∈ Φ)
        ((M.n : ℝ) ^ (1 - a / 4))) →
        ∃ l, BlockList sg Φ C₂ (C₂ * ((M.n : ℝ) ^ (1 - a / 12) * Real.log M.n ^ 2)) l := by
    intro sg Φ h1 h2
    have := H₂ ι S (Fin N) sg Φ (by rw [hι]; exact hn2) (by rw [hι, Fintype.card_fin]; exact bud.N_le)
      (by rw [hι, Fintype.card_fin]; exact bud.le_N) (by rw [hι]; exact h1) (by rw [hι]; exact h2)
    rwa [hι, hLr2] at this
  have hk : ∀ ω, ((1 + ∑ x, ((mk s3 inj zval hsg hA s4 t1).f ω x).natAbs : ℕ) : ℝ) ≤ 3 * C * Real.log M.n := by
    intro ω
    refine le_trans ?_ k2
    have key : ∑ x, ((mk s3 inj zval hsg hA s4 t1).f ω x).natAbs ≤ max (Fintype.card S) R := by
      rcases ω with r | w
      · refine le_trans ?_ (le_max_left _ _)
        rw [← card_univ, card_eq_sum_ones]
        refine sum_le_sum fun s _ => ?_
        unfold Base.f; dsimp only; split_ifs <;> simp
      · exact (hrel w.1).trans (le_max_right _ _)
    have : ((∑ x, ((mk s3 inj zval hsg hA s4 t1).f ω x).natAbs : ℕ) : ℝ) ≤ C * Real.log M.n := by
      refine (Nat.cast_le.2 key).trans ?_
      rw [Nat.cast_max]
      exact max_le hcs hR'
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := finish (mk s3 inj zval hsg hA s4 t1) (k := 3 * C * Real.log M.n) hA c1 c2
    (by positivity) hrow (fun w w1 w2 w3 => mk_carry s6 s7 (by push_cast; exact le_rfl) t3 w w1 w2 w3) G hG hout ht rowG' colG'
    (by rw [hι]; exact bud.assign) bud.r1 bud.r2 bud.r3 bud.r4 HB hk (by
      have : 1 ≤ C * Real.log M.n := one_le_mul_of_one_le_of_one_le C1 ℓ1
      linarith)
  have qn : qq a M.n * M.n = (M.n : ℝ) ^ (1 - a / 13) := by
    unfold qq
    rw [← Real.rpow_add_one n0.ne']; congr 1; ring
  refine ⟨l, l1, l2, l3, fun p => (l4 p).trans c12, l5, fun i => ?_, fun v => ?_⟩
  · rw [qn]
    refine (l6 i).trans (le_trans ?_ bud.row)
    have : (Fintype.card S : ℝ) * (C₂ * ((M.n : ℝ) ^ (1 - a / 12) * Real.log M.n ^ 2)) ≤
        Fintype.card S * (C * ((M.n : ℝ) ^ (1 - a / 12) * Real.log M.n ^ 2)) :=
      mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg _)
    change 3 * _ + 2 * ((L₁ : ℝ) + Fintype.card S * _) ≤ _
    linarith
  · rw [qn]
    refine (l7 v).trans (le_trans ?_ bud.col)
    linarith

end Groups.Labels
