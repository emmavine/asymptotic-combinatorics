module

public import HamRows.First.Variance

/-!
# The conditional variances and the fourth moments, asymptotically

`uniform_moments`: for `m² / n` large, uniformly in the coefficients, `E |M2 - V| ≤ ε V` and the sum of the fourth moments is at most `ε V²`.
-/

@[expose] public section

namespace HamRows.First

open Finset Equiv Intercalates HamRows.Squares Filter
open Schedules (Kern pathSum)
open scoped Classical Topology

noncomputable section

/-- `m F4 ≤ 32 τ x²`, `x = m² / n`. -/
theorem fourth_num {N K b w P x τ : ℝ} {m : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hb : 0 ≤ b) (hP : 0 ≤ P) (hx : x * N = (m : ℝ) ^ 2)
    (mN : (m : ℝ) ≤ N) (hM : √N ≤ m) (x1 : 1 ≤ x) (h1 : K ≤ τ * x) (h2 : 2 * w ^ 2 * (N * b) * √N ≤ τ) (h3 : N ^ 5 * P ≤ τ) (h4 : K ^ 4 / N ≤ τ) :
    m * F4 m (K / N) b w P ≤ 32 * τ * x ^ 2 := by
  have N0 : 0 < N := by linarith
  have s0 : 0 < √N := Real.sqrt_pos.2 N0
  have s2 : √N ^ 2 = N := Real.sq_sqrt N0.le
  have x0 : 0 < x := by linarith
  have M0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have Mx : (m : ℝ) ≤ x * √N := by
    have a : (m : ℝ) * √N ≤ (m : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hM M0
    rw [← hx] at a
    have b : (m : ℝ) * √N ≤ x * √N * √N := by rw [mul_assoc, ← sq, s2]; exact a
    exact le_of_mul_le_mul_right b s0
  have x2 : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have τ0 : 0 ≤ τ := le_trans (by positivity) h3
  have t1 : m * (m * (K / N)) ≤ τ * x ^ 2 := by
    have : m * (m * (K / N)) = K * x := by
      have : x = (m : ℝ) ^ 2 / N := by rw [← hx]; field_simp
      rw [this]; ring
    rw [this, sq]
    have := mul_le_mul_of_nonneg_right h1 x0.le; linarith
  have t2 : m * (2 * w ^ 2 * ((m : ℝ) ^ 2 * b)) ≤ τ * x ^ 2 := by
    calc m * (2 * w ^ 2 * ((m : ℝ) ^ 2 * b)) = 2 * w ^ 2 * (N * b) * x * m := by rw [← hx]; ring
      _ ≤ 2 * w ^ 2 * (N * b) * x * (x * √N) := mul_le_mul_of_nonneg_left Mx (by positivity)
      _ = 2 * w ^ 2 * (N * b) * √N * x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
  have t3 : m * ((m : ℝ) ^ 4 * P) ≤ τ * x ^ 2 := by
    calc m * ((m : ℝ) ^ 4 * P) = (m : ℝ) ^ 5 * P := by ring
      _ ≤ N ^ 5 * P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ M0 mN 5) hP
      _ ≤ τ * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left x2 τ0
  have t4 : m * (m * (K / N)) ^ 4 ≤ τ * x ^ 2 := by
    calc m * (m * (K / N)) ^ 4 = K ^ 4 * ((m : ℝ) ^ 2) ^ 2 * m / N ^ 4 := by ring
      _ = K ^ 4 / N * (m / N) * x ^ 2 := by rw [← hx]; field_simp
      _ ≤ K ^ 4 / N * 1 * x ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg x)
          rw [div_le_one N0]; exact mN
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
  unfold F4
  linarith

/-- The small values of `m`. -/
theorem direct_num {N K b x y : ℝ} {m : ℕ} (hN : 1 ≤ N) (hx : x * N = (m : ℝ) ^ 2) (h1 : (m : ℝ) ≤ y * N) (h2 : m * (N * b) ≤ y)
    (h3 : 1 ≤ y * N) : m * (m * (K / N) ^ 2 + (m : ℝ) ^ 2 * (b + (K / N) ^ 2)) ≤ x * ((2 * K ^ 2 + 1) * y) := by
  have N0 : 0 < N := by linarith
  have x0 : 0 ≤ x := by
    have : 0 ≤ x * N := by rw [hx]; positivity
    exact nonneg_of_mul_nonneg_left this N0
  have e : m * (m * (K / N) ^ 2 + (m : ℝ) ^ 2 * (b + (K / N) ^ 2)) = x * (K ^ 2 * (1 / N) + m * (N * b) + K ^ 2 * (m / N)) := by
    have : x = (m : ℝ) ^ 2 / N := by rw [← hx]; field_simp
    rw [this]; field_simp; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ x0
  have a : 1 / N ≤ y := by rw [div_le_iff₀ N0]; exact h3
  have c : m / N ≤ y := by rw [div_le_iff₀ N0]; exact h1
  have a' := mul_le_mul_of_nonneg_left a (sq_nonneg K)
  have c' := mul_le_mul_of_nonneg_left c (sq_nonneg K)
  linarith

theorem Hyp_mono {n m : ℕ} {q q' b : ℝ} (H : Hyp n m q b) (h : q ≤ q') : Hyp n m q' b :=
  ⟨H.q0.trans h, H.b0, H.small, fun g hg hl s hs => (H.one g hg hl s hs).trans h, H.two⟩

/-- The large values of `m`: the constants of `l1_close` with `c = c₁ m / n`. -/
theorem large_num {N M c₁ w C d D P ε y : ℝ} (hN : 0 < N) (hM : 0 < M) (hc : 0 < c₁) (hC : 0 ≤ C) (hd : 0 ≤ d) (hy : N ≤ y * M)
    (h1 : 16 * C / c₁ * (w ^ 2 * y * d) ≤ ε) (hD : D = C * d) (h2 : 4 / c₁ * (N ^ 3 * P) ≤ ε) :
    4 * (4 * w ^ 2 / (c₁ * M / N)) * D + 4 * N ^ 2 / (c₁ * M / N) * (M * P) ≤ 2 * ε := by
  have a : 4 * (4 * w ^ 2 / (c₁ * M / N)) * D ≤ ε := by
    refine le_trans ?_ h1
    have e : 4 * (4 * w ^ 2 / (c₁ * M / N)) * D = 16 * C / c₁ * (w ^ 2 * (N / M) * d) := by rw [hD]; field_simp; ring
    rw [e]
    have : N / M ≤ y := by rw [div_le_iff₀ hM]; exact hy
    gcongr
  have b : 4 * N ^ 2 / (c₁ * M / N) * (M * P) = 4 / c₁ * (N ^ 3 * P) := by field_simp
  rw [b]; linarith

set_option maxHeartbeats 1000000 in
theorem uniform_moments (PN : PairNear) (DS : DeltaSmall) (TT : Tails) :
    ∃ κ > (0 : ℝ), κ ≤ 1 / 1000 ∧ ∀ c₁ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ L : ℝ, 0 < L ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) ≤ κ * n →
      L * n ≤ (m : ℝ) ^ 2 → ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n →
        0 < Vu u m n ∧ (qKern n).E m (fun h => |M2 u m h - Vu u m n|) [] ≤ ε * Vu u m n ∧
          ∑ s ∈ range m, (qKern n).E s (fun h => (qKern n).mean (fun σ => xi u h σ ^ 4) h) [] ≤ ε * Vu u m n ^ 2 := by
  obtain ⟨c, hc, C, C0, n₁, TV⟩ := dist_small
  set δ := min (1 / 100) (c / 40) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have δ1 : δ ≤ 1 / 100 := min_le_left _ _
  have δc : 40 * δ ≤ c := by have := min_le_right (1 / 100) (c / 40); linarith
  set κ := δ / 1000 with hκ
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 / 1000 := by rw [hκ]; linarith
  have κδ : 50 * κ ≤ δ := by rw [hκ]; linarith
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨κ, κ0, κ1, fun c₁ hc₁ ε hε => ?_⟩
  obtain ⟨K₀, K₀1, n₂, HY⟩ := hyps δ0 δ1 κ0 κ1 κδ PN TT
  obtain ⟨C', n₃, T⟩ := TT δ δ0 δ1 κ κ0 κ1 κδ
  obtain ⟨n₄, n44, big⟩ := Reveal.num_joint (δ := 2 * δ) (c := 1 / 2) (by positivity) (by norm_num)
  -- the constants
  set K := K₀ + 3 with hK
  have K1 : 1 ≤ K := by linarith
  set ε₀ := ε * c₁ / 4 with hε₀
  have e0 : 0 < ε₀ := by positivity
  set τ := min (ε₀ ^ 2 / 32) (ε * c₁ ^ 2 / 32) with hτ
  have τ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have τ1 : 32 * τ ≤ ε₀ ^ 2 := by have := min_le_left (ε₀ ^ 2 / 32) (ε * c₁ ^ 2 / 32); linarith
  have τ2 : 32 * τ ≤ ε * c₁ ^ 2 := by have := min_le_right (ε₀ ^ 2 / 32) (ε * c₁ ^ 2 / 32); linarith
  set ε' := ε₀ / (4 * K) with hε'
  have e'0 : 0 < ε' := by positivity
  have e'K : 4 * K * ε' = ε₀ := by rw [hε']; field_simp
  have e'e : ε' ≤ ε₀ := by nlinarith
  obtain ⟨n₅, DD⟩ := DS ε' e'0
  obtain ⟨L, L0, n₆, core⟩ := core_small δ0 δ1 κ0 κ1 κδ PN DS TT hc₁ (show 0 < ε / 8 by positivity)
  have neg : ∀ A : ℝ, ∀ r > (0 : ℝ), Tendsto (fun n : ℕ => A * (n : ℝ) ^ (-r)) atTop (𝓝 0) := fun A r hr => by
    simpa using ((tendsto_rpow_neg_atTop hr).comp cast).const_mul A
  have E1 := (tendsto_order.1 (neg (2 * K ^ 2 + 1) δ δ0)).2 ε₀ e0
  have E2 := (tendsto_order.1 (neg 2 (1 / 2 - 16 * δ) (by linarith))).2 τ τ0
  have E3 := (tendsto_order.1 (neg (16 * C / c₁) (c - 17 * δ) (by linarith))).2 (ε / 8) (by positivity)
  have E4 := ((tendsto_rpow_atTop (show 0 < 5 * δ by positivity)).comp cast).eventually_ge_atTop (max 3 c₁)
  have E5 := cast.eventually_ge_atTop (max (K ^ 4 / τ) (max (2 / τ) (64 / (c₁ * ε))))
  obtain ⟨n₇, EV⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and E5))))
  refine ⟨max (max 1 (K / τ)) L, lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _)),
    max (max (max n₁ n₂) (max n₃ n₄)) (max n₅ (max n₆ n₇)), fun n hn m hm hL u hu hV => ?_⟩
  have N1 : n₁ ≤ n := by omega
  have N2 : n₂ ≤ n := by omega
  have N3 : n₃ ≤ n := by omega
  have N4 : n₄ ≤ n := by omega
  have N5 : n₅ ≤ n := by omega
  have N6 : n₆ ≤ n := by omega
  have N7 : n₇ ≤ n := by omega
  obtain ⟨F1, F2, F3, F4', F5⟩ := EV n N7
  have n4 : 4 ≤ n := n44.trans N4
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0r : (0 : ℝ) < n := by linarith
  have m1000 : 1000 * m ≤ n := by
    have : (1000 * m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  set x := (m : ℝ) ^ 2 / n with hx
  have xn : x * n = (m : ℝ) ^ 2 := by rw [hx]; field_simp
  have xL : max (max 1 (K / τ)) L ≤ x := by rw [hx, le_div_iff₀ n0r]; exact hL
  have x1 : 1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans xL)
  have x2 : K ≤ τ * x := by
    have := (le_max_right 1 (K / τ)).trans ((le_max_left _ _).trans xL)
    rw [div_le_iff₀ τ0] at this; linarith
  have x0 : 0 < x := by linarith
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0r.le
  have sm : √(n : ℝ) ≤ m := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg m), ← xn]; exact le_mul_of_one_le_left n0r.le x1
  have m0r : (0 : ℝ) < m := lt_of_lt_of_le (Real.sqrt_pos.2 n0r) sm
  have m0 : 0 < m := by exact_mod_cast m0r
  have V1 : c₁ * x ≤ Vu u m n := by rw [hx, ← mul_div_assoc]; exact hV
  have V0 : 0 < Vu u m n := lt_of_lt_of_le (by positivity) V1
  have H : Hyp n m (K / n) ((n : ℝ) ^ (-2 + 6 * δ)) :=
    Hyp_mono (HY n N2 m hm).1 (div_le_div_of_nonneg_right (by linarith) n0r.le)
  have D := (DD n N5 m m1000).2.2
  rw [← hx] at D
  -- the tail of the row sums
  set w := (n : ℝ) ^ (5 * δ) with hw
  have w3 : 3 ≤ w := (le_max_left _ _).trans F4'
  have wc : c₁ ≤ w := (le_max_right _ _).trans F4'
  set P := 2 * Real.exp (-((n : ℝ) ^ (2 * δ))) with hP
  have P0 : 0 ≤ P := by positivity
  have tail : ∀ h : List (Perm (Fin n)), Rect h → h.length < m → ex (hostG h) (fun σ => if w ≤ Wh h σ then 1 else 0) ≤ P := by
    intro h hh hl
    have hl' : (h.length : ℝ) ≤ κ * n := (Nat.cast_le.2 hl.le).trans hm
    have := (T n N3 h hh hl').2.1 w (Real.rpow_le_rpow_of_exponent_le n1r (by linarith))
    rwa [hw, ← Real.rpow_add n0r, show 5 * δ + -(3 * δ) = 2 * δ by ring] at this
  have P8 : (n : ℝ) ^ 8 * P ≤ 2 := by
    have a := (big n N4).2
    have b : (n : ℝ) ^ 4 ≤ Real.exp (1 / 2 * (n : ℝ) ^ (2 * δ)) :=
      le_trans (by rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * n by ring]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)) a
    have c := pow_le_pow_left₀ (by positivity) b 2
    rw [← Real.exp_nat_mul] at c
    have e : ((2 : ℕ) : ℝ) * (1 / 2 * (n : ℝ) ^ (2 * δ)) = (n : ℝ) ^ (2 * δ) := by push_cast; ring
    rw [e] at c
    rw [hP, Real.exp_neg]
    have E0 := Real.exp_pos ((n : ℝ) ^ (2 * δ))
    have : (n : ℝ) ^ 8 * (Real.exp ((n : ℝ) ^ (2 * δ)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one E0, show (n : ℝ) ^ 8 = ((n : ℝ) ^ 4) ^ 2 by ring]; exact c
    linarith
  have Pk : ∀ j : ℕ, j ≤ 7 → (n : ℝ) ^ j * P ≤ 2 / n := fun j hj => by
    rw [le_div_iff₀ n0r]
    refine le_trans ?_ P8
    have : (n : ℝ) ^ j * n ≤ (n : ℝ) ^ 8 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ n1r (by omega)
    have := mul_le_mul_of_nonneg_right this P0
    linarith
  have f5 := (le_max_left _ _).trans F5
  have f6 := (le_max_left _ _).trans ((le_max_right _ _).trans F5)
  have f7 := (le_max_right _ _).trans ((le_max_right _ _).trans F5)
  rw [div_le_iff₀ τ0] at f5 f6
  rw [div_le_iff₀ (by positivity)] at f7
  -- the fourth moments
  have four : ∀ h : List (Perm (Fin n)), Rect h → h.length < m →
      (qKern n).mean (fun σ => xi u h σ ^ 4) h ≤ F4 m (K / n) ((n : ℝ) ^ (-2 + 6 * δ)) w P := fun h hh hl =>
    fourth_le H hu hh hl.le (by linarith) (tail h hh hl)
  have pw : w ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-2 + 6 * δ)) * √(n : ℝ) = (n : ℝ) ^ (-(1 / 2 - 16 * δ)) := by
    rw [Real.sqrt_eq_rpow, hw, ← Real.rpow_natCast, ← Real.rpow_mul n0r.le]
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add n0r, ← Real.rpow_add n0r, ← Real.rpow_add n0r]; congr 1; push_cast; ring
  have g2 : 2 * w ^ 2 * ((n : ℝ) * (n : ℝ) ^ (-2 + 6 * δ)) * √(n : ℝ) ≤ τ := by
    refine le_trans (le_of_eq ?_) F2.le
    rw [← pw]; ring
  have g3 : (n : ℝ) ^ 5 * P ≤ τ := (Pk 5 (by norm_num)).trans (by rw [div_le_iff₀ n0r]; linarith)
  have g4 : K ^ 4 / n ≤ τ := by rw [div_le_iff₀ n0r]; linarith
  have fn := fourth_num (N := n) (K := K) (b := (n : ℝ) ^ (-2 + 6 * δ)) (w := w) (P := P) (x := x) (τ := τ) (m := m)
    n1r K1 (by positivity) P0 xn mn sm x1 x2 g2 g3 g4
  refine ⟨V0, ?_, ?_⟩
  · rcases le_total (m : ℝ) ((n : ℝ) ^ (1 - 7 * δ)) with small | large
    · -- small `m`
      have a := case_direct H hu
      have y1 : (m : ℝ) ≤ (n : ℝ) ^ (-δ) * n := by
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add n0r]
        exact small.trans (Real.rpow_le_rpow_of_exponent_le n1r (by linarith))
      have y2 : m * ((n : ℝ) * (n : ℝ) ^ (-2 + 6 * δ)) ≤ (n : ℝ) ^ (-δ) := by
        refine (mul_le_mul_of_nonneg_right small (by positivity)).trans (le_of_eq ?_)
        nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add n0r, ← Real.rpow_add n0r]; congr 1; ring
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d := direct_num (K := K) n1r xn y1 y2 (m1.trans y1)
      have d' := mul_le_mul_of_nonneg_left F1.le x0.le
      have t : (qKern n).E m (fun h => |M2 u m h - Vu u m n|) [] ≤ 2 * (ε₀ * x) := by
        have := mul_le_mul_of_nonneg_right e'e x0.le
        linarith
      have := mul_le_mul_of_nonneg_left V1 hε.le
      have p : 0 ≤ ε₀ * x := by positivity
      have q : 4 * (ε₀ * x) = ε * (c₁ * x) := by rw [hε₀]; ring
      linarith
    · -- large `m`
      have eK : Real.exp 1 / n ≤ K / n := div_le_div_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) n0r.le
      have a := case_squares H hu eK V0 four
      have r : √(m * F4 m (K / n) ((n : ℝ) ^ (-2 + 6 * δ)) w P) ≤ ε₀ * x := by
        refine (Real.sqrt_le_sqrt (fn.trans (mul_le_mul_of_nonneg_right τ1 (sq_nonneg x)))).trans (le_of_eq ?_)
        rw [← mul_pow, Real.sqrt_sq (by positivity)]
      have mK : (m : ℝ) * (K / n) ≤ K := by
        rw [← mul_div_assoc, div_le_iff₀ n0r, mul_comm K]
        exact mul_le_mul_of_nonneg_right mn (by linarith)
      have DE : 0 ≤ (qKern n).E m DeltaL [] := Kern.E_nonneg _ fun h => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
      have r2 : 4 * (m * (K / n)) * (qKern n).E m DeltaL [] ≤ ε₀ * x := by
        calc 4 * (m * (K / n)) * (qKern n).E m DeltaL [] ≤ 4 * K * (ε' * x) :=
              mul_le_mul (by linarith) D DE (by linarith)
          _ = 4 * K * ε' * x := by ring
          _ = ε₀ * x := by rw [e'K]
      have hcore := (core n N6 m hm (le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) n0r.le) hL) u hu hV).2
      have cm : c₁ * m / n * m ≤ Vu u m n := le_trans (le_of_eq (by ring)) hV
      have c0 : 0 < c₁ * m / n := by positivity
      have cc : c₁ * m / n ≤ c₁ := by rw [div_le_iff₀ n0r]; exact mul_le_mul_of_nonneg_left mn hc₁.le
      have hB : 1 ≤ 4 * w ^ 2 / (c₁ * m / n) := by
        rw [le_div_iff₀ c0]; nlinarith
      have l1 := l1_close hu (by omega) m0 (by omega) c0 cm w3 hB tail hcore (TV n N1 m m1000)
      have y3 : (n : ℝ) ≤ (n : ℝ) ^ (7 * δ) * m := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left large (by positivity))
        rw [← Real.rpow_add n0r, show 7 * δ + (1 - 7 * δ) = 1 by ring, Real.rpow_one]
      have u1 : 16 * C / c₁ * (w ^ 2 * (n : ℝ) ^ (7 * δ) * (n : ℝ) ^ (-c)) ≤ ε / 8 := by
        refine le_trans (le_of_eq ?_) F3.le
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul n0r.le, ← Real.rpow_add n0r, ← Real.rpow_add n0r]
        congr 2; push_cast; ring
      have u2 : 4 / c₁ * ((n : ℝ) ^ 3 * P) ≤ ε / 8 := by
        refine (mul_le_mul_of_nonneg_left (Pk 3 (by norm_num)) (by positivity)).trans ?_
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have lg := large_num (N := n) (M := m) (c₁ := c₁) (w := w) (C := C) (d := (n : ℝ) ^ (-c)) (P := P) (ε := ε / 8)
        (y := (n : ℝ) ^ (7 * δ)) n0r m0r hc₁ C0 (by positivity) y3 u1 rfl u2
      have phi : (qKern n).E m (fun h => |PhiL u h - 1|) [] ≤ 3 * (ε / 8) := by linarith
      have := mul_le_mul_of_nonneg_left phi V0.le
      have v := mul_le_mul_of_nonneg_left V1 hε.le
      have q : 4 * (ε₀ * x) = ε * (c₁ * x) := by rw [hε₀]; ring
      have p : 0 ≤ ε * Vu u m n := by positivity
      linarith
  · have one : ∀ s ∈ range m, (qKern n).E s (fun h => (qKern n).mean (fun σ => xi u h σ ^ 4) h) [] ≤
        F4 m (K / n) ((n : ℝ) ^ (-2 + 6 * δ)) w P := fun s hs => by
      have hs := mem_range.1 hs
      exact (E_mono_rect (g := fun _ => F4 m (K / n) ((n : ℝ) ^ (-2 + 6 * δ)) w P) (by omega) fun h hl hh =>
        four h hh (by omega)).trans (Kern.E_const _ _ _ _).le
    refine (sum_le_sum one).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    refine fn.trans ?_
    have a := mul_le_mul_of_nonneg_right τ2 (sq_nonneg x)
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) V1 2) hε.le
    refine a.trans (le_trans (le_of_eq ?_) b)
    ring

end

end HamRows.First
