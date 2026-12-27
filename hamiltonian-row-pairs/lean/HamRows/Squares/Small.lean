module

public import HamRows.Squares.Core

/-!
# The reversed sum of the squares tends to `V` in mean, uniformly
-/

@[expose] public section

namespace HamRows.Squares

open Finset Equiv Intercalates Filter
open Schedules (Kern)
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

theorem Va_ref (u : ℕ → ℕ → ℝ) (m n : ℕ) : Va (ref u m) m n = Vu u m n := (Vu_reverse u m n).symm

/-- The square root term. `x = m² / n`. -/
theorem root_num {N M K b x τ : ℝ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hM : √N ≤ M) (hx : x * N = M ^ 2)
    (h1 : 8 * K ^ 2 ≤ τ * √N) (h2 : 2 * K ≤ τ * x) (h3 : 8 * K * (N * b + K ^ 2 / N) ≤ τ) (h4 : 2 * (N * b + K ^ 2 / N) * √N ≤ τ) :
    M * ((K / N + M * (b + (K / N) ^ 2)) * (8 * (M * (M * (K / N))) + 2 * M)) ≤ 4 * τ * x ^ 2 := by
  have N0 : 0 < N := by linarith
  have s0 : 0 < √N := Real.sqrt_pos.2 N0
  have s2 : √N ^ 2 = N := Real.sq_sqrt N0.le
  have M0 : 0 < M := by linarith
  have x0 : 0 < x := by
    have : 0 < x * N := by rw [hx]; positivity
    exact pos_of_mul_pos_left this N0.le
  set β := N * b + K ^ 2 / N with hβ
  have β0 : 0 ≤ β := by positivity
  have e : M * ((K / N + M * (b + (K / N) ^ 2)) * (8 * (M * (M * (K / N))) + 2 * M)) =
      x * (8 * K ^ 2 * M / N) + 2 * K * x + 8 * K * β * x ^ 2 + 2 * β * (x * M) := by
    have hx' : x = M ^ 2 / N := by rw [← hx]; field_simp
    rw [hx', hβ]; field_simp; ring
  rw [e]
  have Mx : M ≤ x * √N := by
    have a : M * √N ≤ M ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hM M0.le
    rw [← hx] at a
    have b : M * √N ≤ x * √N * √N := by rw [mul_assoc, ← sq, s2]; exact a
    exact le_of_mul_le_mul_right b s0
  have t1 : x * (8 * K ^ 2 * M / N) ≤ τ * x ^ 2 := by
    have a : 8 * K ^ 2 * M / N ≤ τ * x := by
      rw [div_le_iff₀ N0]
      calc 8 * K ^ 2 * M ≤ τ * √N * (x * √N) := mul_le_mul h1 Mx M0.le (by positivity)
        _ = τ * x * √N ^ 2 := by ring
        _ = τ * x * N := by rw [s2]
    have := mul_le_mul_of_nonneg_left a x0.le
    linarith
  have t2 : 2 * K * x ≤ τ * x ^ 2 := by have := mul_le_mul_of_nonneg_right h2 x0.le; linarith
  have t3 : 8 * K * β * x ^ 2 ≤ τ * x ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg x)
  have t4 : 2 * β * (x * M) ≤ τ * x ^ 2 := by
    calc 2 * β * (x * M) ≤ 2 * β * (x * (x * √N)) := by gcongr
      _ = 2 * β * √N * x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
  linarith

/-- The hypotheses of `Mart` and `Core`, from the previous steps. -/
theorem hyps {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hκ : 0 < κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (PN : PairNear) (TT : Tails) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) ≤ κ * n →
      Hyp n m (K / n) ((n : ℝ) ^ (-2 + 6 * δ)) ∧ Near n m (K / n) := by
  obtain ⟨C, n₁, P⟩ := PN
  obtain ⟨C', n₂, T⟩ := TT δ hδ hδ1 κ hκ h1 hκδ
  refine ⟨|C| + 3, by linarith [abs_nonneg C], max 1 (max n₁ n₂), fun n hn m hm => ?_⟩
  have n0 : 0 < n := (le_max_left _ _).trans hn
  have N1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have N2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have n0r : (0 : ℝ) < n := by exact_mod_cast n0
  have m1000 : 1000 * m ≤ n := by
    have : (1000 * m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have e3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have near : ∀ h : List (Perm (Fin n)), Rect h → h.length ≤ m → ∀ s < h.length, |pH h s - Real.exp 1 / n| ≤ |C| / n := by
    intro h hh hl s hs
    have a := P n N1 h hh (by omega) s hs
    have b : C * ((h.length : ℝ) / n) ≤ |C| := by
      have x : (h.length : ℝ) / n ≤ 1 := by rw [div_le_one n0r]; exact_mod_cast (by omega : h.length ≤ n)
      have x0 : 0 ≤ (h.length : ℝ) / n := by positivity
      nlinarith [le_abs_self C, abs_nonneg C]
    have e : pH h s - Real.exp 1 / n = (n * pH h s - Real.exp 1) / n := by field_simp
    rw [e, abs_div, abs_of_pos n0r]
    exact div_le_div_of_nonneg_right (a.trans b) n0r.le
  refine ⟨⟨by positivity, by positivity, by omega, fun h hh hl s hs => ?_, fun h hh hl s hs s' hs' ne => ?_⟩, fun h hh hl s hs => ?_⟩
  · have := (abs_le.1 (near h hh hl s hs)).2
    rw [add_div]
    have : Real.exp 1 / n ≤ 3 / n := div_le_div_of_nonneg_right e3.le n0r.le
    linarith
  · exact (T n N2 h hh ((Nat.cast_le.2 hl).trans hm)).1 s hs s' hs' ne
  · refine (near h hh hl s hs).trans (div_le_div_of_nonneg_right (by linarith) n0r.le)

set_option maxHeartbeats 1000000 in
/-- **The reversed sum, asymptotically.** -/
theorem core_small {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hκ : 0 < κ) (h1 : κ ≤ 1 / 1000) (hκδ : 50 * κ ≤ δ) (PN : PairNear)
    (DS : DeltaSmall) (TT : Tails) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, (m : ℝ) ≤ κ * n → L * n ≤ (m : ℝ) ^ 2 → ∀ u, Coef u → c₁ * (m : ℝ) ^ 2 / n ≤ Vu u m n →
      0 < Vu u m n ∧ (qKern n).E m (fun h => |PhiL u h.reverse - 1|) [] ≤ ε := by
  obtain ⟨K, K1, n₁, HY⟩ := hyps hδ hδ1 hκ h1 hκδ PN TT
  set ε₀ := ε * c₁ / 4 with hε₀
  have e0 : 0 < ε₀ := by positivity
  set η := ε₀ / K with hη
  have η0 : 0 < η := by positivity
  set ε' := ε₀ / ((1 + 1 / η) * K + 1) with hε'
  have e'0 : 0 < ε' := by positivity
  set τ := ε₀ ^ 2 / 4 with hτ
  have τ0 : 0 < τ := by positivity
  obtain ⟨n₂, DS⟩ := DS ε' e'0
  have cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- the powers of `n`
  have lim1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / 2 : ℝ))) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp cast
  have lim2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 - 6 * δ))) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by linarith)).comp cast
  have E1 := lim1.eventually_ge_atTop (8 * K ^ 2 / τ)
  have E2 := lim1.eventually_ge_atTop (4 * K ^ 2 / τ)
  have E3 := (tendsto_order.1 lim2).2 (τ / 4) (by positivity)
  have E4 := lim1.eventually_ge_atTop (16 * K / τ * (τ / 4) * 2 + 4 * K)
  have E5 := cast.eventually_ge_atTop (K ^ 2 / ε₀)
  obtain ⟨n₃, EV⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and (E5.and (eventually_ge_atTop 1))))))
  refine ⟨max 1 (2 * K / τ), lt_of_lt_of_le one_pos (le_max_left _ _), max n₁ (max n₂ n₃), fun n hn m hm hL u hu hV => ?_⟩
  have HY := HY n ((le_max_left _ _).trans hn) m hm
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := EV n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have n1r : (1 : ℝ) ≤ n := by exact_mod_cast F6
  have n0r : (0 : ℝ) < n := by linarith
  have m1000 : 1000 * m ≤ n := by
    have : (1000 * m : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have D := (DS n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) m m1000).2.2
  rw [← Real.sqrt_eq_rpow] at F1 F2 F4
  set x := (m : ℝ) ^ 2 / n with hx
  have xn : x * n = (m : ℝ) ^ 2 := by rw [hx]; field_simp
  have x1 : max 1 (2 * K / τ) ≤ x := by rw [hx, le_div_iff₀ n0r]; exact hL
  have x11 : 1 ≤ x := (le_max_left _ _).trans x1
  have x0 : 0 < x := by linarith
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0r
  have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n0r.le
  have sm : √(n : ℝ) ≤ m := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg m), ← xn]; exact le_mul_of_one_le_left n0r.le x11
  have V0 : c₁ * x ≤ Vu u m n := by rw [hx, ← mul_div_assoc]; exact hV
  have Vpos : 0 < Vu u m n := lt_of_lt_of_le (by positivity) V0
  refine ⟨Vpos, ?_⟩
  -- the term `n b √n`
  have bn : (n : ℝ) * (n : ℝ) ^ (-2 + 6 * δ) * √(n : ℝ) = (n : ℝ) ^ (-(1 / 2 - 6 * δ)) := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add n0r, ← Real.rpow_add n0r]; congr 1; ring
  have r4 : 2 * (n * (n : ℝ) ^ (-2 + 6 * δ) + K ^ 2 / n) * √(n : ℝ) ≤ τ := by
    have a : K ^ 2 / n * √(n : ℝ) ≤ τ / 4 := by
      have : K ^ 2 / n * √(n : ℝ) = K ^ 2 / √(n : ℝ) := by nth_rewrite 1 [← s2]; field_simp
      rw [this, div_le_iff₀ s0]
      rw [div_le_iff₀ τ0] at F2; linarith
    have : 2 * (n * (n : ℝ) ^ (-2 + 6 * δ) + K ^ 2 / n) * √(n : ℝ) =
        2 * (n * (n : ℝ) ^ (-2 + 6 * δ) * √(n : ℝ) + K ^ 2 / n * √(n : ℝ)) := by ring
    rw [this, bn]; linarith
  have r3 : 8 * K * (n * (n : ℝ) ^ (-2 + 6 * δ) + K ^ 2 / n) ≤ τ := by
    set β := (n : ℝ) * (n : ℝ) ^ (-2 + 6 * δ) + K ^ 2 / n with hβ
    have β0 : 0 ≤ β := by positivity
    have g : 4 * K ≤ √(n : ℝ) := by
      have : 0 ≤ 16 * K / τ * (τ / 4) * 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2 * β)
    linarith
  have r1 : 8 * K ^ 2 ≤ τ * √(n : ℝ) := by rw [div_le_iff₀ τ0] at F1; linarith
  have r2 : 2 * K ≤ τ * x := by
    have := (le_max_right _ _).trans x1
    rw [div_le_iff₀ τ0] at this; linarith
  have root := root_num (N := n) (M := m) (K := K) (b := (n : ℝ) ^ (-2 + 6 * δ)) (x := x) (τ := τ) n1r K1 (by positivity) τ0.le sm xn r1 r2 r3 r4
  have root' : √(m * ((K / n + m * ((n : ℝ) ^ (-2 + 6 * δ) + (K / n) ^ 2)) * (8 * (m * (m * (K / n))) + 2 * m))) ≤ ε₀ * x := by
    refine (Real.sqrt_le_sqrt root).trans ?_
    rw [show 4 * τ * x ^ 2 = (ε₀ * x) ^ 2 by rw [hτ]; ring, Real.sqrt_sq (by positivity)]
  have core := core_bound (a := ref u m) HY.1 HY.2 (fun r s => hu _ _) η0
  rw [Va_ref] at core
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have t1 : η * (m * (m * (K / n))) = ε₀ * x := by rw [hη, hx]; field_simp
  have DE : 0 ≤ (qKern n).E m DeltaL [] := Kern.E_nonneg _ fun h => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have t2 : ((1 + 1 / η) * (m * (K / n)) + 1) * (qKern n).E m DeltaL [] ≤ ε₀ * x := by
    have a : (m : ℝ) * (K / n) ≤ K := by
      rw [← mul_div_assoc, div_le_iff₀ n0r, mul_comm K]
      exact mul_le_mul_of_nonneg_right mn (zero_le_one.trans K1)
    calc _ ≤ ((1 + 1 / η) * K + 1) * (ε' * x) := by gcongr
      _ = ε₀ * x := by rw [hε']; field_simp
  have t3 : (m : ℝ) * (m * (K / n) ^ 2) ≤ ε₀ * x := by
    have : (m : ℝ) * (m * (K / n) ^ 2) = K ^ 2 / n * x := by rw [hx]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ x0.le
    rw [div_le_iff₀ n0r]; rw [div_le_iff₀ e0] at F5; linarith
  have tot : (qKern n).E m (fun h => |∑ s ∈ range m, Dd (ref u m) h s ^ 2 - Vu u m n|) [] ≤ ε * Vu u m n := by
    have : 4 * (ε₀ * x) ≤ ε * Vu u m n := by
      have := mul_le_mul_of_nonneg_left V0 hε.le
      rw [hε₀]; linarith
    linarith
  have e : (qKern n).E m (fun h => |PhiL u h.reverse - 1|) [] =
      (Vu u m n)⁻¹ * (qKern n).E m (fun h => |∑ s ∈ range m, Dd (ref u m) h s ^ 2 - Vu u m n|) [] := by
    rw [← Kern.E_mul]
    refine Kern.E_congr _ fun h hl => ?_
    have hl : h.length = m := by simpa using hl
    rw [PhiL_reverse, hl]
    have : (∑ s ∈ range m, Dd (ref u m) h s ^ 2) / Vu u m n - 1 = (Vu u m n)⁻¹ * (∑ s ∈ range m, Dd (ref u m) h s ^ 2 - Vu u m n) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.2 Vpos)]
  rw [e, inv_mul_le_iff₀ Vpos, mul_comm]
  exact tot

end

end HamRows.Squares
