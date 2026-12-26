module

public import Variance.Trunc.Tail
public import Variance.Row.Mgf

@[expose] public section

/-!
# The truncation: `RowMgf → RowTrunc`
-/

namespace Variance.Trunc

open Finset Equiv Intercalates Filter Variance.Row
open scoped Topology

variable {n : ℕ}

theorem small_tail {η : ℝ} (h0 : 0 < η) : ∀ᶠ n : ℕ in atTop, 75 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ η) ≤ 1 := by
  have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / η) 1 one_pos).comp
    ((tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 75 by norm_num)), eventually_ge_atTop 1]
    with n hn _
  simp only [Function.comp_apply] at hn
  have e : ((n : ℝ) ^ η) ^ (2 / η) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ h0.ne']
    exact_mod_cast Real.rpow_natCast (n : ℝ) 2
  rw [e, neg_one_mul] at hn
  linarith

theorem floor_small {η : ℝ} (h1 : η ≤ 1 / 100) (hn : 1000 ≤ n) : 2 * (⌊(n : ℝ) ^ η⌋₊ + 2) ≤ n := by
  have n1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have a : (n : ℝ) ^ η ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)
  have s0 := Real.sqrt_nonneg (n : ℝ)
  have f := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) η)
  have : (2 : ℝ) * (⌊(n : ℝ) ^ η⌋₊ + 2) ≤ n := by nlinarith
  exact_mod_cast this

/-- Jensen's inequality for the exponential of a sum of at most `N` terms. -/
theorem exp_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) :
    Real.exp (∑ i ∈ s, x i) ≤ ∑ i ∈ s, (s.card : ℝ)⁻¹ * Real.exp (s.card * x i) := by
  have c0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have j := convexOn_exp.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := fun i => (s.card : ℝ) * x i)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ c0]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at j
  refine le_trans (le_of_eq ?_) j
  congr 1
  exact sum_congr rfl fun i _ => by rw [inv_mul_cancel_left₀ c0]

theorem stepTrunc : StepTrunc := by
  rintro ⟨C, n₁, mgf⟩ η h0 h1
  obtain ⟨n₂, tail⟩ := eventually_atTop.1 (small_tail h0)
  refine ⟨625 * |C|, max (max n₁ n₂) 1000, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 1000 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨fam n, card_fam n, fun D hD => fam_small (by omega) hD, fun A h rect hl => ?_⟩
  set w : ℝ := (n : ℝ) ^ η with hw
  have w0 : 0 ≤ w := Real.rpow_nonneg n0.le _
  have ne : (matchings (hostG h)).Nonempty := matchings_nonempty (isHost_of_rect rect) (by omega)
  have low : ∀ σ, YA A h σ - ∑ D ∈ fam n, trunc w A h D σ ≤
      ∑ D ∈ fam n, excRow w D (h ++ [σ]) h.length := by
    intro σ
    rw [YA_eq, ← sum_sub_distrib]
    refine sum_le_sum fun D _ => ?_
    have := le_trunc w0 A h D σ
    linarith
  have c25 : ((fam n).card : ℝ) ≤ 25 := by exact_mod_cast card_fam n
  have fne : (fam n).Nonempty := ⟨cell (⟨0, by omega⟩, ⟨0, by omega⟩), cell_mem _⟩
  have c0 : (0 : ℝ) < (fam n).card := by exact_mod_cast card_pos.2 fne
  refine ⟨fun σ => ∑ D ∈ fam n, trunc w A h D σ, fun σ => ?_, fun σ _ => low σ, ?_, fun lam => ?_⟩
  · dsimp only
    rw [YA_eq]
    exact sum_le_sum fun D _ => trunc_le w A h D σ
  · unfold BA
    rw [← ex_sub]
    refine (ex_mono fun σ _ => low σ).trans ?_
    rw [ex_sum]
    refine (sum_le_sum fun D _ => ex_excRow_le rect hn3 hl D w0 (floor_small h1 hn3)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have p : 0 ≤ 3 * (n : ℝ) ^ 2 * Real.exp (-w) := by positivity
    have := mul_le_mul_of_nonneg_right c25 p
    have := tail n hn2
    linarith
  · set N : ℝ := ((fam n).card : ℝ) with hN
    set X : ℝ := 625 * |C| * (lam ^ 2 * (n : ℝ) ^ (1 + 2 * η)) with hX
    have rp : w ^ 2 * n = (n : ℝ) ^ (1 + 2 * η) := by
      rw [Real.rpow_add n0, Real.rpow_one, mul_comm 2 η, Real.rpow_mul n0.le, mul_comm]
      congr 1
      exact_mod_cast (Real.rpow_natCast w 2).symm
    have each : ∀ D ∈ fam n, ex (hostG h) (fun σ =>
        Real.exp (N * lam * (trunc w A h D σ - ex (hostG h) (trunc w A h D)))) ≤ Real.exp X := by
      intro D hD
      refine (mgf n hn1 (hostG h) h.length (isHost_of_rect rect) hl D (fam_small (by omega) hD) _ w w0
        (infc_lip univ _ D w0 _) (N * lam)).trans (Real.exp_le_exp.2 ?_)
      rw [rp]
      have q0 : 0 ≤ lam ^ 2 * (n : ℝ) ^ (1 + 2 * η) := by positivity
      have n2 : N ^ 2 ≤ 625 := by nlinarith
      calc C * ((N * lam) ^ 2 * (n : ℝ) ^ (1 + 2 * η))
          = C * N ^ 2 * (lam ^ 2 * (n : ℝ) ^ (1 + 2 * η)) := by ring
        _ ≤ |C| * 625 * (lam ^ 2 * (n : ℝ) ^ (1 + 2 * η)) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg N)).trans
            (mul_le_mul_of_nonneg_left n2 (abs_nonneg C))) q0
        _ = X := by rw [hX]; ring
    have point : ∀ σ ∈ matchings (hostG h), Real.exp (lam * (∑ D ∈ fam n, trunc w A h D σ -
        ex (hostG h) fun σ => ∑ D ∈ fam n, trunc w A h D σ)) ≤ ∑ D ∈ fam n, N⁻¹ *
          Real.exp (N * lam * (trunc w A h D σ - ex (hostG h) (trunc w A h D))) := by
      intro σ _
      have e : lam * (∑ D ∈ fam n, trunc w A h D σ - ex (hostG h) fun σ => ∑ D ∈ fam n, trunc w A h D σ) =
          ∑ D ∈ fam n, lam * (trunc w A h D σ - ex (hostG h) (trunc w A h D)) := by
        rw [ex_sum, ← sum_sub_distrib, mul_sum]
      rw [e]
      refine (exp_sum_le (fam n) fne _).trans (le_of_eq (sum_congr rfl fun D _ => ?_))
      rw [← hN, mul_assoc]
    refine (ex_mono point).trans ?_
    rw [ex_sum]
    refine (sum_le_sum (g := fun _ => N⁻¹ * Real.exp X) fun D hD => ?_).trans (le_of_eq ?_)
    · rw [ex_const_mul]
      exact mul_le_mul_of_nonneg_left (each D hD) (by positivity)
    · rw [sum_const, nsmul_eq_mul, ← hN, ← mul_assoc, mul_inv_cancel₀ c0.ne', one_mul]

/-- The truncation, without hypothesis. -/
theorem rowTrunc : RowTrunc := stepTrunc rowMgf

end Variance.Trunc
