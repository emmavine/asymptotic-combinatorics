module

public import ProperPlex.Probabilities.Families
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ProperPlex.Probabilities
open Finset

noncomputable section

open Selection
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r k : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ} {D G : Finset E} {s : Stage V E r}
  {p W : E → ℝ} {φ η : V → ℝ} {δ ε : E → ℝ}

open Filter

def logLevel (n : ℕ) : ℕ := ⌈4 * Real.log (n : ℝ)⌉₊

theorem logLevel_between (hn : (1 : ℝ) ≤ Real.log n) :
    4 * Real.log n ≤ (logLevel n : ℝ) ∧ (logLevel n : ℝ) ≤ 5 * Real.log n := by
  refine ⟨Nat.le_ceil _,?_⟩
  apply (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * Real.log n)).le.trans
  linarith

theorem logLevel_upper (hn : (1 : ℝ) ≤ Real.log n) : 2*n < 2^(logLevel n) := by
  have hn' : 0 < (n : ℝ) := by
    by_cases h : n = 0
    · norm_num [h] at hn
    · positivity
  have ht := (logLevel_between hn).1
  have hc := Real.log_two_gt_d9
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : Real.log (2 * (n : ℝ)) < Real.log ((2 : ℝ)^(logLevel n)) := by
    rw [Real.log_mul (by norm_num) hn'.ne',Real.log_pow]
    nlinarith only [ht,hc,hl,hn,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ Real.log 2 by linarith) (Nat.cast_nonneg (α := ℝ) (logLevel n))]
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp he

theorem eventual_log (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop a)

theorem eventual_power (d : ℕ) : ∀ᶠ n : ℕ in atTop, (5 * Real.log n)^d ≤ (n : ℝ) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : 0 < 1 / (5 : ℝ)^d)),
    eventually_gt_atTop 0] with n he hn
  change Real.log n ^ d / (1*(n : ℝ) + 0) < _ at he
  rw [one_mul,add_zero, div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at he
  rw [mul_pow]
  exact he.le

theorem scale_atTop (R : ℕ) : ∀ᶠ n : ℕ in atTop, Scale n (logLevel n) ∧ R ≤ logLevel n := by
  filter_upwards [eventual_log 1000, eventual_log R, eventual_power 1000] with n hn hr hs
  have h1 : (1 : ℝ) ≤ Real.log n := by linarith
  obtain ⟨hl,hu⟩ := logLevel_between h1
  refine ⟨⟨?_,?_,logLevel_upper h1⟩,?_⟩
  · exact_mod_cast (show (1000 : ℝ) ≤ logLevel n by linarith)
  · exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 1000).trans hs
  · exact_mod_cast (show (R : ℝ) ≤ logLevel n by linarith)

end

end ProperPlex.Probabilities
