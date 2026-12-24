module

public import GrayFine.Matchings.Iteration
public import GrayFine.Defs

/-!
# Proposition 3.1: the pressure of the matchings of the cube

`press d s = 2^(-d) log Z(s)`, where a matching `M` has weight `(s/d)^|M|`. Its derivative is `(1 - G₀(s)) / (2s)`, and it
bounds the number of perfect matchings, (3.3).
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open Gray3.DegreeModel Gray3.DegreeModel.Dimer
open scoped Classical

noncomputable section

namespace GrayFine

variable {d : ℕ}

/-- The partition function. -/
def part (d : ℕ) (s : ℝ) : ℝ := ∑ M ∈ matchings (Gray3.Q d), (s / d) ^ M.card

def press (d : ℕ) (s : ℝ) : ℝ := Real.log (part d s) / 2 ^ d

lemma part_eq (s : ℝ) : Z (Gray3.Q d) (fun _ => s / d) univ = part d s := by
  rw [Z_sum, restrict_univ]
  exact sum_congr rfl fun M _ => by rw [prod_const]

lemma part_pos {s : ℝ} (hs : 0 ≤ s) : 0 < part d s := by
  rw [← part_eq]
  exact Z_pos _ (fun _ => by positivity) _

lemma part_zero (hd : 0 < d) : part d 0 = 1 := by
  unfold part
  rw [sum_eq_single_of_mem ∅ (by simp [matchings, RuskeySavage.IsMatchingOf, RuskeySavage.deg])]
  · simp
  · intro M _ hM
    rw [zero_div, zero_pow]
    exact (card_pos.mpr (nonempty_iff_ne_empty.mpr hM)).ne'

/-- Translations of the cube. -/
def shiftE (a : V d) : Equiv.Perm (V d) where
  toFun x := fun i => xor (a i) (x i)
  invFun x := fun i => xor (a i) (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma dist_shift (a x y : V d) : hammingDist (shiftE a x) (shiftE a y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp [shiftE]

lemma invariant_cube (c : ℝ) : Invariant (Gray3.Q d) (fun _ => c) := by
  intro x y
  refine ⟨shiftE (fun i => xor (x i) (y i)), ?_, fun a b => ?_, fun _ _ _ => rfl⟩
  · funext i
    change xor (xor (x i) (y i)) (x i) = y i
    cases x i <;> cases y i <;> rfl
  · change hammingDist a b = 1 ↔ hammingDist _ _ = 1
    rw [dist_shift]

lemma msg_root (s : ℝ) (v : V d) : msg s [] v = monomer (Gray3.Q d) (fun _ => s / d) v := by
  rw [monomer_eq, msg, message]
  simp [avail]

/-- `∑ |M| w(M)` in terms of the probability that a vertex is not covered. -/
lemma sum_card {s : ℝ} (hs : 0 ≤ s) (v : V d) :
    2 * ∑ M ∈ matchings (Gray3.Q d), (M.card : ℝ) * (s / d) ^ M.card = 2 ^ d * ((1 - msg s [] v) * part d s) := by
  have hZ := part_pos (d := d) hs
  have h1 : ∀ x : V d, (1 - msg s [] v) * part d s =
      ∑ M ∈ matchings (Gray3.Q d), (RuskeySavage.deg M x : ℝ) * (s / d) ^ M.card := by
    intro x
    have hx : msg s [] v = msg s [] x := by
      rw [msg_root, msg_root]
      exact (invariant_cube (d := d) (s / d)).const v x
    have hp : msg s [] x * part d s =
        ∑ M ∈ matchings (Gray3.Q d), (if RuskeySavage.deg M x = 0 then (s / d) ^ M.card else 0) := by
      rw [msg_root, monomer, free_event, prob]
      simp only [prod_const, mem_singleton, forall_eq]
      rw [← part, div_mul_cancel₀ _ hZ.ne', sum_filter]
    rw [hx, sub_mul, one_mul, hp, part, ← sum_sub_distrib]
    refine sum_congr rfl fun M hM => ?_
    have hle := (mem_matchings.mp hM).2 x
    interval_cases h : RuskeySavage.deg M x <;> simp
  have h2 : ∑ x : V d, (1 - msg s [] v) * part d s = 2 ^ d * ((1 - msg s [] v) * part d s) := by
    rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card (V d) = 2 ^ d by simp [V]]
    push_cast
    rfl
  rw [← h2, sum_congr rfl fun x _ => h1 x, sum_comm, mul_sum]
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_mul, ← mul_assoc]
  congr 1
  have hl : RuskeySavage.IsLoopless M := fun e he => (Gray3.Q d).not_isDiag_of_mem_edgeSet ((mem_matchings.mp hM).1 e he)
  exact_mod_cast (RuskeySavage.WP3.sum_deg hl).symm

theorem press_hasDeriv (hd : 0 < d) {s : ℝ} (hs : 0 < s) (v : V d) :
    HasDerivAt (press d) ((1 - msg s [] v) / (2 * s)) s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hZ := part_pos (d := d) hs.le
  have h1 : HasDerivAt (part d) (∑ M ∈ matchings (Gray3.Q d), (M.card : ℝ) * (s / d) ^ (M.card - 1) * (1 / d)) s := by
    unfold part
    refine HasDerivAt.fun_sum fun M _ => ?_
    exact (hasDerivAt_pow M.card (s / d)).comp s ((hasDerivAt_id s).div_const (d : ℝ))
  have h2 := (h1.log hZ.ne').div_const ((2 : ℝ) ^ d)
  refine h2.congr_deriv ?_
  have h3 : ∑ M ∈ matchings (Gray3.Q d), (M.card : ℝ) * (s / d) ^ (M.card - 1) * (1 / d) =
      (∑ M ∈ matchings (Gray3.Q d), (M.card : ℝ) * (s / d) ^ M.card) / s := by
    rw [sum_div]
    refine sum_congr rfl fun M _ => ?_
    rcases Nat.eq_zero_or_pos M.card with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hk, Nat.succ_sub_one, pow_succ]
      field_simp
  have h4 := sum_card hs.le v
  rw [h3]
  field_simp
  linear_combination h4

lemma press_continuousAt (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) : ContinuousAt (press d) s := by
  have hZ := part_pos (d := d) hs
  have h : Continuous (part d) := by unfold part; fun_prop
  exact (h.continuousAt.log hZ.ne').div_const _

lemma press_zero (hd : 0 < d) : press d 0 = 0 := by simp [press, part_zero hd]

/-- **(3.3).** -/
theorem free_le_press (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    freeEnergy d ≤ press d s - Real.log s / 2 + Real.log d / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpm : 0 < PM (Gray3.Q d) := pm_pos hd
  have hcard : ∀ M ∈ perfect (Gray3.Q d), 2 * M.card = 2 ^ d := by
    intro M hM
    have h := mem_perfect.mp hM
    have hl : RuskeySavage.IsLoopless M := fun e he => (Gray3.Q d).not_isDiag_of_mem_edgeSet (h.1.1 e he)
    rw [← RuskeySavage.WP3.sum_deg hl, sum_congr rfl fun x _ => h.2 x]
    simp [V]
  have hsub : perfect (Gray3.Q d) ⊆ matchings (Gray3.Q d) := fun M hM => mem_matchings.mpr (mem_perfect.mp hM).1
  have h1 : (PM (Gray3.Q d) : ℝ) ^ 2 * (s / d) ^ (2 ^ d) ≤ part d s ^ 2 := by
    have h2 : ∑ M ∈ perfect (Gray3.Q d), (s / d) ^ M.card ≤ part d s :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    obtain ⟨M₀, hM₀⟩ := card_pos.mp hpm
    have h3 : ∑ M ∈ perfect (Gray3.Q d), (s / d) ^ M.card = PM (Gray3.Q d) * (s / d) ^ M₀.card := by
      rw [sum_congr rfl fun M hM => by rw [show M.card = M₀.card by have := hcard M hM; have := hcard M₀ hM₀; omega],
        sum_const, nsmul_eq_mul, PM]
    rw [h3] at h2
    calc (PM (Gray3.Q d) : ℝ) ^ 2 * (s / d) ^ (2 ^ d) = (PM (Gray3.Q d) * (s / d) ^ M₀.card) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm _ 2, hcard M₀ hM₀]
      _ ≤ _ := by gcongr
  have hp : (0 : ℝ) < PM (Gray3.Q d) := by exact_mod_cast hpm
  have h4 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_div hs.ne' hd0.ne'] at h4
  push_cast at h4
  have hV : (0 : ℝ) < 2 ^ d := by positivity
  change (2 ^ d : ℝ)⁻¹ * Real.log (PM (Gray3.Q d)) ≤ _
  rw [press, inv_mul_eq_div, ← sub_nonneg]
  have : Real.log (part d s) / 2 ^ d - Real.log s / 2 + Real.log d / 2 - Real.log (PM (Gray3.Q d)) / 2 ^ d =
      (2 * Real.log (part d s) - (2 * Real.log (PM (Gray3.Q d)) + 2 ^ d * (Real.log s - Real.log d))) / (2 * 2 ^ d) := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (by linarith) (by positivity)

end GrayFine
