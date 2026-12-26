module

public import DiscrepancyKN.Process
public import Discrepancy.Matching
public import Intercalates.Process
public import Discrepancy.Martingale
public import Intercalates.EdgeProbability

/-!
# Classes of rounds: lemmas used by the theorems
-/

@[expose] public section

namespace DiscrepancyKN

open Finset Equiv Discrepancy Sequential OneFactorizations Filter
open scoped Classical Topology

set_option maxRecDepth 20000

variable {N T : ℕ}

/-- A small set of rounds can be placed first. -/
theorem exists_first {n : ℕ} (U : Finset (Fin n)) : ∃ ρ : Perm (Fin n), ∀ s ∈ U, (ρ.symm s).val < U.card := by
  have le : U.card ≤ n := (card_le_univ U).trans_eq (Fintype.card_fin n)
  set V : Finset (Fin n) := univ.filter fun i => i.val < U.card with hV
  have cV : V.card = U.card := by
    have e : V.image Fin.val = range U.card := by
      ext k
      simp only [hV, mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk; exact ⟨⟨k, lt_of_lt_of_le hk le⟩, hk, rfl⟩
    have := congrArg card e
    rwa [card_image_of_injective _ Fin.val_injective, card_range] at this
  set e : U ≃ V := equivOfCardEq cV.symm with he
  refine ⟨e.extendSubtype.symm, fun s hs => ?_⟩
  rw [symm_symm, extendSubtype_apply_of_mem e s hs]
  exact (mem_filter.1 (e ⟨s, hs⟩).2).2

theorem prob_perm (ρ : Perm (Fin (N - 1))) (P : (Fin (N - 1) → Perm (Fin N)) → Prop) :
    prob N (fun F => P (F ∘ ρ)) = prob N P := by
  unfold prob
  rw [card_perm ρ P]

/-! ## The classes -/

theorem card_class {n : ℕ} (m a : ℕ) :
    (univ.filter fun i : Fin n => i.val % m = a).card ≤ n / m + 1 := by
  have sub : (univ.filter fun i : Fin n => i.val % m = a).image Fin.val ⊆
      (range (n / m + 1)).image fun p => a + m * p := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have r := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / m, mem_range.2 ?_, by rw [← r]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ Fin.val_injective, card_range] at this

theorem eventually_log : ∀ᶠ n : ℕ in atTop, 16 * Nat.clog 2 (n ^ 3) ≤ n := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (t.eventually_lt_const (show (0 : ℝ) < 1 / 4913 by norm_num))
  refine eventually_atTop.2 ⟨16 * M + 256, fun n hn => ?_⟩
  set m := n / 16 with hm
  have m1 : M ≤ m := by omega
  have m2 : n ≤ 17 * m := by omega
  have h := hM m m1
  rw [div_lt_iff₀ (by positivity)] at h
  have p : n ^ 3 ≤ 2 ^ m := by
    have h1 : (n : ℝ) ≤ 17 * m := by exact_mod_cast m2
    have h2 : (n : ℝ) ^ 3 ≤ (17 * m) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    have h3 : (n : ℝ) ^ 3 ≤ 2 ^ m := by
      rw [mul_pow] at h2; linarith
    exact_mod_cast h3
  have c := (Nat.clog_le_iff_le_pow one_lt_two).2 p
  omega

theorem class_small {N m : ℕ} (hm : m = 2001) (hN : 10000000 ≤ N) (a : ℕ) :
    (univ.filter fun i : Fin (N - 1) => i.val % m = a).card ≤ N / 2000 := by
  refine (card_class m a).trans ?_
  subst hm
  omega

theorem tv_tendsto : Tendsto (fun n : ℕ => tvDist (2 * n) (2 * n / 2000)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, h⟩ := Sequential.theoremTVLinear (1 / 1000) (by norm_num) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have a := h n hn (2 * n / 2000) (by
    have c : 2000 * (2 * n / 2000) ≤ 2 * n := Nat.mul_div_le _ _
    have : (2000 : ℝ) * ((2 * n / 2000 : ℕ) : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast c
    have z : (0 : ℝ) ≤ ((2 * n / 2000 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at this z ⊢
    linarith)
  have b : 0 ≤ tvDist (2 * n) (2 * n / 2000) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg b]
  linarith

theorem smallEmpty_of_low {A : ℝ} {F : Fin (N - 1) → Perm (Fin N)} (hN : 0 < N) (h : LowDiscrepancy A F) :
    SmallEmptyBoxes A F := by
  intro X Y Z e
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h' := h X Y Z
  rw [e, Nat.cast_zero, zero_sub, abs_neg] at h'
  set P : ℝ := (X.card : ℝ) * Y.card * Z.card with hP
  have P0 : 0 ≤ P := by positivity
  rcases P0.eq_or_lt with z | p
  · rw [← z]; positivity
  have s0 : 0 < Real.sqrt P := Real.sqrt_pos.2 p
  have s2 : Real.sqrt P ^ 2 = P := Real.sq_sqrt P0
  have a : Real.sqrt P ≤ A * N := by
    rw [abs_of_nonneg (div_nonneg P0 n0.le), div_le_iff₀ n0] at h'
    refine le_of_mul_le_mul_right ?_ s0
    rw [← sq, s2]
    exact h'.trans (le_of_eq (by ring))
  have := pow_le_pow_left₀ s0.le a 2
  rw [s2, mul_pow] at this
  exact this

end DiscrepancyKN
