module

public import Discrepancy.Statement
public import Discrepancy.Matching
public import Intercalates.Process
public import Discrepancy.Martingale
public import Intercalates.EdgeProbability
public import Intercalates.Assembly.Transfer
public import LatinSeq.Theorem

/-!
# The first rows, exchangeability: lemmas used by the theorems
-/

@[expose] public section

namespace Discrepancy

open Finset Equiv Intercalates Intercalates.Assembly Filter Topology
open scoped Classical

variable {n : ℕ}

/-! ## The first rows -/

theorem row_rounds {T i : ℕ} (hi : i < T) (hn : i < n) (F : Fin n → Perm (Fin n)) :
    row (rounds T F) i = F ⟨i, hn⟩ := by
  unfold row
  rw [getD_rounds hi, ext_of_lt F hn]

theorem eventually_log : ∀ᶠ n : ℕ in atTop, 12 * Nat.clog 2 (n ^ 3) ≤ n := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (t.eventually_lt_const (show (0 : ℝ) < 1 / 2197 by norm_num))
  refine eventually_atTop.2 ⟨12 * M + 144, fun n hn => ?_⟩
  set m := n / 12 with hm
  have m1 : M ≤ m := by omega
  have m2 : n ≤ 13 * m := by omega
  have h := hM m m1
  rw [div_lt_iff₀ (by positivity)] at h
  have p : n ^ 3 ≤ 2 ^ m := by
    have h1 : (n : ℝ) ≤ 13 * m := by exact_mod_cast m2
    have h2 : (n : ℝ) ^ 3 ≤ (13 * m) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    have h3 : (n : ℝ) ^ 3 ≤ 2 ^ m := by
      rw [mul_pow] at h2; linarith
    exact_mod_cast h3
  have c := (Nat.clog_le_iff_le_pow one_lt_two).2 p
  omega

/-! ## Exchangeability and transfer -/

theorem EU_mono {f g : (Fin n → Perm (Fin n)) → ℝ} (h : ∀ F, f F ≤ g F) : EU n f ≤ EU n g := by
  unfold EU
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun F _ => h F) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem prob_EU (P : (Fin n → Perm (Fin n)) → Prop) :
    prob n P = EU n (fun F => if P F then (1 : ℝ) else 0) := by
  unfold prob EU
  rw [sum_boole, smul_eq_mul, inv_mul_eq_div]

theorem prob_le_one (P : (Fin n → Perm (Fin n)) → Prop) : prob n P ≤ 1 := by
  rw [prob_EU]
  refine (EU_mono (g := fun _ => (1 : ℝ)) fun F => by split_ifs <;> norm_num).trans_eq (EU_const _)

theorem prob_mono {P Q : (Fin n → Perm (Fin n)) → Prop} (h : ∀ F ∈ latinSquares n, P F → Q F) :
    prob n P ≤ prob n Q := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun F hF => ?_)
  obtain ⟨a, b⟩ := mem_filter.1 hF
  exact mem_filter.2 ⟨a, h F a b⟩

/-- A small set of rows can be placed first. -/
theorem exists_first (U : Finset (Fin n)) : ∃ ρ : Perm (Fin n), ∀ s ∈ U, (ρ.symm s).val < U.card := by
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

theorem card_class (hn : 2000000 ≤ n) (a : ℕ) :
    (univ.filter fun i : Fin n => i.val % 1001 = a).card ≤ n / 1000 := by
  have sub : (univ.filter fun i : Fin n => i.val % 1001 = a).image Fin.val ⊆
      (range (n / 1001 + 1)).image fun p => a + 1001 * p := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have m := (mem_filter.1 hi).2
    refine mem_image.2 ⟨i.val / 1001, mem_range.2 ?_, by rw [← m]; exact Nat.mod_add_div _ _⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ Fin.val_injective, card_range] at this
  omega

theorem smallEmpty_of_low {A : ℝ} (A0' : 0 ≤ A) {F : Fin n → Perm (Fin n)} (h : LowDiscrepancy A F) :
    SmallEmptyBoxes A F := by
  intro X Y Z e
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : X = ∅ := Finset.eq_empty_of_isEmpty X
    simp [this]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d := h X Y Z
  rw [e, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ n0] at d
  set p : ℝ := (X.card : ℝ) * Y.card * Z.card with hp
  have p0 : 0 ≤ p := by positivity
  have s2 := Real.sq_sqrt p0
  have s0 := Real.sqrt_nonneg p
  set s := Real.sqrt p with hs
  have le : s ≤ A * n := by
    rcases s0.eq_or_lt with z | z
    · rw [← z]; positivity
    refine le_of_mul_le_mul_right ?_ z
    nlinarith
  rw [← s2, ← mul_pow]
  exact pow_le_pow_left₀ s0 le 2

end Discrepancy
