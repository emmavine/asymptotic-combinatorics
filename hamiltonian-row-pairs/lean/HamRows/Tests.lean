module

public import HamRows.Statement
public import Intercalates.Tests

/-!
# Exact values of the definitions for `n = 2, 3, 4`

* `n = 2`: 2 squares, `X = 1`; `n = 3`: 12 squares, `X = 3`;
* `n = 4`: 576 squares, `X = 0` for 144 of them (the group `(Z/2)²`) and `X = 4` for the other 432: mean 3, variance 3;
* `n = 5`: see `TestsFive.lean`.

The same values are given by the independent programs `experiences/tables.py` and, in the folder of the article, `program/exact.cpp`.
Everything is computed in the kernel of Lean (`decide +kernel`); the tables below are checked.
-/

@[expose] public section

namespace HamRows

open Finset Equiv Intercalates

variable {n : ℕ}

/-! ## A decidable form -/

/-- The orbit of one column is everything. -/
def Orb (z : Fin n) (σ τ : Perm (Fin n)) : Prop := ∀ d, ∃ i : Fin n, (fun c => σ.symm (τ c))^[i] z = d

instance (z : Fin n) : DecidableRel (Orb z) := fun σ τ => by unfold Orb; infer_instance

theorem isHam_iff (z : Fin n) (σ τ : Perm (Fin n)) : IsHam σ τ ↔ Orb z σ τ := by
  have it : ∀ i : ℕ, ((σ⁻¹ * τ) ^ i : Perm (Fin n)) z = (fun c => σ.symm (τ c))^[i] z := fun i => by
    rw [← Perm.iterate_eq_pow]; rfl
  constructor
  · intro h d
    obtain ⟨i, hi⟩ := (h z d).exists_nat_pow_eq
    rw [it] at hi
    set f : Fin n → Fin n := fun c => σ.symm (τ c) with hf
    have per : 0 < Function.minimalPeriod f z := by
      refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
      refine ⟨orderOf (σ⁻¹ * τ), orderOf_pos _, ?_⟩
      change f^[orderOf (σ⁻¹ * τ)] z = z
      rw [← it, pow_orderOf_eq_one]; rfl
    have small : Function.minimalPeriod f z ≤ n := by
      have := Function.minimalPeriod_le_card (f := f) (x := z)
      rwa [Fintype.card_fin] at this
    refine ⟨⟨i % Function.minimalPeriod f z, (Nat.mod_lt _ per).trans_le small⟩, ?_⟩
    change f^[i % Function.minimalPeriod f z] z = d
    rw [Function.iterate_mod_minimalPeriod_eq]; exact hi
  · intro h
    have reach : ∀ d, (σ⁻¹ * τ).SameCycle z d := fun d => by
      obtain ⟨i, hi⟩ := h d
      exact ⟨(i : ℕ), by rw [zpow_natCast, it]; exact hi⟩
    exact fun c d => (reach c).symm.trans (reach d)

/-- The indicator of a Hamiltonian pair. -/
def hm (z : Fin n) (σ τ : Perm (Fin n)) : ℕ := if Orb z σ τ then 1 else 0

theorem numHam_eq (z : Fin n) (F : Fin n → Perm (Fin n)) :
    numHam F = ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), hm z (F p.1) (F p.2) := by
  classical
  unfold numHam hm
  rw [← filter_filter, card_filter]
  exact sum_congr rfl fun p _ => if_congr (isHam_iff z _ _) rfl rfl

/-! ## The first row may be the identity -/

theorem far_mul (a σ τ : Perm (Fin n)) : Far (a * σ) (a * τ) ↔ Far σ τ := by simp [Far]

theorem hm_mul (z : Fin n) (a σ τ : Perm (Fin n)) : hm z (a * σ) (a * τ) = hm z σ τ := by
  have : (fun c => (a * σ).symm ((a * τ) c)) = fun c => σ.symm (τ c) := by
    funext c; simp [Perm.mul_def]
  exact if_congr (by unfold Orb; rw [this]) rfl rfl

/-- A sum over the Latin squares of order `k + 1`; the first row is the identity. -/
theorem sum_latin {k : ℕ} (g : ℕ → ℕ) : ∑ F ∈ latinSquares (k + 1), g (numHam F) =
    (k + 1).factorial * ∑ G : Fin k → Perm (Fin (k + 1)), if (∀ i j, i ≠ j → Far (Matrix.vecCons 1 G i) (Matrix.vecCons 1 G j)) then
      g (∑ p ∈ univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2), hm 0 (Matrix.vecCons 1 G p.1) (Matrix.vecCons 1 G p.2))
      else 0 := by
  classical
  have e : latinSquares (k + 1) = univ.filter fun F : Fin (k + 1) → Perm (Fin (k + 1)) => ∀ i j, i ≠ j → Far (F i) (F j) := by
    ext F; rw [mem_latinSquares, mem_filter, and_iff_right (mem_univ _)]
  rw [e, sum_filter, Intercalates.sum_cons]
  have one : ∀ a : Perm (Fin (k + 1)), ∑ G : Fin k → Perm (Fin (k + 1)),
      (if (∀ i j, i ≠ j → Far (Matrix.vecCons a G i) (Matrix.vecCons a G j)) then g (numHam (Matrix.vecCons a G)) else 0) =
      ∑ G : Fin k → Perm (Fin (k + 1)), if (∀ i j, i ≠ j → Far (Matrix.vecCons 1 G i) (Matrix.vecCons 1 G j)) then
        g (∑ p ∈ univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2), hm 0 (Matrix.vecCons 1 G p.1) (Matrix.vecCons 1 G p.2))
        else 0 := by
    intro a
    rw [← (Equiv.piCongrRight fun _ : Fin k => Equiv.mulLeft a).sum_comp]
    refine sum_congr rfl fun G _ => ?_
    have c : ∀ i, Matrix.vecCons a ((Equiv.piCongrRight fun _ : Fin k => Equiv.mulLeft a) G) i = a * Matrix.vecCons 1 G i := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp
    simp only [numHam_eq 0, c, far_mul, hm_mul]
  rw [sum_congr rfl fun a _ => one a, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-! ## The other rows are in a table -/

/-- A permutation given by the digits of two numbers, in base `n`. -/
def dig (n : ℕ) [NeZero n] (x : ℕ) (c : Fin n) : Fin n := ⟨x / n ^ (c : ℕ) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- The sum over the rows which differ from the identity everywhere. -/
theorem sum_table {k d : ℕ} (P : Fin d → Perm (Fin (k + 1))) (inj : Function.Injective P) (all : ∀ b, Far 1 b → ∃ i, P i = b)
    {l : ℕ} (φ : (Fin l → Perm (Fin (k + 1))) → ℕ) (zero : ∀ G, (∃ i, ¬Far 1 (G i)) → φ G = 0) : ∑ G, φ G = ∑ I : Fin l → Fin d, φ (P ∘ I) := by
  refine (Fintype.sum_of_injective (fun I : Fin l → Fin d => P ∘ I) (fun I J h => ?_) _ _ (fun G hG => ?_) fun _ => rfl).symm
  · funext i; exact inj (congrFun h i)
  · refine zero G ?_
    by_contra q
    push Not at q
    choose I hI using fun i => all _ (q i)
    exact hG ⟨I, funext hI⟩

/-- The value of a list of rows which begins with the identity. -/
def val {k : ℕ} (g : ℕ → ℕ) (G : Fin k → Perm (Fin (k + 1))) : ℕ :=
  if (∀ i j, i ≠ j → Far (Matrix.vecCons 1 G i) (Matrix.vecCons 1 G j)) then
    g (∑ p ∈ univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2), hm 0 (Matrix.vecCons 1 G p.1) (Matrix.vecCons 1 G p.2)) else 0

theorem val_zero {k : ℕ} (g : ℕ → ℕ) (G : Fin k → Perm (Fin (k + 1))) (h : ∃ i, ¬Far 1 (G i)) : val g G = 0 := by
  obtain ⟨i, hi⟩ := h
  exact if_neg fun q => hi (q 0 i.succ (Fin.succ_ne_zero i).symm)

theorem sum_latin' {k d : ℕ} (P : Fin d → Perm (Fin (k + 1))) (inj : Function.Injective P) (all : ∀ b, Far 1 b → ∃ i, P i = b)
    (g : ℕ → ℕ) : ∑ F ∈ latinSquares (k + 1), g (numHam F) = (k + 1).factorial * ∑ I : Fin k → Fin d, val g (P ∘ I) := by
  rw [sum_latin]
  exact congrArg _ (sum_table P inj all (val g) (val_zero g))

/-! ## Orders 2, 3, 4 -/

def P3 (i : Fin 2) : Perm (Fin 3) where
  toFun := dig 3 ([7, 11].getD i 0)
  invFun := dig 3 ([11, 7].getD i 0)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

theorem P3_inj : Function.Injective P3 := by unfold Function.Injective; decide +kernel

theorem P3_all : ∀ b, Far 1 b → ∃ i, P3 i = b := by decide +kernel

def P4 (i : Fin 9) : Perm (Fin 4) where
  toFun := dig 4 ([177, 57, 141, 114, 78, 30, 147, 75, 27].getD i 0)
  invFun := dig 4 ([177, 147, 114, 141, 78, 75, 57, 30, 27].getD i 0)
  left_inv := by revert i; decide +kernel
  right_inv := by revert i; decide +kernel

theorem P4_inj : Function.Injective P4 := by unfold Function.Injective; decide +kernel

theorem P4_all : ∀ b, Far 1 b → ∃ i, P4 i = b := by decide +kernel

/-- `n = 2`: 2 squares, one pair of rows, which is Hamiltonian. -/
theorem distribution_two : (latinSquares 2).card = 2 ∧ ((latinSquares 2).filter fun F => numHam F = 1).card = 2 := by
  rw [card_eq_sum_ones, card_filter]
  refine ⟨(sum_latin (k := 1) fun _ => 1).trans ?_, (sum_latin (k := 1) fun x => if x = 1 then 1 else 0).trans ?_⟩ <;> decide +kernel

/-- `n = 3`: 12 squares, all pairs of rows are Hamiltonian. -/
theorem distribution_three : (latinSquares 3).card = 12 ∧ ((latinSquares 3).filter fun F => numHam F = 3).card = 12 := by
  rw [card_eq_sum_ones, card_filter]
  refine ⟨(sum_latin' P3 P3_inj P3_all fun _ => 1).trans ?_,
    (sum_latin' P3 P3_inj P3_all fun x => if x = 3 then 1 else 0).trans ?_⟩ <;> decide +kernel

/-- The bit `9 i + j`: the rows `i` and `j` agree nowhere. -/
def FAR4 : ℕ := 0x1d10849034382420a1b0

/-- The bit `9 i + j`: the rows `i` and `j` form a Hamiltonian pair. -/
def HAM4 : ℕ := 0xc0084002428040020a0

/-- The bit `i`: the row `i` and the identity form a Hamiltonian pair. -/
def ONE4 : ℕ := 0xee

def fr4 (i j : Fin 9) : Bool := FAR4.testBit (9 * i + j)

def hr4 (i j : Fin 9) : ℕ := (HAM4.testBit (9 * i + j)).toNat

def ho4 (i : Fin 9) : ℕ := (ONE4.testBit i).toNat

theorem fr4_eq : ∀ i j, (fr4 i j = true ↔ Far (P4 i) (P4 j)) := by decide +kernel

theorem hr4_eq : ∀ i j, hm 0 (P4 i) (P4 j) = hr4 i j := by decide +kernel

theorem ho4_eq : ∀ i, hm 0 1 (P4 i) = ho4 i := by decide +kernel

theorem far4_one : ∀ i, Far 1 (P4 i) := by decide +kernel

def cnt4 (g : ℕ → ℕ) : ℕ :=
  ∑ a, ∑ b, ∑ c, if fr4 a b && fr4 a c && fr4 b c then g (ho4 a + ho4 b + ho4 c + hr4 a b + hr4 a c + hr4 b c) else 0

theorem sum_four (g : ℕ → ℕ) : ∑ F ∈ latinSquares 4, g (numHam F) = 24 * cnt4 g := by
  have h := sum_latin' P4 P4_inj P4_all g
  rw [show (3 + 1 : ℕ).factorial = 24 by decide] at h
  refine h.trans (congrArg (fun x => 24 * x) ?_)
  unfold cnt4
  rw [Intercalates.sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [Intercalates.sum_cons]
  refine sum_congr rfl fun b _ => ?_
  rw [Intercalates.sum_cons]
  refine sum_congr rfl fun c _ => ?_
  rw [Intercalates.sum_zero]
  change val g (P4 ∘ ![a, b, c]) = _
  unfold val
  refine if_congr ?_ (congrArg g ?_) rfl
  · simp only [Bool.and_eq_true, fr4_eq]
    have sy : ∀ i j : Fin 4, Far (Matrix.vecCons 1 (P4 ∘ ![a, b, c]) i) (Matrix.vecCons 1 (P4 ∘ ![a, b, c]) j) →
        Far (Matrix.vecCons 1 (P4 ∘ ![a, b, c]) j) (Matrix.vecCons 1 (P4 ∘ ![a, b, c]) i) := fun i j h c q => h c q.symm
    constructor
    · intro h
      exact ⟨⟨h 1 2 (by decide), h 1 3 (by decide)⟩, h 2 3 (by decide)⟩
    · rintro ⟨⟨q1, q2⟩, q3⟩ i j hij
      have o := far4_one
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact o _ | exact sy _ _ (o _) | assumption | exact sy _ _ (by assumption)
  · rw [show (univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} by decide]
    simp only [← ho4_eq, ← hr4_eq]
    simp [sum_insert, add_assoc]

/-- `n = 4`: 576 squares; `X = 0` for 144 of them and `X = 4` for the other 432. -/
theorem distribution_four : (latinSquares 4).card = 576 ∧ ((latinSquares 4).filter fun F => numHam F = 0).card = 144 ∧
    ((latinSquares 4).filter fun F => numHam F = 4).card = 432 := by
  rw [card_eq_sum_ones, card_filter, card_filter]
  refine ⟨(sum_four fun _ => 1).trans ?_, (sum_four fun x => if x = 0 then 1 else 0).trans ?_,
    (sum_four fun x => if x = 4 then 1 else 0).trans ?_⟩ <;> decide +kernel

/-! ## Means and variances -/

/-- The mean of a function of `X` when `X` has the values `a` and `b` only. -/
theorem mean_two_values {n N A B a b : ℕ} (h : (latinSquares n).card = N) (hA : ((latinSquares n).filter fun F => numHam F = a).card = A)
    (hB : ((latinSquares n).filter fun F => numHam F = b).card = B) (ab : a ≠ b) (hN : A + B = N) (φ : ℕ → ℝ) :
    mean n (fun F => φ (numHam F)) = (A * φ a + B * φ b) / N := by
  classical
  unfold mean
  rw [h]
  congr 1
  have dis : Disjoint ((latinSquares n).filter fun F => numHam F = a) ((latinSquares n).filter fun F => numHam F = b) :=
    disjoint_filter.2 fun F _ h1 h2 => ab (h1.symm.trans h2)
  have all : ((latinSquares n).filter fun F => numHam F = a) ∪ ((latinSquares n).filter fun F => numHam F = b) = latinSquares n := by
    refine eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    rw [card_union_of_disjoint dis, hA, hB, h, hN]
  rw [← all, sum_union dis, sum_congr rfl fun F hF => by rw [(mem_filter.1 hF).2],
    sum_congr (s₁ := (latinSquares n).filter fun F => numHam F = b) rfl fun F hF => by rw [(mem_filter.1 hF).2], sum_const, sum_const, hA, hB,
    nsmul_eq_mul, nsmul_eq_mul]

theorem mean_four : mean 4 (fun F => (numHam F : ℝ)) = 3 := by
  rw [mean_two_values distribution_four.1 distribution_four.2.1 distribution_four.2.2 (by norm_num) (by norm_num) fun x => (x : ℝ)]
  norm_num

theorem variance_four : mean 4 (fun F => ((numHam F : ℝ) - mean 4 fun F => (numHam F : ℝ)) ^ 2) = 3 := by
  rw [mean_four, mean_two_values distribution_four.1 distribution_four.2.1 distribution_four.2.2 (by norm_num) (by norm_num)
    fun x => ((x : ℝ) - 3) ^ 2]
  norm_num

end HamRows
