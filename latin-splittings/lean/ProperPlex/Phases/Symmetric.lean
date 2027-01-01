module

public import ProperPlex.Phases.Packed
public import Mathlib.Data.Sym.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-! # Packing using symmetric powers of the columns -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {n r : ℕ}

/-- The underlying multiset of the letters in a word. -/
def profile (x : Fin r → Fin n) : Sym (Fin n) r :=
  ⟨univ.val.map x, by simp⟩

/-- All products of r entries of one row, indexed by ordered words. -/
def powerRows (U : I → Fin n → ℂ) (r : ℕ) (i : I) (x : Fin r → Fin n) : ℂ :=
  ∏ k, U i (x k)

theorem powerRows_profile (U : I → Fin n → ℂ) (x y : Fin r → Fin n)
    (h : profile x = profile y) (i : I) : powerRows U r i x = powerRows U r i y := by
  have he := congrArg (fun s : Sym (Fin n) r => (s.val.map (U i)).prod) h
  simpa only [profile, Multiset.map_map, prod_map_val, Function.comp_apply, powerRows] using he

theorem powerRows_unit (U : I → Fin n → ℂ) (hU : ∀ i x, ‖U i x‖ = 1)
    (r : ℕ) (i : I) (x : Fin r → Fin n) : ‖powerRows U r i x‖ = 1 := by
  simp [powerRows, norm_prod, hU]

theorem powerRows_corr (U : I → Fin n → ℂ) (r : ℕ) (i j : I) :
    corr (powerRows U r) i j = corr U i j ^ r := by
  have hp := Fintype.prod_sum (κ := fun _ : Fin r => Fin n)
    (fun _ x => U i x * conj (U j x))
  simpa only [corr, powerRows, prod_const, card_univ, Fintype.card_fin, prod_mul_distrib,
    map_prod] using hp.symm

/-- A word of length r has at most (n+r-1 choose r) distinct column classes. -/
theorem symmetric_packing (U : I → Fin n → ℂ) (hU : ∀ i x, ‖U i x‖ = 1)
    (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T)
    (hoff : ∀ i j, i ≠ j → ‖corr U i j‖ ^ 2 ≤ T) (r : ℕ)
    (ht : 2 * ((n + r - 1).choose r : ℝ) * T ^ r ≤ ((n : ℝ) ^ r) ^ 2) :
    Fintype.card I ≤ 2 * (n + r - 1).choose r := by
  classical
  have hX : 0 < Fintype.card (Fin r → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos hn r
  have he (i j : I) (hij : i ≠ j) : ‖corr (powerRows U r) i j‖ ^ 2 ≤ T ^ r := by
    rw [powerRows_corr, norm_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hoff i j hij) r
  have hc : 2 * (Fintype.card (Sym (Fin n) r) : ℝ) * T ^ r ≤
      (Fintype.card (Fin r → Fin n) : ℝ) ^ 2 := by
    simpa only [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow] using ht
  simpa only [Sym.card_sym_eq_choose, Fintype.card_fin] using
    packing (powerRows U r) (powerRows_unit U hU r) profile (powerRows_profile U) hX
      (pow_nonneg hT _) he hc

end ProperPlex.Phases

end
