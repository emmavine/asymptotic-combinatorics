module

public import BlockLaws.Model.Scale
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace BlockLaws

open Finset

variable {n D i j k : ℕ}

noncomputable section


theorem Latin.lines {L : Square n} (h : Latin L) : Lines (incidence L) (fun _ => 1) := by
  refine ⟨fun y z d => ?_, fun x z d => ?_, fun x y d => ?_⟩
  · simpa [incidence] using (h.2 y).sum_comp (fun a => if a = z then (1:ℤ) else 0)
  · simpa [incidence] using (h.1 x).sum_comp (fun a => if a = z then (1:ℤ) else 0)
  · simp [incidence]

theorem incidence_weight (L : Square n) (x y z : Fin n) :
    weight (incidence L x y z) = if L x y = z then 1 else 0 := by
  by_cases h : L x y = z <;> simp [weight, incidence, h]

theorem Latin.bounded {L : Square n} (h : Latin L) : Bounded (incidence L) 1 := by
  refine ⟨fun y z => ?_, fun x z => ?_, fun x y => ?_⟩ <;> simp only [incidence_weight]
  · exact le_of_eq (by simpa using (h.2 y).sum_comp (fun a => if a = z then (1:ℝ) else 0))
  · exact le_of_eq (by simpa using (h.1 x).sum_comp (fun a => if a = z then (1:ℝ) else 0))
  · simp

theorem incidence_gram (L : Square n) (hn : 0 < n) :
    gram (incidence L) = fun _ _ => 1 := by
  funext a b
  simp [gram, incidence, ite_mul, mul_ite, sq, div_self (show (n:ℝ)*n ≠ 0 by positivity)]

theorem incidence_generates (L : Square n) : Generates (incidence L) 1 1 := by
  intro d
  refine ⟨1,fun _ _ => 1, fun _ => 1, ?_, by simp, ?_⟩
  · intro a
    have hu : ∀ x y z : Fin n, incidence L x y z = (fun _ => 1) ↔ L x y = z := by
      intro x y z
      by_cases h : L x y = z <;> simp [funext_iff, incidence, h]
    simp [occurrences, hu, sq]
  · intro e
    simp [Subsingleton.elim d e]

/-- Passing from the signed theorem to ordinary Latin squares costs no constants. -/
theorem latin_of_universal (h : UniversalLaw) : LatinUniversality := by
  obtain ⟨C,hC,N,hN,hU⟩ := h 1 zero_lt_one 1 1 le_rfl zero_lt_one
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i j k s t u hs ht hu L K hL hK E
  have hn' := hN.trans hn
  have h0 := hU n hn s t u hs ht hu (incidence L) (incidence K) _ hL.bounded hL.lines
    (incidence_generates L) hK.bounded hK.lines (incidence_generates K)
    ((incidence_gram L hn').trans (incidence_gram K hn').symm) E
  rw [← scale_error]
  exact h0.trans (div_le_div_of_nonneg_left hC.le (pow_pos (scale_pos hn') _)
    (pow_le_pow_right₀ (scale_ge hn') (by decide)))

theorem cyclic_latin (n : ℕ) [NeZero n] : Latin (fun x y : Fin n => x + y) :=
  ⟨fun x => (Equiv.addLeft x).bijective, fun y => (Equiv.addRight y).bijective⟩

theorem equal_sizes (m : ℕ) (hm : 2^40 ≤ 2*m) :
    Valid (2*m) (fun _ : Colour 1 => m) := by
  have hp : (0 : ℝ) < 2*m := by exact_mod_cast (show 0 < 2*m by omega)
  refine ⟨le_rfl, by simp [Colour, Fintype.card_option, two_mul], ?_⟩
  intro a
  have ht : (2 : ℝ) ≤ scale (2*m) ^ 4 := by
    rw [scale_colours]
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 2^40)
      (by exact_mod_cast hm : (2:ℝ)^40 ≤ ((2*m : ℕ) : ℝ)) (by norm_num : (0:ℝ) ≤ 1/40)
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at h
    norm_num at h ⊢
    exact h
  simp only [prob, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc]
  rw [le_div_iff₀ hp]
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg m)


end
end BlockLaws
