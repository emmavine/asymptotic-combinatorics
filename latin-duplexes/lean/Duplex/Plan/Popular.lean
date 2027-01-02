module

public import Duplex.Dense.Basic

@[expose] public section

/-!
# A popular pair of auxiliary letters

`W` is a set of centres. Every centre of `W` with label `x` in the type `i` is compatible with the labels `P x` and `Q x` of the two other types.
Then some pair of labels is compatible with at least `#W ^ 3 / n ^ 4` centres.
-/

namespace Duplex.Plan
open Finset ProperPlex ProperPlex.LatinParity Duplex.Dense

variable {n : ℕ} {L : Square n}

open Classical in
theorem popular (hL : IsLatin L) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hn : 0 < n) (W : Finset (Cell n))
    (P Q : Fin n → Fin n → Prop) (hP : ∀ f ∈ W, P (label L i f) (label L j f)) (hQ : ∀ f ∈ W, Q (label L i f) (label L k f)) :
    ∃ y z, #W ^ 3 ≤ n ^ 4 * #{f ∈ W | P (label L i f) y ∧ Q (label L i f) z} := by
  let t (x : Fin n) : ℕ := #{f ∈ W | label L i f = x}
  have inj {m : Fin 3} (h : i ≠ m) (x : Fin n) (P : Fin n → Fin n → Prop) (hP : ∀ f ∈ W, P (label L i f) (label L m f)) :
      t x ≤ #{y | P x y} := by
    refine card_le_card_of_injOn (label L m) (fun f hf => ?_) fun f hf g hg hfg => ?_
    · have hf := mem_filter.mp hf
      simpa [← hf.2] using hP f hf.1
    · have hf := mem_filter.mp hf
      have hg := mem_filter.mp hg
      exact ((proper hL).labels _ _ h).1 (Prod.ext (hf.2.trans hg.2.symm) hfg)
  have h1 : ∑ y, ∑ z, #{f ∈ W | P (label L i f) y ∧ Q (label L i f) z} =
      ∑ f ∈ W, #{y | P (label L i f) y} * #{z | Q (label L i f) z} := by
    simp only [card_filter, sum_mul_sum]
    rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
    refine sum_congr rfl fun f _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases h : P (label L i f) y <;> simp [h]
  have h2 : ∑ x, t x ^ 3 ≤ ∑ f ∈ W, #{y | P (label L i f) y} * #{z | Q (label L i f) z} := by
    rw [← sum_fiberwise W (fun f => label L i f)]
    refine sum_le_sum fun x _ => ?_
    calc t x ^ 3 = ∑ f ∈ W with label L i f = x, t x * t x := by
          rw [sum_const, smul_eq_mul, pow_succ, sq, mul_comm]
      _ ≤ _ := sum_le_sum fun f hf => by
          rw [(mem_filter.mp hf).2]
          exact Nat.mul_le_mul (inj hij x P hP) (inj hik x Q hQ)
  have h3 : #W ^ 3 ≤ n ^ 2 * ∑ x, t x ^ 3 := by
    have h4 : #W = ∑ x, t x := card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)
    have h6 : (∑ x, t x) ^ (2 + 1) ≤ #(univ : Finset (Fin n)) ^ 2 * ∑ x, t x ^ (2 + 1) :=
      pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) 2
    rw [h4]
    simpa using h6
  by_contra! hc
  have h7 : ∑ y : Fin n, ∑ z : Fin n, n ^ 4 * #{f ∈ W | P (label L i f) y ∧ Q (label L i f) z} <
      ∑ _y : Fin n, ∑ _z : Fin n, #W ^ 3 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact sum_lt_sum_of_nonempty univ_nonempty fun y _ => sum_lt_sum_of_nonempty univ_nonempty fun z _ => hc y z
  simp only [← mul_sum, h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h7
  have h8 : n ^ 4 * ∑ x, t x ^ 3 ≤ n ^ 4 * ∑ f ∈ W, #{y | P (label L i f) y} * #{z | Q (label L i f) z} :=
    Nat.mul_le_mul_left _ h2
  have h9 : n * (n * #W ^ 3) ≤ n * (n * (n ^ 2 * ∑ x, t x ^ 3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
  have h10 : n * (n * (n ^ 2 * ∑ x, t x ^ 3)) = n ^ 4 * ∑ x, t x ^ 3 := by ring
  omega

end Duplex.Plan
