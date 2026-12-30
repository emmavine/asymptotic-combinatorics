module

public import PermutationDecompositions.ProductEnergy.Ordinary

@[expose] public section

/-! The signless bound from a single non-bipartite factor. -/

namespace PermutationDecompositions.ProductEnergy

open Finset Function
open scoped Classical

variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {G : ∀ i, SimpleGraph (X i)} {m : ℝ}

theorem two_sides (ht : ∀ i, TwoSides (G i)) : TwoSides (cartesian G) := by
  choose I hI using fun i => show ∃ I : Finset (X i), ∀ x y, (G i).Adj x y →
    (x ∈ I ↔ y ∉ I) from ht i
  let a := fun (x : ∀ i, X i) (j : Fin r) => if x j ∈ I j then (1:ℕ) else 0
  let b := fun (x : ∀ i, X i) => ∑ j, a x j
  refine ⟨univ.filter fun x => b x % 2 = 0, ?_⟩
  rintro x y ⟨i, ha, he⟩
  have hs : (∑ j ∈ univ.erase i, a x j) = ∑ j ∈ univ.erase i, a y j := by
    refine sum_congr rfl fun j hj => ?_
    unfold a
    rw [he j (mem_erase.mp hj).1]
  have hx : (∑ j ∈ univ.erase i, a x j) + a x i = b x :=
    sum_erase_add _ _ (mem_univ i)
  have hy : (∑ j ∈ univ.erase i, a y j) + a y i = b y :=
    sum_erase_add _ _ (mem_univ i)
  have hi := hI i _ _ ha
  have hz : a x i + a y i = 1 := by
    by_cases h : y i ∈ I i <;> simp [a, hi, h]
  simp only [mem_filter, mem_univ, true_and]
  omega

theorem signless (hr : 1 ≤ r) (hc : ∀ i, (G i).Connected)
    (hm : ∀ i, (Fintype.card (X i) : ℝ) ≤ m)
    (hn : ¬ TwoSides (cartesian G)) (f : (∀ i, X i) → ℝ) :
    ∑ x, f x ^ 2 ≤ (r : ℝ)^2 * m * (2*m+1)^2 * energy (cartesian G) (-1) f := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ TwoSides (G i) := not_forall.mp (mt two_sides hn)
  have he := Energy.nonneg (cartesian G) (-1) f
  have h₀ : 0 ≤ m := (Nat.cast_nonneg _).trans (hm i)
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ h₁
  calc
    _ ≤ ∑ x, (2*m+1)^2 * fiber G (-1) f i x := by
      refine sum_le_sum fun x _ => ?_
      have hx := scalar_signless (hc i) (hm i) hi (fun a => f (update x i a)) (x i)
      rw [update_eq_self] at hx
      exact hx
    _ = (2*m+1)^2 * ∑ x, fiber G (-1) f i x := (mul_sum ..).symm
    _ ≤ (2*m+1)^2 * (m * energy (cartesian G) (-1) f) :=
      mul_le_mul_of_nonneg_left (sum_fiber G (-1) f i (hm i)) (sq_nonneg _)
    _ ≤ (r:ℝ)^2 * ((2*m+1)^2 * (m * energy (cartesian G) (-1) f)) :=
      le_mul_of_one_le_left (by positivity) h₂
    _ = _ := by ring

theorem bound {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {G : ∀ i, SimpleGraph (X i)} {m : ℝ} (hr : 1 ≤ r)
    (hc : ∀ i, (G i).Connected) (hm : ∀ i, (Fintype.card (X i) : ℝ) ≤ m) :
    Control (cartesian G) ((r : ℝ)^2 * m * (2*m+1)^2) := by
  have h₀ : 0 ≤ m := (Nat.cast_nonneg _).trans (hm ⟨0, hr⟩)
  exact ⟨by positivity, ordinary hc hm, signless hr hc hm⟩

end PermutationDecompositions.ProductEnergy
