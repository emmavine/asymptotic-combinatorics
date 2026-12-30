module

public import PermutationDecompositions.ProductEnergy.Fibers

@[expose] public section

/-! Averaging the successive coordinate replacements over ordered pairs of vertices. -/

namespace PermutationDecompositions.ProductEnergy

open Finset Function
open scoped Classical

noncomputable section

variable {r : ℕ} {X : Fin r → Type}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {G : ∀ i, SimpleGraph (X i)} {m : ℝ}

private def mix (k : ℕ) (x y : ∀ i, X i) : ∀ i, X i :=
  fun i => if i.val < k then y i else x i

private theorem next_vertex (i : Fin r) (x y : ∀ j, X j) :
    mix (i.val+1) x y = update (mix i.val x y) i (y i) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [update_self]
    simp [mix]
  rw [update_of_ne hj]
  have he : j.val ≠ i.val := Fin.val_injective.ne hj
  simp only [mix, show j.val < i.val+1 ↔ j.val < i.val by omega]

private def exchange_initial (k : ℕ) :
    ((∀ j, X j) × (∀ j, X j)) ≃ ((∀ j, X j) × (∀ j, X j)) :=
  let e := fun p : (∀ j, X j) × (∀ j, X j) =>
    (mix k p.1 p.2, mix k p.2 p.1)
  have he : Involutive e := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i.val < k <;> simp [e, mix, hi]
  ⟨e, e, he, he⟩

private theorem sum_mix (k : ℕ) (F : (∀ j, X j) → ℝ) :
    (∑ p : (∀ j, X j) × (∀ j, X j), F (mix k p.1 p.2)) =
      (Fintype.card (∀ j, X j) : ℝ) * ∑ x, F x := by
  calc
    _ = ∑ p : (∀ j, X j) × (∀ j, X j), F p.1 :=
      Fintype.sum_equiv (exchange_initial (X := X) k) (fun p => F (mix k p.1 p.2))
        (fun p => F p.1) fun _ => rfl
    _ = _ := by rw [Fintype.sum_prod_type_right]; simp only [sum_const, card_univ, nsmul_eq_mul]

private def delta (f : (∀ i, X i) → ℝ) (x y : ∀ i, X i) (i : Fin r) : ℝ :=
  f (mix (i.val+1) x y) - f (mix i.val x y)

private theorem telescope (f : (∀ i, X i) → ℝ) (x y : ∀ i, X i) :
    (f x - f y)^2 ≤ (r : ℝ) * ∑ i, (delta f x y i)^2 := by
  let a := fun k => f (mix k x y)
  have he : (∑ i, delta f x y i) = f y - f x := by
    have hr : mix r x y = y := by funext i; simp [mix, i.isLt]
    have h₀ : mix 0 x y = x := by funext i; simp [mix]
    calc
      _ = ∑ k ∈ range r, (a (k+1) - a k) :=
        Fin.sum_univ_eq_sum_range (fun k => a (k+1) - a k) _
      _ = a r - a 0 := sum_range_sub a r
      _ = _ := by dsimp [a]; rw [hr, h₀]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) (delta f x y)
  rw [sub_sq_comm]
  simpa only [one_mul, one_pow, he, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

private theorem sum_step (hc : ∀ i, (G i).Connected)
    (hm : ∀ i, (Fintype.card (X i) : ℝ) ≤ m)
    (f : (∀ i, X i) → ℝ) (i : Fin r) :
    (∑ p : (∀ j, X j) × (∀ j, X j), (delta f p.1 p.2 i)^2) ≤
      (2*m+1)^2 * ((Fintype.card (∀ j, X j) : ℝ) * (m * energy (cartesian G) 1 f)) := by
  calc
    _ ≤ ∑ p : (∀ j, X j) × (∀ j, X j),
        (2*m+1)^2 * fiber G 1 f i (mix i.val p.1 p.2) := by
      refine sum_le_sum fun p _ => ?_
      let z := mix i.val p.1 p.2
      have hh := difference (hc i) (hm i) (fun v => f (update z i v)) (p.2 i) (z i)
      rw [update_eq_self] at hh
      unfold delta
      rw [next_vertex]
      exact hh
    _ = (2*m+1)^2 * ((Fintype.card (∀ j, X j) : ℝ) * ∑ z, fiber G 1 f i z) := by
      rw [← mul_sum, sum_mix]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_fiber G 1 f i (hm i)) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem ordinary (hc : ∀ i, (G i).Connected) (hm : ∀ i, (Fintype.card (X i) : ℝ) ≤ m)
    (f : (∀ i, X i) → ℝ) :
    ∃ c, (∑ x, (f x - c)^2) ≤ (r : ℝ)^2 * m * (2*m+1)^2 * energy (cartesian G) 1 f := by
  have : Nonempty (∀ i, X i) := ⟨fun i => Classical.choice (hc i).nonempty⟩
  let B := (2*m+1)^2 * ((Fintype.card (∀ j, X j) : ℝ) * (m * energy (cartesian G) 1 f))
  apply Energy.center
  calc
    _ = ∑ p : (∀ j, X j) × (∀ j, X j), (f p.1 - f p.2)^2 :=
      (Fintype.sum_prod_type (fun p : (∀ j, X j) × (∀ j, X j) => (f p.1 - f p.2)^2)).symm
    _ ≤ ∑ p : (∀ j, X j) × (∀ j, X j), (r : ℝ) * ∑ i, (delta f p.1 p.2 i)^2 :=
      sum_le_sum fun p _ => telescope f p.1 p.2
    _ = (r : ℝ) * ∑ i, ∑ p : (∀ j, X j) × (∀ j, X j), (delta f p.1 p.2 i)^2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (r : ℝ) * ∑ _i : Fin r, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_step hc hm f i) (Nat.cast_nonneg _)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold B
      ring

end

end PermutationDecompositions.ProductEnergy
