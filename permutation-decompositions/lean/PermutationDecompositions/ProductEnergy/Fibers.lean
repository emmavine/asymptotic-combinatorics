module

public import PermutationDecompositions.CayleyEnergy.Paths

@[expose] public section

/-! Energy in a single factor and over a family of parallel fibers. -/

namespace PermutationDecompositions.ProductEnergy

open Finset Function
open scoped Classical

noncomputable section

section Scalar

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℝ}

theorem paths (hc : G.Connected) (hm : (Fintype.card V : ℝ) ≤ m) :
    Energy.ShortPaths G m := by
  intro x y
  obtain ⟨p, hp⟩ := hc.exists_isPath x y
  have hh := hp.length_lt_natCard
  rw [Nat.card_eq_fintype_card] at hh
  exact ⟨p, le_trans (by exact_mod_cast hh.le) hm⟩

private theorem scalar_step (σ : ℝ) (f : V → ℝ) (x y : V) (ha : G.Adj x y) :
    (∑ _i : Unit, (f x - σ * f y)^2) ≤ energy G σ f := by
  let row := fun a => ∑ b, if G.Adj a b then (f a - σ * f b)^2 else 0
  have hx : row x ≤ ∑ a, row a :=
    single_le_sum (f := row) (fun a _ => by
      unfold row
      exact sum_nonneg fun b _ => by split <;> positivity) (mem_univ x)
  have hy := single_le_sum (s := univ)
    (f := fun b => if G.Adj x b then (f x - σ * f b)^2 else 0)
    (fun _ _ => by split <;> positivity) (mem_univ y)
  rw [if_pos ha] at hy
  rw [Fintype.sum_unique]
  exact hy.trans hx

theorem difference (hc : G.Connected) (hm : (Fintype.card V : ℝ) ≤ m)
    (f : V → ℝ) (x y : V) :
    (f x - f y)^2 ≤ (2*m+1)^2 * energy G 1 f := by
  obtain ⟨p, hp⟩ := paths hc hm x y
  have hm' : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hw := Energy.walk_bound (fun a (_ : Unit) => f a) (by norm_num : (1:ℝ)^2 = 1)
    (Energy.nonneg G 1 f) (scalar_step _ f) p (by linarith : (p.length : ℝ) ≤ 2*m+1)
  simpa only [Fintype.sum_unique, one_pow, one_mul] using hw

theorem scalar_signless (hc : G.Connected) (hm : (Fintype.card V : ℝ) ≤ m)
    (hn : ¬ TwoSides G) (f : V → ℝ) (x : V) :
    f x ^ 2 ≤ (2*m+1)^2 * energy G (-1) f := by
  simpa only [Fintype.sum_unique] using Energy.signless (paths hc hm) hn
    (fun a (_ : Unit) => f a) (Energy.nonneg G (-1) f) (scalar_step _ f) x

end Scalar

variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable (G : ∀ i, SimpleGraph (X i)) (σ : ℝ) (f : (∀ i, X i) → ℝ)

def fiber (i : Fin r) (x : ∀ i, X i) : ℝ :=
  energy (G i) σ (fun a => f (update x i a))

private def row (x : ∀ i, X i) : ℝ :=
  ∑ y, if (cartesian G).Adj x y then (f x - σ * f y)^2 else 0

private theorem fiber_le (i : Fin r) (x : ∀ i, X i) :
    fiber G σ f i x ≤ ∑ a : X i, row G σ f (update x i a) := by
  unfold fiber energy edges
  refine sum_le_sum fun a _ => ?_
  let e := fun y => if (cartesian G).Adj (update x i a) y then
    (f (update x i a) - σ * f y)^2 else 0
  calc
    _ ≤ ∑ b : X i, e (update x i b) := by
      refine sum_le_sum fun b _ => ?_
      split
      · next hab =>
        have ha : (cartesian G).Adj (update x i a) (update x i b) := by
          refine ⟨i, by simpa using hab, fun j hj => ?_⟩
          rw [update_of_ne hj, update_of_ne hj]
        exact le_of_eq (if_pos ha).symm
      · unfold e
        split <;> positivity
    _ = ∑ y ∈ univ.image (update x i), e y :=
      (sum_image (update_injective x i).injOn).symm
    _ ≤ ∑ y, e y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by unfold e; split <;> positivity)
    _ = _ := rfl

private def exchange (i : Fin r) : ((∀ j, X j) × X i) ≃ ((∀ j, X j) × X i) :=
  let e := fun p : (∀ j, X j) × X i => (update p.1 i p.2, p.1 i)
  have h : Involutive e := by
    rintro ⟨x, a⟩
    simp [e]
  ⟨e, e, h, h⟩

/-- Each ambient row is counted once for every possible original value in the factor. -/
theorem sum_fiber {m : ℝ} (i : Fin r) (hm : (Fintype.card (X i) : ℝ) ≤ m) :
    ∑ x, fiber G σ f i x ≤ m * energy (cartesian G) σ f := by
  calc
    _ ≤ ∑ x, ∑ a : X i, row G σ f (update x i a) :=
      sum_le_sum fun x _ => fiber_le G σ f i x
    _ = ∑ p : (∀ j, X j) × X i, row G σ f (update p.1 i p.2) :=
      (Fintype.sum_prod_type (fun p : (∀ j, X j) × X i => row G σ f (update p.1 i p.2))).symm
    _ = ∑ p : (∀ j, X j) × X i, row G σ f p.1 :=
      Fintype.sum_equiv (exchange (X := X) i) (fun p => row G σ f (update p.1 i p.2))
        (fun p => row G σ f p.1) fun _ => rfl
    _ = (Fintype.card (X i) : ℝ) * energy (cartesian G) σ f := by
      rw [Fintype.sum_prod_type_right]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Energy.nonneg _ _ _)

end

end PermutationDecompositions.ProductEnergy
