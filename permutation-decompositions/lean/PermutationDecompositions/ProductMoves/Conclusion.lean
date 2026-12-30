module

public import PermutationDecompositions.ProductMoves.Factors

@[expose] public section

/-! Lift the factor permutations to single-coordinate moves. -/

namespace PermutationDecompositions.ProductMoves

open Finset Function
open scoped Classical

noncomputable section

variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {G : ∀ i, SimpleGraph (X i)} {d : Fin r → ℕ}

private abbrev Axis (d : Fin r → ℕ) := Σ i : Fin r, Fin (d i)

private def lift (i : Fin r) (p : Equiv.Perm (X i)) : Equiv.Perm (∀ j, X j) where
  toFun x := update x i (p (x i))
  invFun x := update x i (p.symm (x i))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

private theorem commute_lift {i j : Fin r} (h : i ≠ j)
    (p : Equiv.Perm (X i)) (q : Equiv.Perm (X j)) : Commute (lift i p) (lift j q) := by
  apply Equiv.ext
  intro x
  change update (update x j (q (x j))) i (p (update x j (q (x j)) i)) =
    update (update x i (p (x i))) j (q (update x i (p (x i)) j))
  rw [update_of_ne h, update_of_ne h.symm, update_comm h.symm]

private def code (i : Fin r) (a : X i) : ℕ := (Fintype.equivFin _ a).val

private theorem code_injective (i : Fin r) : Injective (code (X := X) i) :=
  Fin.val_injective.comp (Fintype.equivFin (X i)).injective

private def moves (F : ∀ i, Factor (G i) (d i)) : Moves (cartesian G) (Axis d) (Fin r) where
  step a := lift a.1 ((F a.1).step a.2)
  coord x i := code (X := X) i (x i)
  supp a := {a.1}
  separate := by
    intro x y he
    exact funext fun i => code_injective (X := X) i (congrFun he i)
  changes := by
    rintro ⟨i, a⟩ x j
    change code (X := X) j (update x i ((F i).step a (x i)) j) ≠ code (X := X) j (x j) ↔ j ∈ ({i} : Finset _)
    rw [mem_singleton]
    by_cases h : j = i
    · subst j
      rw [update_self]
      refine iff_of_true ?_ rfl
      exact (code_injective (X := X) i).ne ((F i).adjacent a (x i)).ne.symm
    · simp [update_of_ne h, h]
  moves := fun a => singleton_nonempty _
  commute := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    exact commute_lift (by simpa using h : i ≠ j) _ _
  adjacent := by
    rintro ⟨i, a⟩ x
    change (cartesian G).Adj x (update x i ((F i).step a (x i)))
    exact ⟨i, by rw [update_self]; exact (F i).adjacent _ _,
      fun j hj => (update_of_ne hj _ _).symm⟩
  all := by
    rintro x y ⟨i, hi, he⟩
    obtain ⟨a, ha⟩ := (F i).all _ _ hi
    refine ⟨⟨i, a⟩, ?_⟩
    change update x i ((F i).step a (x i)) = y
    funext j
    by_cases hj : j = i
    · subst j
      rw [update_self, ha]
    · rw [update_of_ne hj, he j hj]
  distinct := by
    rintro x ⟨i, a⟩ ⟨j, b⟩ he
    change update x i ((F i).step a (x i)) = update x j ((F j).step b (x j)) at he
    by_cases h : i = j
    · subst j
      have hab := (F i).distinct (x i) (update_injective x i he)
      subst b
      rfl
    · have h' := congrFun he i
      rw [update_self, update_of_ne h] at h'
      exact (((F i).adjacent a (x i)).ne h'.symm).elim

private theorem card_axis (d : Fin r → ℕ) : Fintype.card (Axis d) = ∑ i, d i := by
  simp only [Axis, Fintype.card_sigma, Fintype.card_fin]

private theorem count_axis (i : Fin r) (S : Finset (Axis d))
    (hs : ∀ a ∈ S, a.1 = i) : S.card ≤ d i := by
  let e : Fin (d i) → Axis d := fun a => ⟨i, a⟩
  have he : S ⊆ univ.image e := by
    rintro ⟨j, a⟩ ha
    have hj : j = i := hs _ ha
    subst j
    exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  exact (card_le_card he).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))

private theorem thin (F : ∀ i, Factor (G i) (d i)) (H : ℝ)
    (h : ∀ i, (d i : ℝ) ≤ H) : (moves F).Thin H := by
  intro Y hY
  obtain ⟨i, hi⟩ := hY
  refine ⟨i, hi, le_trans ?_ (h i)⟩
  apply Nat.cast_le.mpr
  apply count_axis
  intro a ha
  have hi' : i ∈ ({a.1} : Finset (Fin r)) := (mem_filter.mp ha).2.1
  exact (mem_singleton.mp hi').symm

private theorem room (F : ∀ i, Factor (G i) (d i))
    (h : ∀ i, 2 * 1701 * d i ≤ ∑ j, d j) : (moves F).Room 1701 := by
  intro t
  rw [card_axis]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (h t.1)
  apply count_axis
  intro a ha
  have hn : ¬ Disjoint ({t.1} : Finset (Fin r)) {a.1} := (mem_filter.mp ha).2
  exact (by simpa using hn : t.1 = a.1).symm

theorem exists_moves {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {G : ∀ i, SimpleGraph (X i)} {d : Fin r → ℕ}
    (hreg : ∀ i x, ((G i).neighborSet x).ncard = d i) :
    ∃ (A : Type) (instF : Fintype A) (instD : DecidableEq A) (M : Moves (cartesian G) A (Fin r)),
      Fintype.card A = ∑ i, d i ∧
      (∀ H : ℝ, (∀ i, (d i : ℝ) ≤ H) → M.Thin H) ∧
      ((∀ i, 2 * 1701 * d i ≤ ∑ j, d j) → M.Room 1701) := by
  let F : ∀ i, Factor (G i) (d i) := fun i => Classical.choice (factor (hreg i))
  exact ⟨Axis d, inferInstance, inferInstance, moves F, card_axis d, thin F, room F⟩

end

end PermutationDecompositions.ProductMoves
