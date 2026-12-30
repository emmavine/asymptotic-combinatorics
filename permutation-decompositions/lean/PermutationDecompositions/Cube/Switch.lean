module

public import PermutationDecompositions.Cube.Choices

@[expose] public section

/-! Counting tuples by replacing one axis. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

/-- Replacing one coordinate in a compatible tuple. -/
theorem rewrite_mem {f : Fin b → A} (hf : f ∈ pool M b) (j : Fin b)
    {t : A} (ht : t ∈ options M f (univ.erase j)) :
    Function.update f j t ∈ pool M b := by
  have hh : Compatible M f (univ.erase j) :=
    fun i _ k _ hik => (mem_pool M).mp hf i k hik
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [insert_erase (mem_univ j)] using write M (notMem_erase j _) hh ht

/-- If the other axes uniquely determine the last one on an event,
the event contains at most a fraction 2/D of all tuples. -/
theorem rare (hr : M.Room b) (j : Fin b) (S : Finset (Fin b → A)) (hs : S ⊆ pool M b)
    (hu : ∀ f ∈ S, ∀ g ∈ S, (∀ i, i ≠ j → f i = g i) → f = g) :
    S.card * Fintype.card A ≤ 2 * (pool M b).card := by
  let choices (f : Fin b → A) := options M f (univ.erase j)
  let r : (Σ _ : Fin b → A, A) → (Fin b → A) := fun z => Function.update z.1 j z.2
  have hcard : (S.sigma choices).card ≤ (pool M b).card := by
    refine card_le_card_of_injOn r ?_ ?_
    · rintro ⟨f,t⟩ hft
      obtain ⟨hf,ht⟩ := mem_sigma.mp hft
      exact rewrite_mem M (hs hf) j ht
    · rintro ⟨f,t⟩ hft ⟨g,u⟩ hgu he
      change Function.update f j t = Function.update g j u at he
      have hf := (mem_sigma.mp hft).1
      have hg := (mem_sigma.mp hgu).1
      have hfg := hu f hf g hg (fun i hi => by
        simpa only [Function.update_of_ne hi] using congrFun he i)
      have htu : t = u := by simpa using congrFun he j
      rw [hfg,htu]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hcard)
  rw [card_sigma, mul_sum, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun f _ => many M hr f _

end Cube

end

end PermutationDecompositions
