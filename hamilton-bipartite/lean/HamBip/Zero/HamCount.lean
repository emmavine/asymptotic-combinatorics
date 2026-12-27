module

public import HamBip.Zero.Disc

/-!
# `HamCount`, from the count of the Hamiltonian pairs which contain no prescribed arc
-/

@[expose] public section

namespace HamBip.Zero

open Finset
open HamiltonDecompositions (acArcs mem_acArcs)
open scoped Classical

noncomputable section

/-- `K_{n,n}` has `n! (n - 1)!` ordered Hamiltonian pairs. -/
theorem hamCount : HamCount := by
  intro n hn
  obtain ⟨m1, m2⟩ := empty_mem hn
  obtain ⟨e, _, _⟩ := Nh_eq m1
  have z1 : k1 (∅ : Finset (Fin (n + n) × Fin (n + n))) = 0 := by unfold k1 E1; simp
  have z2 : k2 (∅ : Finset (Fin (n + n) × Fin (n + n))) = 0 := by unfold k2 E2; simp
  have h : Nh (∅ : Finset (Fin (n + n) × Fin (n + n))) = (hp n).card := by
    unfold Nh
    exact congrArg card (filter_true_of_mem fun q _ => ⟨fun _ _ h => absurd h (notMem_empty _), fun _ _ h => absurd h (notMem_empty _)⟩)
  rw [h, m2, z1, z2, Nat.sub_zero] at e
  have e : (hp n).card = n * (n - 1).factorial * (n - 1).factorial := by exact_mod_cast e
  rw [e, Nat.mul_factorial_pred (by omega)]

end

end HamBip.Zero
