module

public import MatchingPositivity.Main

/-!
# Checks of the definitions

Matching numbers of small graphs, a graph which violates graph positivity, and the fact that the class of graphs in the
theorems is nonempty for large `n`, so that the frequencies are not quotients by zero.
-/

@[expose] public section

open Finset Filter Topology

namespace MatchingPositivity

/-- `K_4` has 1, 6, 3 matchings with 0, 1, 2 edges. -/
example : matchingNumber (⊤ : SimpleGraph (Fin 4)) 0 = 1 ∧ matchingNumber (⊤ : SimpleGraph (Fin 4)) 1 = 6 ∧
    matchingNumber (⊤ : SimpleGraph (Fin 4)) 2 = 3 := by
  have h := fun i hi => matchingNumber_complete (V := Fin 4) i hi
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by simp); simp [kk] at this; exact_mod_cast this
  · have := h 1 (by simp); norm_num [kk, Nat.descFactorial] at this; exact_mod_cast this
  · have := h 2 (by simp); norm_num [kk, Nat.descFactorial, Nat.factorial] at this; exact_mod_cast this

/-- The complete graph is compared with itself: its ratio vanishes. -/
example (n : ℕ) : logRatio (⊤ : SimpleGraph (Fin (n + 1))) n = 0 := by
  funext i; simp [logRatio]

/-- The predicate is not always true: a graph without edges on two vertices fails. -/
example : ¬ GraphPositive (⊥ : SimpleGraph (Fin 2)) 0 := by
  intro h
  have h1 := h.1 1 (by simp)
  have h2 : matchingNumber (⊥ : SimpleGraph (Fin 2)) 1 = 0 := by
    rw [matchingNumber, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro M ⟨a, b, -⟩
    obtain ⟨e, rfl⟩ := card_eq_one.1 b
    have := a e (mem_singleton_self e)
    simp at this
  omega

/-- A configuration of degree two on two pairs of vertices: the four-cycle, with 1, 4, 2 matchings. -/
example : let π : Equiv.Perm (Pt 2 2) := Equiv.prodComm _ _
    (∀ u a a', a ≠ a' → (π (u, a)).1 ≠ (π (u, a')).1) ∧ mc π 0 = 1 ∧ mc π 1 = 4 ∧ mc π 2 = 2 := by
  decide +kernel

/-- The frequencies are not quotients by zero: the class of graphs is nonempty for large `n`. -/
theorem eventually_nonempty {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 0 < (connectedBipartiteRegular n d).ncard := by
  classical
  filter_upwards [most_connected hd] with n hn
  obtain ⟨h1, h2⟩ := hn
  have k := card_labels (n := n) (d := d) (by omega) (fun _ => True) (fun _ => True)
    fun _ _ => Iff.rfl
  have h3 : 0 < #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ True} := by
    have h1' : (0 : ℝ) < (biregular n d).ncard := by exact_mod_cast h1
    have : (0 : ℝ) < #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ True} := by
      linarith
    exact_mod_cast this
  have e : Fin n ⊕ Fin n ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp; ring)
  have h4 : 0 < Fintype.card (Fin n ⊕ Fin n ≃ Fin (2 * n)) := Fintype.card_pos_iff.2 ⟨e⟩
  have h5 := Nat.mul_pos h3 h4
  have h7 := lt_of_lt_of_eq (show 0 < _ by convert h5) k.symm
  have h6 := pos_of_mul_pos_left h7 (Nat.zero_le _)
  have s2 : (connectedBipartiteRegular n d).ncard =
      #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ True} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [s2]; convert h6

end MatchingPositivity
