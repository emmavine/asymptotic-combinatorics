module

public import PermutationDecompositions.Statement

@[expose] public section

/-! Words in a generating set, evaluated in a permutation representation. -/

namespace PermutationDecompositions.Words

open Equiv

variable {s n k m : ℕ} {Γ : Type} [Group Γ]
variable {ι : Γ →* Perm (Fin n)} {T : Finset Γ} {p q : Perm (Fin n)}

def HasWord (ι : Γ →* Perm (Fin n)) (T : Finset Γ) (p : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ l : List Γ, (∀ t ∈ l, t ∈ T) ∧ ι l.prod = p ∧ l.length ≤ k

namespace HasWord

theorem mono (hp : HasWord ι T p k) (h : k ≤ m) : HasWord ι T p m := by
  obtain ⟨l, hl, he, hk⟩ := hp
  exact ⟨l, hl, he, hk.trans h⟩

theorem one : HasWord ι T 1 k :=
  ⟨[], by simp, by simp, Nat.zero_le _⟩

theorem generator {t : Γ} (ht : t ∈ T) : HasWord ι T (ι t) 1 :=
  ⟨[t], by simpa using ht, by simp, le_rfl⟩

theorem mul (hp : HasWord ι T p k) (hq : HasWord ι T q m) :
    HasWord ι T (p * q) (k + m) := by
  obtain ⟨l, hl, rfl, hk⟩ := hp
  obtain ⟨r, hr, rfl, hm⟩ := hq
  refine ⟨l ++ r, fun t ht => ?_, by simp, ?_⟩
  · exact (List.mem_append.mp ht).elim (hl _) (hr _)
  · rw [List.length_append]
    exact Nat.add_le_add hk hm

theorem conjugate (hp : HasWord ι T p k) (h : Sparse s ι T) {t : Γ} (ht : t ∈ T) :
    HasWord ι T (ι t * p * (ι t)⁻¹) (k + 2) := by
  have hi : HasWord ι T (ι t)⁻¹ 1 := by
    rw [← map_inv]
    exact generator (h.inverse _ ht)
  exact (((generator ht).mul hp).mul hi).mono (by omega)

end HasWord

/-- Left induction on the symmetric generating set. -/
theorem generated_induction (h : Sparse s ι T) {P : Γ → Prop} (one : P 1)
    (step : ∀ t ∈ T, ∀ x, P x → P (t * x)) (g : Γ) : P g := by
  have hg : g ∈ Subgroup.closure (↑T : Set Γ) := by rw [h.generates]; trivial
  exact Subgroup.closure_induction_left (p := fun x _ => P x) one
    (fun t ht x _ ih => step t ht x ih)
    (fun t ht x _ ih => step t⁻¹ (h.inverse _ ht) x ih) hg

end PermutationDecompositions.Words
