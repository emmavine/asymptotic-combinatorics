module

public import PermutationDecompositions.Words.Cycles

@[expose] public section

/-! A polynomial word-length bound for the generating sets of small support. -/

namespace PermutationDecompositions.Words

open Equiv Equiv.Perm Finset

variable {s n : ℕ} {Γ : Type} [Group Γ]
variable {ι : Γ →* Perm (Fin n)} {T : Finset Γ}

private theorem odd_generator (h : Sparse s ι T) {g : Γ} (hg : sign (ι g) = -1) :
    ∃ t ∈ T, sign (ι t) = -1 := by
  by_contra! hnone
  have he : sign (ι g) = 1 := by
    refine generated_induction h (P := fun x => sign (ι x) = 1) (by simp) ?_ g
    intro t ht x hx
    have ht' := (Int.units_eq_one_or (sign (ι t))).resolve_right (hnone t ht)
    rw [map_mul, map_mul, ht', hx, one_mul]
  exact (by decide : (1 : ℤˣ) ≠ -1) (he.symm.trans hg)

theorem linear_bound (hn : s+5 ≤ n) (h : Sparse s ι T) (g : Γ) :
    HasWord ι T (ι g) (n * (4 * n^(2*s) + 2) + 1) := by
  by_cases ht : T.Nonempty
  · have even (p : Perm (Fin n)) (hp : sign p = 1) :
        HasWord ι T p (n * (4 * n^(2*s) + 2)) :=
      even_word (three hn h ht) p hp n (by simpa only [Fintype.card_fin] using p.support.card_le_univ)
    rcases Int.units_eq_one_or (sign (ι g)) with hg | hg
    · exact (even _ hg).mono (Nat.le_succ _)
    obtain ⟨t, hmem, hodd⟩ := odd_generator h hg
    have he : sign (ι g * ι t) = 1 := by
      rw [map_mul, hg, hodd, Int.units_mul_self]
    have hw := (even _ he).mul (HasWord.generator (h.inverse _ hmem))
    rwa [map_inv, mul_inv_cancel_right] at hw
  · have hg : g = 1 :=
      generated_induction h (P := fun x => x = 1) rfl
        (fun t hmem _ _ => (ht ⟨t, hmem⟩).elim) g
    rw [hg, map_one]
    exact HasWord.one

private theorem length_le (hs : 2 ≤ s) (hn : s+5 ≤ n) :
    n * (4 * n^(2*s) + 2) + 1 ≤ n^(2*s+5) := by
  have hn' : 1 ≤ n := by omega
  have hq : 1 ≤ n^(2*s) := one_le_pow₀ hn'
  have h5 : 7*n ≤ n^5 := by
    calc
      _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
      _ = n^2 := (sq _).symm
      _ ≤ n^5 := Nat.pow_le_pow_right hn' (by decide)
  calc
    _ ≤ n * (4 * n^(2*s) + 2) + n := Nat.add_le_add_left hn' _
    _ = n * (4 * n^(2*s) + 3) := by ring
    _ ≤ n * (7 * n^(2*s)) := Nat.mul_le_mul_left _ (by omega)
    _ = n^(2*s) * (7*n) := by ring
    _ ≤ n^(2*s) * n^5 := Nat.mul_le_mul_left _ h5
    _ = _ := (pow_add _ _ _).symm

theorem bound {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (hs : 2 ≤ s) (hn : s+5 ≤ n)
    (h : Sparse s ι T) (g : Γ) :
    ∃ l : List Γ, (∀ t ∈ l, t ∈ T) ∧ l.prod = g ∧ l.length ≤ n^(2*s+5) := by
  obtain ⟨l, hl, he, hk⟩ := linear_bound hn h g
  exact ⟨l, hl, h.faithful he, hk.trans (length_le hs hn)⟩

end PermutationDecompositions.Words
