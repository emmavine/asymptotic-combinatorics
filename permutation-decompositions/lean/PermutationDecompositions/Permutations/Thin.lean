module

public import PermutationDecompositions.Permutations.Counting

@[expose] public section

/-! Incidence estimates imply a power saving uniform over all alphabets. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equiv

namespace Permutations

variable {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (h : Sparse s ι T)

/-- We trade the minimum of the two incidence bounds for a power saving. -/
theorem interpolate {P D m k c : ℕ} (hP : 1 ≤ P) (hD : 0 < D)
    (h1 : c ≤ m^k) (h2 : m*c ≤ P*D) :
    (c:ℝ) ≤ P * (D:ℝ)^(1-1/((k:ℝ)+1)) := by
  let η := 1/((k:ℝ)+1)
  have he : η * (k:ℝ) = 1 - η := by
    unfold η
    field_simp
    ring
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  change _ ≤ P * (D:ℝ)^(1-η)
  rcases le_total (m:ℝ) ((D:ℝ)^η) with h|h
  · have hc : (c:ℝ) ≤ (m:ℝ)^k := by exact_mod_cast h1
    refine hc.trans ((pow_le_pow_left₀ (by positivity) h k).trans ?_)
    rw [← Real.rpow_mul_natCast hd.le, he]
    exact le_mul_of_one_le_left (by positivity) hp
  have hh : (m:ℝ)*c ≤ (P:ℝ)*D := by exact_mod_cast h2
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hd η)
  refine ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg c)).trans hh).trans ?_
  rw [mul_left_comm ((D:ℝ)^η) (P : ℝ), ← Real.rpow_add hd, show η + (1-η) = 1 by ring, Real.rpow_one]

theorem thin {P : ℕ} (hp : 1 ≤ P) (hsp : s ≤ P) (ht : 0 < T.card) :
    (scheme h).Thin (P * (T.card : ℝ)^(1-1/((↑(2*s):ℝ)+1))) := by
  intro X hx
  obtain ⟨i,hi,h1,h2⟩ := min_incidence h X hx
  exact ⟨i,hi,interpolate hp ht h1 (h2.trans (Nat.mul_le_mul_right _ hsp))⟩

end Permutations

end

end PermutationDecompositions
