module

public import PermutationDecompositions.Permutations.Cover
public import PermutationDecompositions.Scale.Conclusion
public import PermutationDecompositions.CayleyEnergy.Conclusion

@[expose] public section

/-! The small-support theorem. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equiv

namespace Permutations

variable {s n : ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    {ι : Γ →* Equiv.Perm (Fin n)} {T : Finset Γ} (h : Sparse s ι T)

theorem loss (P n : ℕ) (hn : 3 ≤ n) :
    (2 * (n:ℝ)^P + 1)^2 ≤ (n:ℝ)^(4*P+4) := by
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hp := one_le_pow₀ (n := P) hn1
  have h : 2 * (n:ℝ)^P + 1 ≤ (n:ℝ)^(P+1) := by
    rw [pow_succ]
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hn1 (by omega)

include h in
theorem growth (hn : 3 ≤ n) : Scale.Growth (2*s+5) n (Fintype.card Γ) T.card
    ((2 * (n:ℝ)^(2*s+5) + 1)^2) := by
  obtain ⟨hl,hu⟩ := order_range h hn
  have hd := degree_bound h (show 0 < n by omega)
  refine ⟨by have := factorial_lower n; omega,?_,?_,?_,loss _ _ hn⟩
  · have hh : n ≤ n^(2*s+5) := Nat.le_self_pow (by omega) _
    exact (hu.trans (Nat.factorial_le_pow n)).trans (Nat.pow_le_pow_left hh _)
  · exact (cover h hn).trans (Nat.mul_le_mul_right _ (by omega))
  exact hd.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem small (reduce : Reduction) : SmallSupports := by
  intro s hs ε hε
  let η := 1/((↑(2*s):ℝ)+1)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1 := by unfold η; rw [div_le_iff₀ (by positivity)]; simp
  obtain ⟨k,hk⟩ := Scale.apply_reduction reduce (by omega : 2 ≤ 2*s+5) he he' hε
  refine ⟨max k (s+5),?_⟩
  intro n hn Γ _ _ _ ι T h
  have hn3 : 3 ≤ n := by omega
  have ht : 0 < T.card := by
    have hc := cover h hn3
    by_contra! h0
    rw [show T.card = 0 by omega,mul_zero] at hc
    omega
  have : Nonempty ↥T := (card_pos.mp ht).to_subtype
  have hg := growth h hn3
  have hc := CayleyEnergy.bound hs (show s+5 ≤ n by omega) h
  have hr := hk n (by omega) (scheme h) (L := (2 * (n:ℝ)^(2*s+5)+1)^2)
  rw [Fintype.card_coe] at hr
  exact hr hg (fun _ => room h hs) (thin h (by omega) (by omega) ht) hc

end Permutations

end

end PermutationDecompositions
