module

public import BlockLaws.JointResidues.Binary
public import BlockLaws.JointResidues.Counting

@[expose] public section

namespace BlockLaws.JointResidues

open Finset Filter
open scoped Topology

variable {n D i j k : ℕ}

noncomputable section


open Boxes

variable {s : Sizes i} {t : Sizes j} {u : Sizes k}

/-- Each compatible outcome is counted ℓ b times because the dummy
coordinate in the sum is overwritten by r. -/
theorem sum_grid (Q : Square n) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (ℓ : Block 1 i j k → ℕ) (hl : ∀ c, 0 < ℓ c) (b : Block 1 i j k) (r : ℤ) :
    (∑ a : (c : Block 1 i j k) → Fin (ℓ c), residue Q s t u ℓ (replaceAt ℓ b r a)) =
    (ℓ b : ℝ) * draw n s t u
      (fun X Y Z => r ≡ free (incidence Q) X Y Z b [ZMOD (ℓ b:ℤ)]) := by
  classical
  unfold residue
  simp_rw [Comparison.draw_eq]
  unfold mass
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  let x := free (incidence Q) w.1 w.2.1 w.2.2
  have hh := congrArg (fun t' => t' * Comparison.likelihood n s t u w)
    (finite_grid ℓ hl b r x)
  simp only [x,sum_mul,ite_mul,one_mul,zero_mul] at hh
  simp only [mul_ite,mul_zero]
  convert hh using 1
  · apply sum_congr rfl
    intro a _
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem marginal_bound (Q : Square n) (hs : (∑ c, s c) = n)
    (ht : (∑ c, t c) = n) (hu : (∑ c, u c) = n)
    (ℓ : Block 1 i j k → ℕ) (hl : ∀ c, 0 < ℓ c) (ε : ℝ)
    (hb : ∀ a, |(volume ℓ : ℝ) * residue Q s t u ℓ a - 1| ≤ ε)
    (b : Block 1 i j k) (r : ℤ) :
    |(ℓ b : ℝ) * Residues.residue Q (binary n b.1.2.1 s) (binary n b.1.2.2 t)
      (binary n b.2 u) (ℓ b) r - 1| ≤ ε := by
  rw [← marginal _ _ _ _ hs ht hu, ← sum_grid _ _ _ _ _ hl]
  let R := (c : Block 1 i j k) → Fin (ℓ c)
  have hc : Fintype.card R = volume ℓ := by simp [R,Fintype.card_pi,volume]
  have hv : 0 < (volume ℓ:ℝ) := by
    exact_mod_cast prod_pos fun c _ => hl c
  apply le_of_mul_le_mul_left _ hv
  let d (a : R) := (volume ℓ:ℝ) * residue Q s t u ℓ (replaceAt ℓ b r a) - 1
  have hu' := (abs_sum_le_sum_abs d univ).trans
    (sum_le_sum (s:=univ) (fun a _ => hb (replaceAt ℓ b r a)))
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv]
  simp only [d,sum_sub_distrib,sum_const,card_univ,hc,nsmul_eq_mul,mul_one,← mul_sum] at hu'
  rw [mul_sub,mul_one]
  exact hu'

end
end BlockLaws.JointResidues
