module

public import BlockLaws.JointResidues.Statement
public import BlockLaws.Comparison.Outcome

@[expose] public section

namespace BlockLaws.JointResidues

open Finset Filter
open scoped Topology

variable {n D i j k : ℕ}

noncomputable section


variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem finite_mod (q : ℕ) (hq : 0 < q) (x : ℤ) :
    ∑ t : Fin q, (if (t.val:ℤ) ≡ x [ZMOD (q:ℤ)] then (1:ℝ) else 0) = 1 := by
  have hh : 0 < (q:ℤ) := by exact_mod_cast hq
  have hl := Int.emod_nonneg x hh.ne'
  have hu := Int.emod_lt_of_pos x hh
  let v : Fin q := ⟨(x % q).toNat,by omega⟩
  have he (t : Fin q) : (t.val:ℤ) ≡ x [ZMOD (q:ℤ)] ↔ t = v := by
    unfold Int.ModEq
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast t.isLt)]
    rw [Fin.ext_iff]
    dsimp [v]
    omega
  simp only [he]
  simp

def replaceAt (ℓ : ι → ℕ) (b : ι) (r : ℤ) (a : ∀ c, Fin (ℓ c)) (d : ι) : ℤ :=
  if d = b then r else (a d).val

theorem finite_grid (ℓ : ι → ℕ) (hl : ∀ c, 0 < ℓ c) (b : ι) (r : ℤ)
    (x : ι → ℤ) :
    (∑ a : (c : ι) → Fin (ℓ c),
      if ∀ d, replaceAt ℓ b r a d ≡ x d [ZMOD (ℓ d:ℤ)] then (1:ℝ) else 0) =
    if r ≡ x b [ZMOD (ℓ b:ℤ)] then (ℓ b:ℝ) else 0 := by
  classical
  let f (c : ι) (v : Fin (ℓ c)) : ℝ :=
    if (if c = b then r else (v.val:ℤ)) ≡ x c [ZMOD (ℓ c:ℤ)] then 1 else 0
  have hw (c : ι) : ∑ v, f c v =
      if c = b then (if r ≡ x b [ZMOD (ℓ b:ℤ)] then (ℓ b:ℝ) else 0) else 1 := by
    by_cases hc : c = b
    · subst c
      by_cases hr : r ≡ x b [ZMOD (ℓ b:ℤ)] <;> simp [f,hr]
    · simp only [f, if_neg hc]
      exact finite_mod _ (hl c) (x c)
  have he (a : (c : ι) → Fin (ℓ c)) :
      (if ∀ d, replaceAt ℓ b r a d ≡ x d [ZMOD (ℓ d:ℤ)] then (1:ℝ) else 0) =
        ∏ c, f c (a c) := by
    split
    next ht =>
      exact (prod_eq_one fun c _ => if_pos (ht c)).symm
    next ht =>
      obtain ⟨d,hd⟩ := not_forall.mp ht
      exact (prod_eq_zero (mem_univ d) (show f d (a d) = 0 from if_neg hd)).symm
  simp_rw [he]
  rw [← Fintype.prod_sum]
  simp only [hw,prod_ite_eq',mem_univ,if_true]

end
end BlockLaws.JointResidues
