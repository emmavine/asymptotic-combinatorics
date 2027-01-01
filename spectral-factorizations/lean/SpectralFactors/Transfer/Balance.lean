module

public import SpectralFactors.Transfer.Paths

@[expose] public section

/-! An integral potential for the remaining size imbalances. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

def debt (Q : I → Edges V) (q : I → ℤ) (i : I) := (q i - (Q i).card).natAbs

def distance (Q : I → Edges V) (q : I → ℤ) := ∑ i, debt Q q i

def plan (Q : I → Edges V) (q : I → ℤ) (σ : Equiv.Perm I) (i : I) :=
  debt Q q i + 2 * debt Q q (σ.symm i)

lemma exists_pair (hv : Valid G E Q) (ht : ∑ i, q i = (G.card : ℤ))
    (hf : ¬∀ i, ((Q i).card : ℤ) = q i) :
    ∃ s t, q s < ((Q s).card : ℤ) ∧ ((Q t).card : ℤ) < q t := by
  have he : (∑ i, ((Q i).card : ℤ)) = ∑ i, q i := by
    rw [← Nat.cast_sum,hv.size,ht]
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have hs : ∃ s, q s < ((Q s).card : ℤ) := by
    by_contra! h
    exact (sum_lt_sum (s:=univ) (fun j _ => h j)
      ⟨i,mem_univ _,lt_of_le_of_ne (h i) hi⟩).ne he
  have hj : ∃ t, ((Q t).card : ℤ) < q t := by
    by_contra! h
    exact (sum_lt_sum (s:=univ) (fun j _ => h j)
      ⟨i,mem_univ _,lt_of_le_of_ne (h i) (Ne.symm hi)⟩).ne he.symm
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := hj
  exact ⟨s,t,hs,ht⟩

lemma debt_ge (hs : q s < ((Q s).card : ℤ)) (ht : ((Q t).card : ℤ) < q t) (i : I) :
    bill s t i ≤ debt Q q i := by
  have hst : s ≠ t := fun he => hs.not_ge (he.symm ▸ ht.le)
  unfold bill unitAt debt
  split_ifs with h h' h'
  · exact (hst (h.symm.trans h')).elim
  · subst i; omega
  · subst i; omega
  · omega

lemma plan_ge (σ : Equiv.Perm I) (hs : q s < ((Q s).card : ℤ))
    (ht : ((Q t).card : ℤ) < q t) (i : I) :
    budget σ s t i ≤ plan Q q σ i :=
  Nat.add_le_add (debt_ge hs ht _) (Nat.mul_le_mul_left _ (debt_ge hs ht _))

lemma count_bill (s t : I) : ∑ i, bill s t i = 2 := by
  simp [bill,unitAt,sum_add_distrib]

end Transfer

end

end SpectralFactors
