module

public import SpectralFactors.Transfer.Balance

@[expose] public section

/-! Each net transfer pays for its detour and decreases the potential. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

def Ready (C Q : I → Edges V) (q : I → ℤ) (σ : Equiv.Perm I) (m K : ℝ) : Prop :=
  ∀ i, ((gap (C i) (Q i)).card : ℝ) + plan Q q σ i ≤ m ∧
    ∀ x, (deg (gap (C i) (Q i)) x : ℝ) ≤ K

variable {Q' : I → Edges V} {σ : Equiv.Perm I}

lemma Ready.close (h : Ready C Q q σ m K) : Close C Q m K := by
  intro i
  exact ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h i).1,(h i).2⟩

lemma Ready.paid (h : Ready C Q q σ m K)
    (hs : q s < ((Q s).card : ℤ)) (ht : ((Q t).card : ℤ) < q t) (i : I) :
    ((gap (C i) (Q i)).card : ℝ) + budget σ s t i ≤ m :=
  (add_le_add le_rfl (Nat.cast_le.mpr (plan_ge σ hs ht i))).trans (h i).1

lemma net_debt (h : Move G C E Q Q' K s t (budget σ s t))
    (hs : q s < ((Q s).card : ℤ)) (ht : ((Q t).card : ℤ) < q t) (i : I) :
    debt Q' q i + bill s t i = debt Q q i := by
  have hn := h.net i
  have hst : s ≠ t := fun he => hs.not_ge (he.symm ▸ ht.le)
  unfold debt bill
  by_cases hi : i = s
  · subst i
    rw [unit_self,unit_off hst] at hn ⊢
    omega
  by_cases hi' : i = t
  · subst i
    rw [unit_self,unit_off hst.symm] at hn ⊢
    omega
  rw [unit_off hi,unit_off hi'] at hn ⊢
  omega

lemma progress (h : Move G C E Q Q' K s t (budget σ s t))
    (hs : q s < ((Q s).card : ℤ)) (ht : ((Q t).card : ℤ) < q t) :
    distance Q' q < distance Q q := by
  have hh := congrArg (fun f : I → ℕ => ∑ i, f i) (funext (net_debt h hs ht))
  change (∑ i, (debt Q' q i + bill s t i)) = distance Q q at hh
  rw [sum_add_distrib,count_bill] at hh
  unfold distance at *
  omega

lemma pay (h : Move G C E Q Q' K s t (budget σ s t))
    (hs : q s < ((Q s).card : ℤ)) (ht : ((Q t).card : ℤ) < q t)
    (hc : Ready C Q q σ m K) : Ready C Q' q σ m K := by
  intro i
  refine ⟨?_,h.limit i⟩
  apply le_trans _ (hc i).1
  have hh := net_debt h hs ht i
  have hk := net_debt h hs ht (σ.symm i)
  have he := h.spent i
  unfold budget at he
  unfold plan
  rw [← Nat.cast_add,← Nat.cast_add]
  exact Nat.cast_le.mpr (by omega)

end Transfer

end

end SpectralFactors
