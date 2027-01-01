module

public import SpectralFactors.Transfer.Progress

@[expose] public section

/-! Exact integral quotas and bounded changes at each vertex. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

lemma finish {σ : Equiv.Perm I} (h : Supply G C E m K D)
    (hr : Routes C E m K D σ) (ht : ∑ i, q i = (G.card : ℤ))
    (hv : Valid G E Q) (hc : Ready C Q q σ m K) :
    ∃ Z, Valid G E Z ∧ (∀ i, ((Z i).card : ℤ) = q i) ∧ Close C Z m K := by
  induction hn : distance Q q using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    by_cases hdone : ∀ i, ((Q i).card : ℤ) = q i
    · exact ⟨Q,hv,hdone,hc.close⟩
    obtain ⟨s,t,hs,hj⟩ := exists_pair hv ht hdone
    have hst : s ≠ t := fun he => hs.not_ge (he.symm ▸ hj.le)
    obtain ⟨Q',h'⟩ := path h hr hv hc.close hst (hc.paid hs hj)
    exact ih _ ((progress h' hs hj).trans_eq hn) h'.valid (pay h' hs hj hc) rfl

lemma start {σ : Equiv.Perm I} (h : Supply G C E m K D)
    (hq : ∀ i, 3 * |(q i : ℝ) - (C i).card| ≤ m) : Ready C C q σ m K := by
  have hc (i : I) : 3 * (debt C q i : ℝ) ≤ m := by
    simpa [debt,Nat.cast_natAbs,Int.cast_abs] using hq i
  intro i
  rw [gap_self]
  constructor
  · simp only [plan,card_empty,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hc i,hc (σ.symm i)]
  · intro x
    simp only [deg,starAt,filter_empty,card_empty,Nat.cast_zero]
    linarith [h.cap]

theorem exact_quota : Exact := by
  intro V I _ _ G C E q m K D σ h hr ht hq
  exact finish h hr ht h.initial (start h hq)

theorem direct_quota (h : Supply G C E m K D)
    (hr : ∀ i j, i ≠ j → Rich C E m K D i j)
    (ht : (∑ i, q i) = (G.card : ℤ)) (hq : ∀ i, 3 * |(q i : ℝ) - (C i).card| ≤ m) :
    ∃ Q, Valid G E Q ∧ (∀ i, ((Q i).card : ℤ) = q i) ∧ Close C Q m K :=
  exact_quota (Equiv.refl _) h (fun i j hne => .inl (hr i j hne)) ht hq

end Transfer

end

end SpectralFactors
