module

public import SpectralFactors.Transfer.Change

@[expose] public section

/-! An eligible edge incident to no excluded vertex. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

lemma full_limit (h : Supply G C E m K D) (hv : Valid G E Q) (hc : Close C Q m K) (i : I) :
    ((full (gap (C i) (Q i)) K).card : ℝ) ≤ 4*m/K :=
  full_size (h.simple.sub (gap_sub (h.initial.sub i) (hv.sub i))) (hc i).1 h.cap

lemma union_bound {X : Type} [DecidableEq X] (A B : Finset X) :
    ((A ∪ B).card : ℝ) ≤ A.card + (B.card : ℝ) := by exact_mod_cast card_union_le A B

theorem room (h : Supply G C E m K D) (hv : Valid G E Q) (hc : Close C Q m K)
    (hr : Rich C E m K D s t) :
    ∃ e ∈ Q s, e ∈ E t ∧ (∀ x ∈ e, x ∉ full (gap (C s) (Q s)) K) ∧
      (∀ x ∈ e, x ∉ full (gap (C t) (Q t)) K) := by
  let T (i : I) := full (gap (C i) (Q i)) K
  let U := T s ∪ T t
  let W := U.biUnion (starAt (C s))
  have hs : ((T s).card : ℝ) ≤ 4*m/K := full_limit h hv hc s
  have ht : ((T t).card : ℝ) ≤ 4*m/K := full_limit h hv hc t
  have hu : (U.card : ℝ) ≤ 8*m/K := by
    refine (union_bound _ _).trans ((add_le_add hs ht).trans_eq ?_)
    ring
  have hw : (W.card : ℝ) ≤ (8*m/K)*D :=
    (affected (C s) U (h.degree s)).trans (mul_le_mul_of_nonneg_right hu h.pos)
  have hn := (union_bound (gap (C s) (Q s)) W).trans (add_le_add (hc s).1 hw)
  have hf : ¬ C s ∩ E t ⊆ gap (C s) (Q s) ∪ W :=
    fun hsub => hr.2.not_ge ((Nat.cast_le.mpr (card_le_card hsub)).trans hn)
  obtain ⟨e,he,hne⟩ := Finset.not_subset.mp hf
  obtain ⟨hs,ht⟩ := mem_inter.mp he
  have hq : e ∈ Q s := by
    by_contra hm
    exact hne (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hs,hm⟩)))
  have ha : ∀ x ∈ e, x ∉ U := fun x hx hu =>
    hne (mem_union_right _ (mem_biUnion.mpr ⟨x,hu,mem_star.mpr ⟨hs,hx⟩⟩))
  exact ⟨e,hq,ht,fun x hx hh => ha x hx (mem_union_left _ hh),
    fun x hx hh => ha x hx (mem_union_right _ hh)⟩

end Transfer

end

end SpectralFactors
