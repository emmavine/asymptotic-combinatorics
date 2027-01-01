module

public import SpectralFactors.Transfer.Distance

@[expose] public section

/-! The effect of changing one edge label. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

/-- Position u contributes one at row i if and only if u = i. -/
def unitAt (u i : I) : ℕ := if i = u then 1 else 0

@[simp] lemma unit_self (i : I) : unitAt i i = 1 := if_pos rfl
lemma unit_off (h : i ≠ s) : unitAt s i = 0 := if_neg h

def change (Q : I → Edges V) (s t : I) (e : Finset V) (i : I) :=
  if i = s then (Q i).erase e else if i = t then insert e (Q i) else Q i

lemma away (Q : I → Edges V) (s t : I) (e : Finset V) (i : I)
    (a : Finset V) (ha : a ≠ e) : a ∈ change Q s t e i ↔ a ∈ Q i := by
  unfold change
  split_ifs <;> simp [ha]

lemma off (Q : I → Edges V) (e : Finset V) (hs : i ≠ s) (ht : i ≠ t) :
    change Q s t e i = Q i := by simp [change,hs,ht]

lemma at_edge (hv : Valid G E Q) (hst : s ≠ t) (he : e ∈ Q s) (i : I) :
    e ∈ change Q s t e i ↔ i = t := by
  by_cases h : i = s
  · subst i; simp [change,hst]
  by_cases h' : i = t
  · simp [change,h,h',hst.symm]
  have hn : e ∉ Q i := fun hi => h (hv.unique _ _ _ hi he)
  simp [change,h,h',hn]

lemma valid_change (hv : Valid G E Q) (hst : s ≠ t) (he : e ∈ Q s) (ha : e ∈ E t) :
    Valid G E (change Q s t e) := by
  constructor
  · intro i f hf
    by_cases h : f = e
    · exact h ▸ hv.sub _ he
    · exact hv.sub i ((away Q s t e i f h).mp hf)
  · intro i f hf
    by_cases h : f = e
    · subst f
      rwa [(at_edge hv hst he i).mp hf]
    · exact hv.allowed i ((away Q s t e i f h).mp hf)
  · intro f hf
    by_cases h : f = e
    · subst f
      exact ⟨t,(at_edge hv hst he t).mpr rfl⟩
    obtain ⟨i,hi⟩ := hv.cover f hf
    exact ⟨i,(away Q s t e i f h).mpr hi⟩
  · intro i j f hi hj
    by_cases h : f = e
    · subst f
      exact ((at_edge hv hst he i).mp hi).trans ((at_edge hv hst he j).mp hj).symm
    exact hv.unique _ _ _ ((away Q s t e i f h).mp hi) ((away Q s t e j f h).mp hj)

lemma size_change (hv : Valid G E Q) (hst : s ≠ t) (he : e ∈ Q s) (i : I) :
    (change Q s t e i).card + unitAt s i = (Q i).card + unitAt t i := by
  by_cases h : i = s
  · subst i; simpa [change,unitAt,hst] using card_erase_add_one he
  by_cases h' : i = t
  · subst i
    have hn : e ∉ Q t := fun ht => hst (hv.unique _ _ _ he ht)
    simp [change,unitAt,hst.symm,hn]
  simp [change,unitAt,h,h']

lemma change_cost (C Q : I → Edges V) (s t : I) (e : Finset V) (i : I) :
    (gap (C i) (change Q s t e i)).card ≤
      (gap (C i) (Q i)).card + unitAt s i + unitAt t i := by
  have hh := (card_le_card (gap_one (G:=C i) (away Q s t e i))).trans (card_insert_le _ _)
  by_cases hs : i = s
  · subst i; rw [unit_self]
    omega
  by_cases ht : i = t
  · subst i; rw [unit_self]
    omega
  rw [off Q e hs ht]
  omega

lemma change_local (hc : Close C Q m K) (hk : 2 ≤ K)
    (hs : ∀ x ∈ e, x ∉ full (gap (C s) (Q s)) K)
    (ht : ∀ x ∈ e, x ∉ full (gap (C t) (Q t)) K) (i : I) (x : V) :
    (deg (gap (C i) (change Q s t e i)) x : ℝ) ≤ K := by
  have hu := deg_mono (gap_one (G:=C i) (away Q s t e i)) x
  by_cases hi : i = s
  · subst i
    exact (Nat.cast_le.mpr hu).trans (safe_insert (hc s).2 hk hs x)
  by_cases hj : i = t
  · subst i
    exact (Nat.cast_le.mpr hu).trans (safe_insert (hc t).2 hk ht x)
  rw [off Q e hi hj]
  exact (hc i).2 x

end Transfer

end

end SpectralFactors
