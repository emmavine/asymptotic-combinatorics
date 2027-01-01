module

public import SpectralFactors.Graph.Incidences

@[expose] public section

/-! Integer quotas with a local bound on changes. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Transfer

variable {V I : Type} [Fintype V] [Fintype I] {G H : Edges V} {e : Finset V}
variable {C Q E : I → Edges V} {q : I → ℤ} {s t i : I} {m K D : ℝ}

/-- A partition of an edge set into eligible parts. -/
structure Valid (G : Edges V) (E Q : I → Edges V) : Prop where
  sub : ∀ i, Q i ⊆ G
  allowed : ∀ i, Q i ⊆ E i
  cover : ∀ e ∈ G, ∃ i, e ∈ Q i
  unique : ∀ i j e, e ∈ Q i → e ∈ Q j → i = j

/-- Edges whose membership changed. -/
def gap (G H : Edges V) := (G \ H) ∪ (H \ G)

def Close (C Q : I → Edges V) (m K : ℝ) : Prop :=
  ∀ i, ((gap (C i) (Q i)).card : ℝ) ≤ m ∧ ∀ x, (deg (gap (C i) (Q i)) x : ℝ) ≤ K

def Rich (C E : I → Edges V) (m K D : ℝ) (s t : I) : Prop :=
  s ≠ t ∧ m + (8*m/K)*D < ((C s ∩ E t).card : ℝ)

structure Supply (G : Edges V) (C E : I → Edges V) (m K D : ℝ) : Prop where
  simple : Simple G
  initial : Valid G E C
  degree : ∀ i x, (deg (C i) x : ℝ) ≤ D
  nonneg : 0 ≤ m
  cap : 2 ≤ K
  pos : 0 ≤ D

def Routes (C E : I → Edges V) (m K D : ℝ) (σ : Equiv.Perm I) : Prop :=
  ∀ s t, s ≠ t → Rich C E m K D s t ∨
    (Rich C E m K D s (σ s) ∧ Rich C E m K D (σ s) t)

/-- Integer transfers from a partition with many available transitions. -/
def Exact : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {C E : I → Edges V}
    {q : I → ℤ} {m K D : ℝ} (σ : Equiv.Perm I),
    Supply G C E m K D → Routes C E m K D σ →
    (∑ i, q i) = (G.card : ℤ) →
    (∀ i, 3 * |(q i : ℝ) - (C i).card| ≤ m) →
    ∃ Q, Valid G E Q ∧ (∀ i, ((Q i).card : ℤ) = q i) ∧ Close C Q m K

lemma Valid.size (h : Valid G E Q) : (∑ i, (Q i).card) = G.card := by
  have he : G = univ.biUnion Q := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨h.cover e,fun ⟨i,hi⟩ => h.sub i hi⟩
  rw [he,card_biUnion]
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hi hj => hij (h.unique i j _ hi hj)

lemma Valid.all (h : Valid G E Q) {e : Finset V} (he : e ∈ G) :
    ∃! i, e ∈ Q i := by
  obtain ⟨i,hi⟩ := h.cover e he
  exact ⟨i,hi,fun j hj => h.unique j i e hj hi⟩

lemma Valid.simple (h : Valid G E Q) (hg : Simple G) (i : I) : Simple (Q i) :=
  hg.sub (h.sub i)

end Transfer

end

end SpectralFactors
