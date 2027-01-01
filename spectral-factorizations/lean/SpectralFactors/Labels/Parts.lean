module

public import SpectralFactors.Labels.Events

@[expose] public section

/-! Recovering an eligible partition from a positive-weight outcome. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer

namespace Labels

variable {V I : Type} [Fintype I] {G H : Edges V} {e f : Finset V} {d : ℕ} {u : ℝ}

namespace Table

variable (T : Table G I)

def part (ω : T.law.Outcome) (i : I) := (T.color i).sel G ω

lemma mem_color {ω : T.law.Outcome} {i : I} :
    e ∈ (T.color i).sel H ω ↔ e ∈ H ∧ T.label ω e = i := Sample.mem_sel _

lemma mem_part {ω : T.law.Outcome} {i : I} :
    e ∈ T.part ω i ↔ e ∈ G ∧ T.label ω e = i := T.mem_color

lemma part_sub (ω : T.law.Outcome) (i : I) : T.part ω i ⊆ G :=
  (T.color i).sel_sub G ω

lemma inter_color (hh : H ⊆ G) (ω : T.law.Outcome) (i : I) :
    H ∩ T.part ω i = (T.color i).sel H ω := by
  ext e
  rw [mem_inter,T.mem_part,T.mem_color]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hh h.1,h.2⟩⟩

lemma chosen {ω : T.law.Outcome} (he : e ∈ G) :
    e ∈ T.part ω (T.label ω e) := (T.mem_part).mpr ⟨he,rfl⟩

lemma valid {E : I → Edges V}
    (h : ∀ e ∈ G, ∀ i, 0 < T.p e i → e ∈ E i)
    {ω : T.law.Outcome} (hω : 0 < T.law.weight ω) :
    Valid G E (T.part ω) := by
  refine ⟨T.part_sub ω,?_,fun e he => ⟨_,T.chosen he⟩,?_⟩
  · intro i e he
    obtain ⟨he',rfl⟩ := T.mem_part.mp he
    exact h e he' _ (T.label_pos hω he')
  · intro i j e hi hj
    exact (T.mem_part.mp hi).2.symm.trans (T.mem_part.mp hj).2

lemma ext {ω ω' : T.law.Outcome}
    (h : ∀ e ∈ G, T.label ω e = T.label ω' e) : ω = ω' := by
  funext e
  have hh := h e.val e.property
  rwa [label,label,T.key_of e.property] at hh

lemma card : Fintype.card T.law.ι = G.card := Fintype.card_coe _

end Table

end Labels

end

end SpectralFactors
