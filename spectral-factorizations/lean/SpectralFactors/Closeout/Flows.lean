module

public import SpectralFactors.Closeout.Parts

@[expose] public section

/-! Independent integer flows on the four classes of each ordinary row. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

def Selected (f : Zero.Frame G R d) (B : I → V → Bool) (U P D : I → Edges V)
    (i : I) (s : Bool × Bool) (W : Edges V) : Prop :=
  W ⊆ induced (tail f P i) (cell f B i s.1 s.2) ∧
  ∀ x ∈ cell f B i s.1 s.2, valence W x = need f U D i x

lemma local_flow (h : Input f B U P) (ha : Adjusted f B U P D) (i : I) (s : Bool × Bool) :
    ∃ W, Selected f B U P D i s W := by
  let J := tail f P i
  let S := cell f B i s.1 s.2
  have ht := tail_valid h
  have hs : Simple J := f.simple.sub ((ht.sub i).trans f.inJ)
  have hc : cut J f.A = J := cut_inherit (cut_twice G f.A) ((ht.sub i).trans f.subJ)
  have hh := ha.balance i s.1 s.2
  have he : Expands (induced J S) S (tiny R 30 * per R d) := h.expansion i s.1 s.2
  apply Flow.prescribed (hs.induced S) (induced_carried J S)
    (cut_inherit hc (induced_sub J S)) he
    (mul_nonneg (f.scale.tiny_pos _).le f.scale.per_pos.le)
    f.scale.unit_pos.le f.plan.margin.1 f.plan.margin.2 (sub_eq_zero.mp hh)
  intro x hx
  rw [(tail_stable h i s.1 s.2).restrict hs hx]
  exact ha.precision i x

lemma join_cells {W : Bool × Bool → Edges V}
    (hw : ∀ s, Selected f B U P D i s (W s)) :
    univ.biUnion W ⊆ tail f P i ∧
      ∀ x, valence (univ.biUnion W) x = need f U D i x := by
  constructor
  · intro e he
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp he
    exact (mem_induced.mp ((hw s).1 hs)).1
  intro x
  let s := (f.b x,B i x)
  have hx : x ∈ cell f B i s.1 s.2 := mem_inter.mpr ⟨mem_level.mpr rfl,mem_level.mpr rfl⟩
  have he : starAt (univ.biUnion W) x = starAt (W s) x := by
    ext e
    rw [mem_star,mem_star,mem_biUnion]
    refine ⟨?_,fun h => ⟨⟨s,mem_univ _,h.1⟩,h.2⟩⟩
    rintro ⟨⟨t,_,ht⟩,hx'⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ((mem_induced.mp ((hw t).1 ht)).2 hx')
    have h₁' : f.b x = t.1 := mem_level.mp h₁
    have h₂' : B i x = t.2 := mem_level.mp h₂
    have hs : s = t := Prod.ext h₁' h₂'
    exact ⟨hs.symm ▸ ht,hx'⟩
  rw [← (hw s).2 x hx,valence,valence,deg,deg,he]

theorem routing : Routing := by
  intro V I _ _ _ G R d f B U P D h ha
  choose W hw using local_flow h ha
  exact ⟨fun i => univ.biUnion (W i),fun i => (join_cells (hw i)).1,
    fun i => (join_cells (hw i)).2⟩
end

end SpectralFactors.Closeout
