module

public import SpectralFactors.Closeout.Ordinary

@[expose] public section

/-! The unassigned edges form a regular bipartite graph of the designated degree. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

def rest (G : Edges V) (P : I → Edges V) := G \ univ.biUnion P

def pieces (G : Edges V) (P : I → Edges V) : Option I → Edges V
  | none => rest G P
  | some i => P i

lemma rest_in (h : Input f B U P) (ha : Adjusted f B U P D) (K : I → Edges V) :
    rest G (ordinary U D K) ⊆ f.Z ∪ f.J := by
  intro e he
  obtain ⟨he,hout⟩ := mem_sdiff.mp he
  rcases edge_cases f he with he|he|he|he
  · obtain ⟨i,hi⟩ := h.internal.cover e he
    exact (hout (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ hi⟩)).elim
  · exact mem_union_left _ he
  · obtain ⟨i,hi⟩ := ha.eligible.cover e he
    exact (hout (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_union_left _ hi)⟩)).elim
  · exact mem_union_right _ he

lemma complement_regular {r r₀ : ℕ} (hg : Regular G d)
    (ht : r₀ + Fintype.card I*r = d) (hp : ∀ i, P i ⊆ G) (hr : ∀ i, Regular (P i) r)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) : Regular (rest G P) r₀ := by
  have hs : univ.biUnion P ⊆ G := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact hp i hi
  intro x
  have hh := deg_sdiff hs x
  rw [degree_union hd,sum_congr rfl (fun i _ => hr i x),sum_const,card_univ,
    smul_eq_mul,hg x] at hh
  exact Nat.add_right_cancel (hh.trans ht.symm)

lemma complement_piece (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) : Bipartite.Piece (rest G (ordinary U D K)) f.r₀ := by
  have ht : f.r₀ + Fintype.card I*f.r = d := by rw [h.rows]; exact f.plan.total
  exact ⟨complement_regular f.base.reg ht (ordinary_in h ha hk)
    (fun i => (ordinary_piece h ha hk i).1) (ordinary_disjoint h ha hk),
    _,cut_inherit (cut_zero f) (rest_in h ha K)⟩

lemma pieces_cover (P : I → Edges V) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (he : e ∈ G) : ∃! j, e ∈ pieces G P j := by
  by_cases hc : e ∈ univ.biUnion P
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    refine ⟨some i,hi,?_⟩
    rintro (_|j) hj
    · exact ((mem_sdiff.mp hj).2 hc).elim
    by_cases h : j = i
    · exact congrArg some h
    exact (disjoint_left.mp (hd j i h) hj hi).elim
  refine ⟨none,mem_sdiff.mpr ⟨he,hc⟩,?_⟩
  rintro (_|j) hj
  · rfl
  exact (hc (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)).elim

theorem partition_pieces (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) :
    Bipartite.Partition G (Shares.allot I f.r f.r₀) (pieces G (ordinary U D K)) := by
  refine ⟨?_,fun _ he => pieces_cover _ (ordinary_disjoint h ha hk) he⟩
  rintro (_|i)
  · exact ⟨sdiff_subset,complement_piece h ha hk⟩
  exact ⟨ordinary_in h ha hk i,ordinary_piece h ha hk i⟩
end

end SpectralFactors.Closeout
