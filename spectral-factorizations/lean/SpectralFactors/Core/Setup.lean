module

public import SpectralFactors.Bits.Identities
public import SpectralFactors.Scale.Variance

@[expose] public section

/-! The starting cut and its internal edges. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Core

variable {V : Type} [Fintype V] {A S T : Finset V} {R d k a : ℕ}
variable {x y : V} {G H : Edges V} {e : Finset V} {b : V → Bool}

/-- A maximum cut, oriented toward its larger side, and the degree scale. -/
structure Base (G : Edges V) (A : Finset V) (R d k a : ℕ) : Prop where
  scale : Large R d
  simple : Simple G
  reg : Regular G d
  order : Fintype.card V = 2*k
  left : A.card = k+a
  right : (univ \ A).card + a = k
  max : Gap.Maximum G A
  diff : (induced G A).card = (induced G (univ \ A)).card + a*d
  expansion : Expands (cut G A) univ (Scale.unit R*d/4)

lemma setup (z : Large R d) (hg : Simple G) (hr : Regular G d)
    (hev : Even (Fintype.card V)) (hx : Expands G univ (Scale.unit R*d/2)) :
    ∃ A k a, Base G A R d k a := by
  obtain ⟨A,hm,hl⟩ := Gap.maximum_exists hg
  obtain ⟨a,ha,hd⟩ := Gap.max_difference hg hr hev hl
  obtain ⟨k,hk⟩ := hev
  have hh := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at hh
  refine ⟨A,k,a,z,hg,hr,by omega,by omega,by omega,hm,hd,?_⟩
  exact (hm.expands hg hx).weaken (by linarith)

def inner (G : Edges V) (A : Finset V) := G \ cut G A

lemma inner_sub (G : Edges V) (A : Finset V) : inner G A ⊆ G := sdiff_subset

lemma inner_degree (G : Edges V) (A : Finset V) (x : V) :
    deg (inner G A) x + deg (cut G A) x = deg G x := deg_sdiff (cut_sub G A) x

lemma parts (hg : Simple G) (A : Finset V) :
    inner G A = induced G A ∪ induced G (univ \ A) := Gap.internal_partition hg _

lemma inside_left (hg : Simple G) (A : Finset V) : induced G A ⊆ inner G A := by
  rw [parts hg]; exact subset_union_left

lemma inside_right (hg : Simple G) (A : Finset V) :
    induced G (univ \ A) ⊆ inner G A := by
  rw [parts hg]; exact subset_union_right

lemma no_cross (G : Edges V) (A : Finset V) : Disjoint (inner G A) (cut G A) :=
  sdiff_disjoint

lemma inside_link (hg : Simple G) :
    link x y ∈ inner G A ↔ link x y ∈ G ∧ (x ∈ A ↔ y ∈ A) := by
  by_cases he : link x y ∈ G
  · rw [inner,mem_sdiff,cut_link (hg.ne (mem_nbr.mpr he))]
    tauto
  · simp [inner,he]

end Core

end

end SpectralFactors
