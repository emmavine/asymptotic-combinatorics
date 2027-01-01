module

public import SpectralFactors.Bonds.Degrees

@[expose] public section

/-! Disjoint blocks inside the two sides of an initial cut. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Tiles

variable {V : Type} {A S T : Finset V} {B k : ℕ}

/-- A partition into blocks, with no parity restrictions on the blocks. -/
structure Pack (S : Finset V) (B : ℕ) (C : Finset (Finset V)) : Prop where
  size : ∀ T ∈ C, B ≤ T.card ∧ T.card ≤ 2*B
  inside : ∀ T ∈ C, T ⊆ S
  cover : ∀ x ∈ S, ∃ T ∈ C, x ∈ T
  unique : ∀ T ∈ C, ∀ U ∈ C, ∀ x ∈ T, x ∈ U → T = U

lemma single (h : B ≤ S.card) (h' : S.card ≤ 2*B) :
    Pack S B {S} := by
  constructor
  · intro T ht; rw [mem_singleton.mp ht]; exact ⟨h,h'⟩
  · intro T ht; rw [mem_singleton.mp ht]
  · exact fun _ hx => ⟨_,mem_singleton_self _,hx⟩
  · intro T ht U hu _ _ _
    exact (mem_singleton.mp ht).trans (mem_singleton.mp hu).symm

lemma combine {C D : Finset (Finset V)} (hc : Pack S B C) (hd : Pack T B D)
    (h : Disjoint S T) : Pack (S ∪ T) B (C ∪ D) := by
  constructor
  · intro R hr
    exact (mem_union.mp hr).elim (hc.size R) (hd.size R)
  · intro R hr
    rcases mem_union.mp hr with hr|hr
    · exact (hc.inside _ hr).trans subset_union_left
    · exact (hd.inside _ hr).trans subset_union_right
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨R,hr,hx⟩ := hc.cover x hx
      exact ⟨R,mem_union_left _ hr,hx⟩
    · obtain ⟨R,hr,hx⟩ := hd.cover x hx
      exact ⟨R,mem_union_right _ hr,hx⟩
  · intro R hr U hu x hx hy
    rcases mem_union.mp hr with hr|hr <;> rcases mem_union.mp hu with hu|hu
    · exact hc.unique R hr U hu x hx hy
    · exact (disjoint_left.mp h (hc.inside _ hr hx) (hd.inside _ hu hy)).elim
    · exact (disjoint_left.mp h (hc.inside _ hu hy) (hd.inside _ hr hx)).elim
    · exact hd.unique R hr U hu x hx hy

lemma pack (hB : 0 < B) (hs : B ≤ S.card) : ∃ C, Pack S B C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card ≤ 2*B
    · exact ⟨_,single hs h⟩
    obtain ⟨T,ht,he⟩ := exists_subset_card_eq hs
    have hh := card_sdiff_add_card_eq_card ht
    have hp : S \ T ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by rw [e] at hh; omega⟩
    obtain ⟨C,hc⟩ := ih _ hp (by omega)
    have htc := combine (single he.ge (by omega : T.card ≤ 2*B)) hc sdiff_disjoint.symm
    rw [union_sdiff_of_subset ht] at htc
    exact ⟨_,htc⟩

variable [Fintype V]

/-- Every tile lies on just one side of the starting cut. -/
structure Layout (A : Finset V) (B : ℕ) where
  tiles : Finset (Finset V)
  law : Pack univ B tiles
  split : ∀ T ∈ tiles, T ⊆ A ∨ T ⊆ univ \ A

theorem layout (hB : 0 < B) (hA : B ≤ A.card) (hC : B ≤ (univ \ A).card) :
    Nonempty (Layout A B) := by
  obtain ⟨C,hc⟩ := pack hB hA
  obtain ⟨D,hd⟩ := pack hB hC
  have hh := combine hc hd sdiff_disjoint.symm
  rw [union_sdiff_of_subset (subset_univ A)] at hh
  refine ⟨⟨_,hh,?_⟩⟩
  intro T ht
  exact Or.imp (hc.inside T) (hd.inside T) (mem_union.mp ht)

namespace Layout

variable (L : Layout A B)

def key (x : V) : L.tiles := ⟨(L.law.cover x (mem_univ x)).choose,
  (L.law.cover x (mem_univ x)).choose_spec.1⟩

lemma mem (x : V) : x ∈ (L.key x).val := (L.law.cover x (mem_univ x)).choose_spec.2

lemma key_eq {x : V} {i : L.tiles} : L.key x = i ↔ x ∈ i.val := by
  constructor
  · rintro rfl; exact L.mem x
  · intro hx
    exact Subtype.ext (L.law.unique _ (L.key x).property _ i.property x (L.mem x) hx)

lemma fiber (i : L.tiles) : univ.filter (fun x => L.key x = i) = i.val := by
  ext x
  simp [L.key_eq]

lemma bounds (i : L.tiles) : B ≤ i.val.card ∧ i.val.card ≤ 2*B :=
  L.law.size _ i.property

lemma different {x y : V} (hx : x ∈ A) (hy : y ∉ A) : L.key x ≠ L.key y := by
  intro he
  rcases L.split _ (L.key y).property with hs | hs
  · exact hy (hs (L.mem y))
  · exact (mem_sdiff.mp (hs (L.key_eq.mp he))).2 hx

end Layout

end Tiles

end

end SpectralFactors
