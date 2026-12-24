module

public import Gray.Spectrum
public import Gray.DegreeCounts
public import RS.GridPaths
public import Mathlib

/-!
# A Hamiltonian cycle of a bipartite graph gives two ordered pairs of perfect matchings
-/

@[expose] public section

open SimpleGraph Finset Equiv Splicing
open RuskeySavage (deg deg_pos_iff IsPerfectMatchingOf V IsEvenV)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {c : α → Bool} {σ : Perm α} {M N : Finset (Sym2 α)}

def TwoColour (G : SimpleGraph α) (c : α → Bool) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c y = !(c x)

def alternate (c : α → Bool) (σ : Perm α) (b : Bool) :=
  (univ.filter fun x => c x = b).image fun x => s(x,σ x)

lemma mem_alternate {e : Sym2 α} {b : Bool} :
    e ∈ alternate c σ b ↔ ∃ x, c x = b ∧ s(x,σ x) = e := by
  simp [alternate]

lemma alternate_union (c : α → Bool) (σ : Perm α) (b : Bool) :
    alternate c σ b ∪ alternate c σ (!b) = permEdges σ := by
  ext e
  rw [mem_union,mem_alternate,mem_alternate,permEdges,mem_image]
  constructor
  · rintro (⟨x,_,he⟩ | ⟨x,_,he⟩) <;> exact ⟨_,mem_univ _,he⟩
  · rintro ⟨x,_,he⟩
    by_cases h : c x = b
    · exact Or.inl ⟨x,h,he⟩
    · exact Or.inr ⟨x,by cases b <;> cases hc : c x <;> simp_all,he⟩

lemma alternate_disjoint (c : α → Bool) (ht : Tour G σ) (b : Bool) :
    Disjoint (alternate c σ b) (alternate c σ (!b)) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨x,hx,rfl⟩ := mem_alternate.mp he
  obtain ⟨y,hy,he⟩ := mem_alternate.mp hf
  have hh : y = x := ht.edge_injective he
  rw [hh,hx] at hy
  cases b <;> contradiction

lemma alternate_perfect (hc : TwoColour G c) (ht : Tour G σ) (b : Bool) :
    alternate c σ b ∈ perfect G := by
  have he (v : α) : deg (alternate c σ b) v = 1 := by
    apply le_antisymm
    · apply RuskeySavage.WP1.deg_le_one_of
      intro e he f hf hve hvf
      obtain ⟨x,hx,rfl⟩ := mem_alternate.mp he
      obtain ⟨y,hy,rfl⟩ := mem_alternate.mp hf
      rcases Sym2.mem_iff.mp hve with hv | hv <;> rcases Sym2.mem_iff.mp hvf with hv' | hv'
      · rw [← hv,← hv']
      · have hh := hc (ht.adj y)
        rw [← hv',hv,hx,hy] at hh
        cases b <;> contradiction
      · have hh := hc (ht.adj x)
        rw [← hv,hv',hy,hx] at hh
        cases b <;> contradiction
      · rw [σ.injective (hv.symm.trans hv')]
    · apply deg_pos_iff.mpr
      by_cases hv : c v = b
      · exact ⟨_,mem_alternate.mpr ⟨v,hv,rfl⟩,Sym2.mem_mk_left _ _⟩
      · have hm := hc (ht.adj (σ.symm v))
        rw [apply_symm_apply] at hm
        have h : c (σ.symm v) = b := by
          cases b <;> cases hb : c (σ.symm v) <;> simp_all
        exact ⟨_,mem_alternate.mpr ⟨σ.symm v,h,rfl⟩,by simp⟩
  refine mem_perfect.mpr ⟨⟨?_,fun v => (he v).le⟩,he⟩
  intro e h
  obtain ⟨x,_,rfl⟩ := mem_alternate.mp h
  exact (mem_edgeSet _).mpr (ht.adj x)

lemma mem_delete_perfect :
    N ∈ perfect (G.deleteEdges M) ↔ N ∈ perfect G ∧ Disjoint M N := by
  rw [mem_perfect,mem_perfect,Finset.disjoint_left]
  simp only [IsPerfectMatchingOf,RuskeySavage.IsMatchingOf,edgeSet_deleteEdges,
    Set.mem_sdiff,mem_coe]
  grind

def orderedPairs (G : SimpleGraph α) :=
  (perfect G).sigma (fun M => perfect (G.deleteEdges M))

lemma pair_count (G : SimpleGraph α) :
    (orderedPairs G).card = ∑ M ∈ perfect G, PM (G.deleteEdges M) := card_sigma _ _

lemma alternate_inj [Nonempty α] (hc : TwoColour G c) (ht : Tour G σ) :
    Function.Injective (alternate c σ) := by
  intro b a he
  by_contra hn
  have ha : a = !b := by cases b <;> cases a <;> simp_all
  rw [ha] at he
  have hd := alternate_disjoint c ht b
  rw [← he,disjoint_self] at hd
  obtain ⟨v⟩ := ‹Nonempty α›
  have hv := (mem_perfect.mp (alternate_perfect hc ht b)).2 v
  simp [hd,deg] at hv

theorem ham_le_pairs [Nonempty α] (hc : TwoColour G c) :
    2 * (hamCycleSet G).ncard ≤ (orderedPairs G).card := by
  have hf : (hamCycleSet G).Finite := Set.toFinite _
  choose! σ hs using (fun E h => exists_tour (G := G) (E := E) h)
  let f : Finset (Sym2 α) × Bool → Σ _ : Finset (Sym2 α), Finset (Sym2 α) :=
    fun p => ⟨alternate c (σ p.1) p.2,alternate c (σ p.1) (!p.2)⟩
  let S := hf.toFinset ×ˢ (univ : Finset Bool)
  have he {p : Finset (Sym2 α) × Bool} (hp : p ∈ S) : p.1 ∈ hamCycleSet G :=
    hf.mem_toFinset.mp (mem_product.mp hp).1
  have hr {p : Finset (Sym2 α) × Bool} (hp : p ∈ S) : (f p).1 ∪ (f p).2 = p.1 :=
    (alternate_union _ _ _).trans (hs _ (he hp)).2
  rw [Set.ncard_eq_toFinset_card _ hf,mul_comm,← Fintype.card_bool,← card_univ,← card_product]
  apply card_le_card_of_injOn f
  · intro p hp
    have ht := (hs _ (he hp)).1
    exact mem_sigma.mpr ⟨alternate_perfect hc ht _,
      mem_delete_perfect.mpr ⟨alternate_perfect hc ht _,alternate_disjoint c ht _⟩⟩
  · rintro ⟨E,b⟩ hp ⟨F,a⟩ hq hh
    have h : E = F := (hr hp).symm.trans ((congrArg (fun q => q.1 ∪ q.2) hh).trans (hr hq))
    subst F
    exact Prod.ext rfl (alternate_inj hc (hs E (he hp)).1 (congrArg Sigma.fst hh))

theorem ham_le_delete [Nonempty α] (hc : TwoColour G c) {L : ℕ}
    (h : ∀ M ∈ perfect G, PM (G.deleteEdges M) ≤ L) :
    2 * (hamCycleSet G).ncard ≤ PM G * L := by
  apply (ham_le_pairs hc).trans
  rw [pair_count]
  exact (sum_le_sum h).trans_eq (by simp [PM])

def cubeColour {d : ℕ} (x : V d) := decide (IsEvenV x)

lemma cube_colour (d : ℕ) : TwoColour (Q d) cubeColour := by
  intro x y he
  simp [cubeColour,RuskeySavage.WP1.even_of_adj he]

end Gray3.DegreeModel
