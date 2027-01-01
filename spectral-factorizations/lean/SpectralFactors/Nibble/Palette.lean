module

public import SpectralFactors.Nibble.Lines
public import SpectralFactors.Nibble.Count

@[expose] public section

/-! Turning matchings of triples into partial edge colorings. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

namespace Graph

variable {V : Type} [Fintype V] {G H : Edges V} {d D : ℕ} {a : ℝ}

/-- The named color classes of a chosen set of blocks. -/
def palette (P : Finset (Block H D)) (i : Fin D) : Edges V :=
  H.filter fun e => ∃ h : e ∈ H, (⟨e,h⟩,i) ∈ P

lemma palette_subset (P : Finset (Block H D)) (i : Fin D) : palette P i ⊆ H :=
  filter_subset _ _

@[simp] lemma palette_mem {P : Finset (Block H D)} {i : Fin D} {e : ↥H} :
    e.val ∈ palette P i ↔ (e,i) ∈ P := by
  obtain ⟨e,h⟩ := e
  simp [palette,h]

lemma palette_inj : Function.Injective (palette (H := H) (D := D)) := by
  intro P Q h
  ext ⟨e,i⟩
  rw [← palette_mem, ← palette_mem,h]

variable (q : Scale d D a) (hs : Simple G) (hg : Regular G d)
    (hHG : H ⊆ G) (hh : Regular H D)

lemma vacant_iff (P : Finset (Block H D)) (x : V) (i : Fin D) :
    Sum.inr (x,i) ∈ (system q hs hg hHG hh).vacant P ↔ deg (palette P i) x = 0 := by
  rw [Frame.mem_vacant,deg,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    let f : ↥H := ⟨e, palette_subset P i he⟩
    exact h (f,i) (palette_mem.mp (show f.val ∈ palette P i from he))
      (color_mem.mpr ⟨hx,rfl⟩)
  · rintro h ⟨e,j⟩ heb hc
    have hc' : x ∈ e.val ∧ i = j := color_mem.mp hc
    have hij := hc'.2
    subst j
    exact h e.val (mem_filter.mpr ⟨palette_mem.mpr heb,hc'.1⟩)

lemma degree_le {P : Finset (Block H D)} (h : (system q hs hg hHG hh).Matching P)
    (i : Fin D) (x : V) : deg (palette P i) x ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he,hx⟩ := mem_filter.mp he
  obtain ⟨hf,hy⟩ := mem_filter.mp hf
  let e' : ↥H := ⟨e, palette_subset P i he⟩
  let f' : ↥H := ⟨f, palette_subset P i hf⟩
  have he' : (e',i) ∈ P := palette_mem.mp he
  have hf' : (f',i) ∈ P := palette_mem.mp hf
  by_contra hn
  have hn' : (e',i) ≠ (f',i) := fun heq => hn (congrArg Subtype.val (Prod.mk.inj heq).1)
  have hd : Disjoint (triple (e',i)) (triple (f',i)) := h he' hf' hn'
  exact disjoint_left.mp hd (show Sum.inr (x,i) ∈ triple (e',i) from color_mem.mpr ⟨hx,rfl⟩)
    (color_mem.mpr ⟨hy,rfl⟩)

lemma disjoint_palette {P : Finset (Block H D)} (h : (system q hs hg hHG hh).Matching P)
    (i j : Fin D) (hij : i ≠ j) : Disjoint (palette P i) (palette P j) := by
  apply disjoint_left.mpr
  intro e hi hj
  let e' : ↥H := ⟨e,palette_subset P i hi⟩
  have hi' : (e',i) ∈ P := palette_mem.mp hi
  have hj' : (e',j) ∈ P := palette_mem.mp hj
  have hd : Disjoint (triple (e',i)) (triple (e',j)) :=
    h hi' hj' (fun heq => hij (Prod.mk.inj heq).2)
  exact disjoint_left.mp hd (show Sum.inl e' ∈ triple (e',i) from edge_mem.mpr rfl)
    (edge_mem.mpr rfl)

lemma common_point {X : Type} {s t : Finset X} {x : X} (hx : x ∈ s ∧ x ∈ t) :
    x ∈ s ∩ t := mem_inter.mpr hx

lemma good_palette {P : Finset (Block H D)} (h : P ∈ (system q hs hg hHG hh).finalSet a) :
    Good G H (3 * a * d) (palette P) := by
  obtain ⟨hm, _, hl⟩ := (mem_filter.mp h).2
  refine ⟨fun i => ⟨palette_subset P i,degree_le q hs hg hHG hh hm i⟩,
    disjoint_palette q hs hg hHG hh hm,?_,?_⟩
  · intro x
    let k : Fin d := ⟨0,q.d_nat⟩
    refine le_trans ?_ (hl (.inr (.inl (x,k))))
    apply Nat.cast_le.mpr
    let f : Fin D → Point V H D := fun i => Sum.inr (x,i)
    apply card_le_card_of_injOn f
    · intro i hi
      refine common_point ⟨(vacant_iff q hs hg hHG hh P x i).mpr (mem_filter.mp hi).2,?_⟩
      change f i ∈ univ.image f
      exact mem_image_of_mem _ (mem_univ i)
    · exact (show Function.Injective f from fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2).injOn
  · intro x i
    refine le_trans ?_ (hl (.inr (.inr (x,i))))
    apply Nat.cast_le.mpr
    let f : V → Point V H D := fun y => Sum.inr (y,i)
    apply card_le_card_of_injOn f
    · intro y hy
      refine common_point ⟨(vacant_iff q hs hg hHG hh P y i).mpr (mem_filter.mp hy).2,?_⟩
      change f y ∈ (nbr G x).image f
      exact mem_image_of_mem _ (mem_filter.mp hy).1
    · exact (show Function.Injective f from fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).1).injOn

lemma count_palette (q : Scale d D a) (hs : Simple G) (hg : Regular G d)
    (hHG : H ⊆ G) (hh : Regular H D) :
    ((system q hs hg hHG hh).finalSet a).card ≤ count G H D (3 * a * d) := by
  exact card_le_card_of_injOn palette
    (fun P hP => mem_filter.mpr ⟨mem_univ _, good_palette q hs hg hHG hh hP⟩)
    palette_inj.injOn

end Graph

theorem finiteBound : FiniteBound := by
  intro d D a q V _ _ G H hs hg hHG hh
  have hc := (Graph.system q hs hg hHG hh).count_final q
  rw [Graph.system_m] at hc
  exact hc.trans (Nat.cast_le.mpr (Graph.count_palette q hs hg hHG hh))

end

end SpectralFactors.Nibble
