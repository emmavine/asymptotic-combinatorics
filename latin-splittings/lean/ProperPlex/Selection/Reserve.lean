module

public import ProperPlex.Selection.Compatibility
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n k K : ℕ} {ok : ℕ → Prop}
  {D G : Finset E} {θ : ι → V → ℝ} {δ : ι → E → ℝ}

def active (A : E → Finset V) (X : Finset V) : Finset E :=
  univ.filter fun e => ¬ A e ⊆ X

def retained (A : E → Finset V) (X : Finset V) (B : Finset E) : Finset E :=
  univ.filter fun e => Disjoint (A e) X ∧ e ∉ B

def touching (A : E → Finset V) (X : Finset V) : Finset E :=
  X.biUnion (star A)

variable {X X' : Finset V} {B B' : Finset E}

@[simp] theorem mem_active {e : E} : e ∈ active A X ↔ ¬ A e ⊆ X := by
  simp [active]

@[simp] theorem mem_retained {e : E} :
    e ∈ retained A X B ↔ Disjoint (A e) X ∧ e ∉ B := by
  simp [retained]

theorem retained_anti (hx : X ⊆ X') (hb : B ⊆ B') :
    retained A X' B' ⊆ retained A X B := by
  intro e he
  obtain ⟨hd,hne⟩ := mem_retained.mp he
  exact mem_retained.mpr ⟨Disjoint.mono_right hx hd,fun h => hne (hb h)⟩

theorem retained_covered (A : E → Finset V) (X : Finset V) (B : Finset E) :
    univ \ retained A X B ⊆ touching A X ∪ B := by
  intro e he
  by_cases hb : e ∈ B
  · exact mem_union_right _ hb
  have hd : ¬ Disjoint (A e) X :=
    fun h => (mem_sdiff.mp he).2 (mem_retained.mpr ⟨h,hb⟩)
  obtain ⟨v,hv,hx⟩ := not_disjoint_iff.mp hd
  exact mem_union_left _ (mem_biUnion.mpr ⟨v,hx,mem_star.mpr hv⟩)

theorem touching_card (hr : regular A ρ) (X : Finset V) :
    (touching A X).card ≤ X.card * ρ :=
  card_biUnion_le.trans_eq (sum_const_nat fun v _ => hr v)

theorem retained_card (hr : regular A ρ) (X : Finset V) (B : Finset E) :
    (univ \ retained A X B).card ≤ X.card * ρ + B.card :=
  (card_le_card (retained_covered A X B)).trans <|
    (card_union_le _ _).trans (Nat.add_le_add_right (touching_card hr X) _)

theorem retained_active (ht : triples A) (X : Finset V) (B : Finset E) :
    retained A X B ⊆ active A X := by
  intro e he
  have hd := (mem_retained.mp he).1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A e).card by rw [ht e]; decide)
  exact mem_active.mpr fun h => disjoint_left.mp hd hv (h hv)

theorem retained_supported (ht : triples A) (X : Finset V) (B : Finset E) (q : ℕ) :
    Supported A q (active A X) (retained A X B) := by
  intro f hf e he
  have hs : A e ⊆ X := by simpa using he
  have hd := Disjoint.mono_right hs (mem_retained.mp hf).1
  have hn : f ≠ e := fun h => he (h ▸ retained_active ht X B hf)
  simp [weight, disjoint_iff_inter_eq_empty.mp hd, hn]

theorem linear_star_loss (ht : triples A) (hl : LinearTriples A) (X : Finset V)
    (v : V) :
    (star A v \ active A X).card ≤ X.card := by
  let S := star A v \ active A X
  have cover : S ⊆ (X.erase v).biUnion (fun u => (star A v).filter fun e => u ∈ A e) := by
    intro e he
    obtain ⟨he,hx⟩ := mem_sdiff.mp he
    have hu : A e ⊆ X := by simpa using hx
    obtain ⟨u,hue⟩ := card_pos.mp (show 0 < ((A e).erase v).card by
      rw [card_erase_of_mem (mem_star.mp he), ht e]; decide)
    obtain ⟨hne,hum⟩ := mem_erase.mp hue
    exact mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨hne,hu hum⟩,mem_filter.mpr ⟨he,hum⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _u ∈ X.erase v, 1 := sum_le_sum fun u hu => hl v u (mem_erase.mp hu).1.symm
    _ ≤ _ := by simpa using card_le_card (erase_subset v X)

theorem reserved_card (ht : triples A) (hl : LinearTriples A) (X : Finset V) :
    (univ \ active A X).card ≤ X.card * X.card := by
  have hs : univ \ active A X ⊆ X.biUnion (fun v => star A v \ active A X) := by
    intro e he
    have hn := (mem_sdiff.mp he).2
    have hu : A e ⊆ X := by simpa using hn
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A e).card by rw [ht e]; decide)
    exact mem_biUnion.mpr ⟨v,hu hv,mem_sdiff.mpr ⟨mem_star.mpr hv,hn⟩⟩
  apply (card_le_card hs).trans
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := X) (fun v _ => linear_star_loss ht hl X v)

end

end ProperPlex.Selection
