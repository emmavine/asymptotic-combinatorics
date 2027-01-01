module

public import SpectralFactors.Nibble.Graph
public import SpectralFactors.Nibble.Scale

@[expose] public section

/-! Balanced tests controlling both types of local defects. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

namespace Graph

variable {V : Type} [Fintype V] {G H : Edges V} {d D : ℕ}

def lines (G H : Edges V) (d D : ℕ) : Line V d D → Finset (Point V H D)
  | .inl (x,_) => (incident H x).image Sum.inl
  | .inr (.inl (x,_)) => univ.image fun i : Fin D => .inr (x,i)
  | .inr (.inr (x,i)) => (nbr G x).image fun y => .inr (y,i)

lemma line_card (hs : Simple G) (hg : Regular G d) (hh : Regular H D) (l : Line V d D) :
    (lines G H d D l).card = D ∨ (lines G H d D l).card = d := by
  rcases l with ⟨x,k⟩ | (⟨x,k⟩ | ⟨x,i⟩)
  · left
    rw [lines,card_image_of_injective _ Sum.inl_injective,incident_size,hh]
  · left
    rw [lines,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
    simp
  · right
    rw [lines,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1),
      nbr_size hs hg]

lemma count_sum {X Y : Type} [Fintype X] [Fintype Y] (p : X ⊕ Y → Prop)
    [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun x => p (.inl x)).card +
      (univ.filter fun y => p (.inr y)).card := by
  rw [card_filter, Fintype.sum_sum_type, card_filter, card_filter]

lemma line_frequency (hs : Simple G) (hg : Regular G d) (hsH : Simple H)
    (c : Point V H D) :
    (univ.filter fun l => c ∈ lines G H d D l).card = 2 * d := by
  rw [count_sum, count_sum (Y := V × Fin D)]
  rcases c with e | ⟨x,i⟩
  · have he : (univ.filter fun p : V × Fin d =>
        Sum.inl e ∈ lines G H d D (.inl p)) = e.val ×ˢ univ := by
      ext ⟨y,k⟩
      simp [lines]
    rw [he,card_product,hsH _ e.property]
    simp [lines]
  · have hr : (univ.filter fun p : V × Fin d =>
        Sum.inr (x,i) ∈ lines G H d D (.inr (.inl p))) =
        univ.image (fun k : Fin d => (x,k)) := by
      ext ⟨y,k⟩
      simp [lines,eq_comm]
    have hn : (univ.filter fun p : V × Fin D =>
        Sum.inr (x,i) ∈ lines G H d D (.inr (.inr p))) =
        (nbr G x).image (fun y => (y,i)) := by
      ext ⟨y,j⟩
      have hxy : x ∈ nbr G y ↔ y ∈ nbr G x := by simp [nbr,pair_comm y x]
      simp [lines,hxy,eq_comm]
    rw [hr,hn,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),nbr_size hs hg]
    simp [lines,two_mul]

lemma filter_count_eq {X : Type} {s : Finset X} {p : X → Prop} {h h' : DecidablePred p} :
    (@Finset.filter X p h s).card = (@Finset.filter X p h' s).card := by
  rw [Subsingleton.elim h h']

/-- A graph with two reference degrees yields a balanced system of tests. -/
def system {a : ℝ} (q : Scale d D a) (hs : Simple G) (hg : Regular G d)
    (hHG : H ⊆ G) (hh : Regular H D) :
    Frame (Point V H D) (Block H D) (Line V d D) d D where
  cells := triple
  triple := triple_size (fun e he => hs e (hHG he))
  regular c := by
    refine Eq.trans ?_ (triple_regular hh c)
    exact filter_count_eq
  linear := triple_linear (fun e he => hs e (hHG he))
  line := lines G H d D
  lower l := by
    rcases line_card hs hg hh l with h | h <;> rw [h]
    · exact q.large
    · omega
  upper l := by
    rcases line_card hs hg hh l with h | h <;> rw [h]
    · exact q.sub
  frequency c := by
    refine Eq.trans ?_ (line_frequency hs hg (fun e he => hs e (hHG he)) c)
    exact filter_count_eq

lemma system_m {a : ℝ} (q : Scale d D a) (hs : Simple G) (hg : Regular G d)
    (hHG : H ⊆ G) (hh : Regular H D) :
    (system q hs hg hHG hh).m = Fintype.card V * (D : ℝ) / 2 := by
  have he := edge_total (fun e he => hs e (hHG he)) hh
  unfold Frame.m Point
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  push_cast
  linarith

end Graph

end

end SpectralFactors.Nibble
