module

public import SpectralFactors.Graph.Incidences

@[expose] public section

/-! Boundary formulas inside an induced graph. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}

lemma inter_link (h : x ≠ y) (S : Finset V) :
    (link x y ∩ S).card =
      (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  by_cases a : x ∈ S <;> by_cases b : y ∈ S
  · have hsub := link_subset.mpr (And.intro a b)
    rw [inter_eq_left.mpr hsub]
    simp [link,h,a,b]
  · have he : link x y ∩ S = {x} := by ext z; simp; grind
    simp [he,a,b]
  · have he : link x y ∩ S = {y} := by ext z; simp; grind
    simp [he,a,b]
  · have he : link x y ∩ S = ∅ := by ext z; simp; grind
    simp [he,a,b]

lemma cut_sdiff (h : Simple G) (hu : Carried G U) (S : Finset V) :
    cut G (U \ S) = cut G S := by
  ext e
  simp only [mem_cut]
  apply and_congr_right
  intro he
  have heq : e ∩ (U \ S) = e \ S := by
    ext x
    simp
    have := hu e he
    grind
  rw [heq]
  have hc := h e he
  have := card_sdiff_add_card_inter e S
  omega

lemma expands_small (h : Simple G) (hu : Carried G U) {a : ℝ} :
    Expands G U a ↔ ∀ S ⊆ U, S.card ≤ (U \ S).card → a * S.card ≤ (cut G S).card := by
  constructor
  · intro hm S hs ht
    simpa only [min_eq_left ht] using hm _ hs
  · intro hm S hs
    rcases le_total S.card (U \ S).card with hl | hr
    · simpa only [min_eq_left hl] using hm S hs hl
    · have he : U \ (U \ S) = S := by ext; simp; grind
      simpa only [cut_sdiff h hu, min_eq_right hr] using
        hm (U \ S) sdiff_subset (by rwa [he])

lemma cut_induced (G : Edges V) (S T : Finset V) :
    cut (induced G T) (S ∩ T) = induced (cut G S) T := by
  ext e
  simp only [mem_cut, mem_induced]
  have hh (hc : e ⊆ T) : e ∩ (S ∩ T) = e ∩ S := by ext; simp; grind
  grind

lemma cut_singleton (G : Edges V) (x : V) : cut G {x} = starAt G x := by
  ext e
  simp only [mem_cut, mem_star]
  apply and_congr_right
  intro _
  by_cases hx : x ∈ e
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx)]
    simp [hx]
  · have hd : e ∩ {x} = ∅ := by ext; simp; grind
    simp [hd, hx]

lemma deg_le_cut_sum (G : Edges V) (S : Finset V) :
    (cut G S).card ≤ ∑ x ∈ S, deg G x := by
  rw [← sum_cut_deg]
  exact sum_le_sum fun x _ => deg_mono (cut_sub _ _) _

variable [Fintype V]

lemma nbr_cut_in (h : Simple G) (hx : x ∈ S) :
    nbr (cut G S) x = nbr G x \ S := by
  ext y
  simp only [mem_nbr, mem_cut, mem_sdiff]
  apply and_congr_right
  intro he
  rw [inter_link (h.ne (mem_nbr.mpr he))]
  by_cases hy : y ∈ S <;> simp [hx,hy]

lemma nbr_cut_out (h : Simple G) (hx : x ∉ S) :
    nbr (cut G S) x = nbr G x ∩ S := by
  ext y
  simp only [mem_nbr, mem_cut, mem_inter]
  apply and_congr_right
  intro he
  rw [inter_link (h.ne (mem_nbr.mpr he))]
  by_cases hy : y ∈ S <;> simp [hx,hy]

lemma deg_cut_in (h : Simple G) (hx : x ∈ S) :
    deg (cut G S) x = (nbr G x \ S).card := by
  rw [← card_nbr (h.sub (cut_sub _ _)), nbr_cut_in h hx]

lemma deg_cut_out (h : Simple G) (hx : x ∉ S) :
    deg (cut G S) x = (nbr G x ∩ S).card := by
  rw [← card_nbr (h.sub (cut_sub _ _)), nbr_cut_out h hx]

lemma cut_card (h : Simple G) (S : Finset V) :
    (cut G S).card = ∑ x ∈ S, (nbr G x \ S).card := by
  rw [← sum_cut_deg]
  exact sum_congr rfl fun _ hx => deg_cut_in h hx

lemma cut_card_induced (h : Simple G) (hs : S ⊆ U) :
    (cut (induced G U) S).card = ∑ x ∈ S, (nbr G x ∩ (U \ S)).card := by
  rw [cut_card (h.induced U)]
  refine sum_congr rfl fun x hx => ?_
  rw [nbr_induced G (hs hx)]
  congr 1
  ext
  simp [and_assoc]

end

end SpectralFactors
