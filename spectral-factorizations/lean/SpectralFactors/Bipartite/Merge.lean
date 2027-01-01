module

public import SpectralFactors.Bipartite.Coloring
public import SpectralFactors.Bipartite.Skeleton

@[expose] public section

/-! The colors allocated to each index recover the entire partition. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V I : Type} {G : Edges V} {d : ℕ} {r : I → ℕ} {ℱ : Finset (I → Edges V)}
    {F : I → Edges V}

abbrev PaletteIndex (r : I → ℕ) := Σ i, Fin (r i)

lemma palette_index [Fintype I] (hr : (∑ i, r i) = d) :
    Nonempty (Fin d ≃ PaletteIndex r) := by
  apply Fintype.card_eq.mp
  simp [PaletteIndex,hr]

def flatten (b : Fin d ≃ PaletteIndex r) (P : Palettes F r) (i : Fin d) : Edges V :=
  (P (b i).1).val (b i).2

lemma flatten_symm (b : Fin d ≃ PaletteIndex r) (P : Palettes F r) (i : I) (j : Fin (r i)) :
    flatten b P (b.symm ⟨i,j⟩) = (P i).val j := by
  unfold flatten
  rw [b.apply_symm_apply]

lemma index_unique (h : Partition G r F) (P : Palettes F r) {e : Finset V} (he : e ∈ G)
    {u v : PaletteIndex r}
    (hu : e ∈ (P u.1).val u.2) (hv : e ∈ (P v.1).val v.2) : u = v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  have hik := (h.2 e he).unique (((P i).property.1 j).1 hu) (((P k).property.1 l).1 hv)
  subst k
  have hjl : j = l := ((P i).property.2 e (((P i).property.1 j).1 hu)).unique hu hv
  rw [hjl]

lemma flatten_valid (b : Fin d ≃ PaletteIndex r) (h : Partition G r F)
    (P : Palettes F r) : Factorization G d (flatten b P) := by
  constructor
  · intro j
    have hh := (P (b j).1).property.1 (b j).2
    exact ⟨hh.1.trans (h.1 (b j).1).1,hh.2⟩
  intro e he
  obtain ⟨i,hi,_⟩ := h.2 e he
  obtain ⟨j,hj,_⟩ := (P i).property.2 e hi
  refine ⟨b.symm ⟨i,j⟩,by simpa only [flatten_symm] using hj,?_⟩
  intro k hk
  apply b.injective
  rw [b.apply_symm_apply]
  exact index_unique h P he (u := b k) (v := ⟨i,j⟩) hk hj

lemma flatten_recovers (b : Fin d ≃ PaletteIndex r) (P : Palettes F r) (i : I) :
    univ.biUnion (fun j => flatten b P (b.symm ⟨i,j⟩)) = F i := by
  simp_rw [flatten_symm]
  exact coloring_union (P i)

lemma flatten_inj (b : Fin d ≃ PaletteIndex r) :
    Function.Injective (flatten (F := F) b) := by
  intro P Q he
  funext i
  apply Subtype.ext
  funext j
  rw [← flatten_symm b P,← flatten_symm b Q,he]

def join (b : Fin d ≃ PaletteIndex r) (h : ∀ F ∈ ℱ, Partition G r F)
    (T : Σ F : ↥ℱ, Palettes F.val r) : Coloring G d :=
  ⟨flatten b T.2,flatten_valid b (h _ T.1.property) T.2⟩

lemma join_inj (b : Fin d ≃ PaletteIndex r) (h : ∀ F ∈ ℱ, Partition G r F) :
    Function.Injective (join b h) := by
  rintro ⟨F,P⟩ ⟨F',Q⟩ he
  have he' : flatten b P = flatten b Q := congrArg Subtype.val he
  have hf : F = F' := by
    apply Subtype.ext
    funext i
    rw [← flatten_recovers b P i,← flatten_recovers b Q i, he']
  subst F'
  rw [flatten_inj b he']

theorem merge : Merge := by
  intro V I _ _ G d r ℱ hr h
  obtain ⟨b⟩ := palette_index hr
  have hi := Fintype.card_le_of_injective (join b h) (join_inj b h)
  rw [coloring_card,sigma_sum ℱ (fun F => Palettes F r)] at hi
  simpa only [palette_card] using hi

end

end SpectralFactors.Bipartite
