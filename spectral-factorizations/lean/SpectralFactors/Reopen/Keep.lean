module

public import SpectralFactors.Reopen.Skeleton

@[expose] public section

/-! Shortening a matching on a union of blocks preserves even deficiency. -/

namespace SpectralFactors.Reopen

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] {H : Edges V} {Z : Finset V} {x : V}

@[simp] lemma mem_missing : x ∈ missing H ↔ deg H x = 0 := by simp [missing]

lemma keep_sub (H : Edges V) (Z : Finset V) : keep H Z ⊆ H := induced_sub _ _

lemma missing_keep (h : ∀ e ∈ H, ∀ x ∈ e, x ∈ Z → e ⊆ Z) :
    missing (keep H Z) = Z ∪ missing H := by
  ext x
  rw [mem_union,mem_missing,mem_missing]
  by_cases hx : x ∈ Z
  · have hh : x ∉ univ \ Z := by simp [hx]
    simp [keep,hx,deg_zero (induced_carried H _) hh]
  have he : starAt (keep H Z) x = starAt H x := by
    ext e
    simp only [keep,mem_star,mem_induced]
    constructor
    · tauto
    rintro ⟨he,hx'⟩
    refine ⟨⟨he,?_⟩,hx'⟩
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ _,fun h' => hx (h e he y hy h' hx')⟩
  simp [deg,he,hx]

lemma missing_card (hs : Simple H) (hd : ∀ x, deg H x ≤ 1) :
    (missing H).card + 2*H.card = Fintype.card V := by
  have hh (x : V) (_ : x ∈ (univ : Finset V)) :
      (if deg H x = 0 then 1 else 0) + deg H x = 1 := by
    have := hd x
    split <;> omega
  have ht := sum_congr rfl hh
  rw [sum_add_distrib,← sum_filter,hs.sum_eq (carried_univ _)] at ht
  simpa [missing] using ht

lemma even_missing (hs : Simple H) (hd : ∀ x, deg H x ≤ 1) (hev : Even (Fintype.card V)) :
    Even (missing H).card := by
  have hc := missing_card hs hd
  obtain ⟨k,hk⟩ := hev
  exact ⟨k-H.card,by omega⟩

theorem keepStep : KeepStep := by
  intro V _ H Z hs hd hev h
  rw [← missing_keep h]
  exact ⟨fun _ => mem_missing,even_missing (hs.sub (keep_sub H Z))
    (fun x => (deg_mono (keep_sub _ _) x).trans (hd x)) hev⟩
end

end SpectralFactors.Reopen
