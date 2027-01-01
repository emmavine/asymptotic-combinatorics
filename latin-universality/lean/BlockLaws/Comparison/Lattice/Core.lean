module

public import BlockLaws.Comparison.Lattice.Classes
public import BlockLaws.Comparison.Lattice.Data
public import BlockLaws.Comparison.Lattice.Mass

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {n D i j k M m : ℕ} {A B : Array3 n D} {l : Mark D} {U W : Frame D}
    {s : Sizes i} {t : Sizes j} {u : Sizes k} {r e τ : ℝ} {S : Finset (Output D i j k)}

def IsCore (A : Array3 n D) (l : Mark D) (U W : Frame D)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (S : Finset (Output D i j k)) : Prop :=
  ∀ x, x ∈ S ↔ OnGrid U x ∧ OnGrid W x ∧ radiusSq A l s t u x ≤ (scale n^7)^2/4

theorem IsCore.swap (h : IsCore A l U W s t u S) (hg : gram A = gram B) :
    IsCore B l W U s t u S := by
  intro x
  rw [h x,radius_eq hg,and_left_comm]

theorem IsCore.local (h : IsCore A l U W s t u S) {x : Output D i j k} (hx : x ∈ S) :
    radiusSq A l s t u x ≤ (scale n^7)^2 := by
  exact ((h x).mp hx).2.2.trans (by linarith [sq_nonneg (scale n^7)])

theorem Data.core (d : Data A l U M s t u r e τ) (W : Frame D) :
    ∃ S, IsCore A l U W s t u S := by
  classical
  refine ⟨(support A i j k).filter (fun x =>
    OnGrid U x ∧ OnGrid W x ∧ radiusSq A l s t u x ≤ (scale n^7)^2/4),?_⟩
  intro x
  rw [mem_filter]
  exact ⟨And.right,fun hx => ⟨supported_of_pos
    (d.central _ hx.1 (hx.2.2.trans (by linarith [sq_nonneg (scale n^7)]))).1,hx⟩⟩

theorem IsCore.subset (h : IsCore A l U W s t u S) (d : Data A l U M s t u r e τ) :
    S ⊆ support A i j k := by
  intro x hx
  exact supported_of_pos (d.central x ((h x).mp hx).1 (h.local hx)).1

def Representatives.tiles (H : Representatives U W M m) (S : Finset (Output D i j k)) :
    Finset (Output D i j k) :=
  (S ×ˢ (univ : Finset (Profile m i j k))).image (fun p => p.1 + U.embed (H.shift p.2))

theorem Representatives.injective (H : Representatives U W M m)
    (h : IsCore A l U W s t u S) :
    Set.InjOn (fun p : Output D i j k × Profile m i j k => p.1 + U.embed (H.shift p.2))
      (↑(S ×ˢ (univ : Finset (Profile m i j k))) : Set (Output D i j k × Profile m i j k)) := by
  rintro ⟨x,f⟩ hx ⟨y,g⟩ hy he
  have hh := (h x).mp (mem_product.mp hx).1
  obtain ⟨h₁,h₂⟩ := H.separate hh.1 hh.2.1 ((h y).mp (mem_product.mp hy).1).2.1 he
  exact Prod.ext h₁ h₂

theorem Representatives.cover (H : Representatives U W M m)
    (h : IsCore A l U W s t u S) (d : Data A l U M s t u r e τ)
    (hscale : 3 ≤ scale n) (x : Output D i j k) (hx : x ∈ support A i j k)
    (hr : radiusSq A l s t u x ≤ (1/3*scale n^7)^2) : x ∈ H.tiles S := by
  have hx' := d.grid x hx
  obtain ⟨f,ha,hb⟩ := H.decompose hx'
  have hr' : radiusSq A l s t u x ≤ (scale n^7)^2 := by
    nlinarith [sq_nonneg (scale n^7)]
  have he := d.shift x hx' hr' _ (H.short f).neg
  rw [map_neg,← sub_eq_add_neg] at he
  have hy := (h _).mpr ⟨ha,hb,inner_radius hscale hr he⟩
  exact mem_image.mpr ⟨(x-U.embed (H.shift f),f),mem_product.mpr ⟨hy,mem_univ _⟩,
    sub_add_cancel _ _⟩

end
end BlockLaws.Comparison.Lattice
