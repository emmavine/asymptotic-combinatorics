module

public import PerfectCovers.Rounding.Skeleton
public import PerfectCovers.Rounding.Faithful

@[expose] public section

/-! Distinct translates have distinct rounded representatives, forcing an intersection. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

namespace Pool

variable (d : Pool L A B P)

include d

theorem member {b : Point n} (hb : b ∈ B) : b ∈ core L A P := by
  refine mem_filter.mpr ⟨d.subset hb,spin b,(d.unit b hb).mono ?_,(d.close b hb).mono ?_⟩
  all_goals linarith [d.pos]

theorem translate {b : Point n} (hw : faithful L (16*P) w) (hb : b ∈ B) :
    ∃ p ∈ A, Rays (3400*P) (scaled p) (w*spin b) := by
  have hh : faithful L (34*P) (w*spin b) := (hw.mul (d.unit b hb)).mono (by linarith)
  rw [show 3400*P = 100*(34*P) by ring]
  exact d.nearby _ (by linarith [d.pos]) le_rfl _ hh

theorem translate_injective {b c p : Point n} (hw : flat w) (hb : b ∈ B) (hc : c ∈ B)
    (h1 : Rays (3400*P) (scaled p) (w*spin b))
    (h2 : Rays (3400*P) (scaled p) (w*spin c)) : b = c := by
  have hh := (h1.symm.trans h2).cancel_left hw
  have hr := ((d.close b hb).trans hh).trans (d.close c hc).symm
  exact d.separate _ (d.subset hb) _ (d.subset hc) _ (by linarith [d.large,d.pos]) hr

theorem intersection (hw : faithful L (16*P) w) :
    ∃ b ∈ B, ∃ c ∈ B, Rays (3400*P) (scaled c) (w*spin b) := by
  have hh (b : B) := d.translate hw b.property
  choose f hf he using hh
  have hi : Function.Injective f := by
    intro b c h
    have hu := he b
    rw [h] at hu
    exact Subtype.ext (d.translate_injective hw.1 b.property c.property hu (he c))
  let D := univ.image f
  have hs : D ⊆ A := by
    intro p hp
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    exact hf b
  have hd : D.card = B.card := by
    rw [show D = univ.image f from rfl,card_image_of_injective _ hi,card_univ,
      Fintype.card_coe]
  have hm : (B ∩ D).Nonempty := by
    have h1 := card_le_card (union_subset d.subset hs)
    have h2 := card_union_add_card_inter B D
    have h3 := d.many
    rw [← card_pos]
    omega
  obtain ⟨c,hc⟩ := hm
  obtain ⟨b,_,hb⟩ := mem_image.mp (mem_inter.mp hc).2
  exact ⟨b,b.property,c,(mem_inter.mp hc).1,hb ▸ he b⟩

end Pool

end

end PerfectCovers.Half.Round
