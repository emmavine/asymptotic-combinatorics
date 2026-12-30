module

public import PerfectCovers.Rounding.Translate

@[expose] public section

/-! Saturation by the dense set gives simultaneous closure and separation. -/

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

theorem quotient (hw : faithful L (16*P) w) :
    ∃ a : Point n, faithful L (4*P) a ∧ Rays (6802*P) w a := by
  obtain ⟨b,hb,c,hc,h⟩ := d.intersection hw
  have hh := h.symm.trans (d.close c hc)
  have he := hh.mul_right (spin_flat b).conj
  rw [mul_assoc w,(spin_flat b).mul_conj,mul_one] at he
  refine ⟨spin c * conjugate (spin b),((d.unit c hc).mul (d.unit b hb).conj).mono
    (by linarith),he.mono (by linarith)⟩

theorem approximate (hw : faithful L (16*P) w) :
    ∃ p ∈ core L A P, ∃ a : Point n, Rays (400*P) (scaled p) a ∧ Rays (6802*P) w a := by
  obtain ⟨a,ha,hu⟩ := d.quotient hw
  obtain ⟨p,hp,he⟩ := d.nearby _ (by linarith [d.pos]) (by linarith [d.pos]) _ ha
  have ht := he.mono (by linarith : 100*(4*P) ≤ 400*P)
  exact ⟨p,mem_filter.mpr ⟨hp,a,ha,ht⟩,a,ht,hu⟩

theorem close_family (s : ↥(core L A P) → Point n)
    (hs : ∀ g, faithful L (4*P) (s g) ∧ Rays (400*P) (scaled g.val) (s g)) :
    ClosedFamily L P s := by
  refine ⟨d.pos,fun g => (hs g).1,?_,?_⟩
  · intro g h hgh
    have hr := ((hs g).2.trans hgh).trans (hs h).2.symm
    exact Subtype.ext (d.separate _ (mem_filter.mp g.property).1 _ (mem_filter.mp h.property).1 _
      (by linarith [d.large,d.pos]) hr)
  intro w hw
  obtain ⟨p,hp,a,he,hu⟩ := d.approximate hw
  let g : ↥(core L A P) := ⟨p,hp⟩
  have hr := (((hs g).2.symm.trans he).trans hu.symm)
  exact ⟨g,hr.mono (by linarith [d.pos])⟩

end Pool

theorem closure_step : ClosureStep := by
  intro n L A B P d
  let H := ↥(core L A P)
  have ht (g : H) :
      ∃ s, faithful L (4*P) s ∧ Rays (400*P) (scaled g.val) s :=
    (mem_filter.mp g.property).2
  choose s hs using ht
  refine ⟨H,inferInstance,Subtype.val,s,Subtype.val_injective,?_,?_,
    fun g => (hs g).2,d.close_family s hs⟩
  · exact fun g => (mem_filter.mp g.property).1
  exact fun b hb => ⟨⟨b,d.member hb⟩,rfl⟩

end

end PerfectCovers.Half.Round
