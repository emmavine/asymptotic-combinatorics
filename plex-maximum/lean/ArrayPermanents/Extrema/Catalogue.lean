module

public import ArrayPermanents.Extrema.Faithful

@[expose] public section

/-! A finite abelian group of rounded phases. Adapted from PerfectCovers.Rounding.Translate, Closure and Algebra. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {r n : ℕ} {L : Weights r n} {u v w z : Point r n}
  {A B : Finset (Point r n)} {K M N P R δ ε : ℝ}

/-- The set B is large inside A and a translate of B can be rounded back into A. -/
structure Pool (L : Weights r n) (A B : Finset (Point r n)) (P : ℝ) : Prop where
  pos : 0 < P
  large : 2000000*P < n
  many : A.card < 2*B.card
  subset : B ⊆ A
  unit : ∀ b ∈ B, faithful L P (spin b)
  close : ∀ b ∈ B, Rays P b (spin b)
  separate : ∀ u ∈ A, ∀ v ∈ A, ∀ R : ℝ, R < n → Rays R (u) (v) → u = v
  nearby : ∀ R : ℝ, 0 < R → R ≤ 34*P → ∀ w, faithful L R w →
    ∃ p ∈ A, Rays (100*R) (p) w

/-- All representatives that can be obtained from a small-error flat point. -/
def core (L : Weights r n) (A : Finset (Point r n)) (P : ℝ) : Finset (Point r n) :=
  A.filter fun p => ∃ a, faithful L (4*P) a ∧ Rays (400*P) (p) a

/-- An abstract collection of separated spins closed up to an explicit squared distance. -/
structure ClosedFamily {H : Type} (L : Weights r n) (P : ℝ) (s : H → Point r n) : Prop where
  pos : 0 < P
  good : ∀ g, faithful L (4*P) (s g)
  unique : ∀ g h, Rays (16*(20000*P)) (s g) (s h) → g = h
  approx : ∀ w, faithful L (16*P) w → ∃ g, Rays (20000*P) (s g) w

namespace Pool

variable (d : Pool L A B P)

include d

theorem member {b : Point r n} (hb : b ∈ B) : b ∈ core L A P := by
  refine mem_filter.mpr ⟨d.subset hb,spin b,(d.unit b hb).mono ?_,(d.close b hb).mono ?_⟩
  all_goals linarith [d.pos]

theorem translate {b : Point r n} (hw : faithful L (16*P) w) (hb : b ∈ B) :
    ∃ p ∈ A, Rays (3400*P) (p) (w*spin b) := by
  have hh : faithful L (34*P) (w*spin b) := (hw.mul (d.unit b hb)).mono (by linarith)
  rw [show 3400*P = 100*(34*P) by ring]
  exact d.nearby _ (by linarith [d.pos]) le_rfl _ hh

theorem translate_injective {b c p : Point r n} (hw : flat w) (hb : b ∈ B) (hc : c ∈ B)
    (h1 : Rays (3400*P) (p) (w*spin b))
    (h2 : Rays (3400*P) (p) (w*spin c)) : b = c := by
  have hh := (h1.symm.trans h2).cancel_left hw
  have hr := ((d.close b hb).trans hh).trans (d.close c hc).symm
  exact d.separate _ (d.subset hb) _ (d.subset hc) _ (by linarith [d.large,d.pos]) hr

theorem intersection (hw : faithful L (16*P) w) :
    ∃ b ∈ B, ∃ c ∈ B, Rays (3400*P) (c) (w*spin b) := by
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

theorem quotient (hw : faithful L (16*P) w) :
    ∃ a : Point r n, faithful L (4*P) a ∧ Rays (6802*P) w a := by
  obtain ⟨b,hb,c,hc,h⟩ := d.intersection hw
  have hh := h.symm.trans (d.close c hc)
  have he := hh.mul_right (spin_flat b).conj
  rw [mul_assoc w,(spin_flat b).mul_conj,mul_one] at he
  refine ⟨spin c * conjugate (spin b),((d.unit c hc).mul (d.unit b hb).conj).mono
    (by linarith),he.mono (by linarith)⟩

theorem approximate (hw : faithful L (16*P) w) :
    ∃ p ∈ core L A P, ∃ a : Point r n, Rays (400*P) (p) a ∧ Rays (6802*P) w a := by
  obtain ⟨a,ha,hu⟩ := d.quotient hw
  obtain ⟨p,hp,he⟩ := d.nearby _ (by linarith [d.pos]) (by linarith [d.pos]) _ ha
  have ht := he.mono (by linarith : 100*(4*P) ≤ 400*P)
  exact ⟨p,mem_filter.mpr ⟨hp,a,ha,ht⟩,a,ht,hu⟩

theorem close_family (s : ↥(core L A P) → Point r n)
    (hs : ∀ g, faithful L (4*P) (s g) ∧ Rays (400*P) g.val (s g)) :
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


theorem ClosedFamily.group {H : Type} {s : H → Point r n} (d : ClosedFamily L P s) :
    ∃ _ : AddCommGroup H, ∀ g h : H, Rays (20000*P) (s (g+h)) (s g * s h) := by
  have hp := d.pos
  obtain ⟨e,he⟩ := d.approx 1 (faithful.one _ (by positivity))
  have hi (g : H) := d.approx (conjugate (s g))
    ((d.good g).conj.mono (by linarith))
  have hm (g h : H) := d.approx (s g * s h)
    (((d.good g).mul (d.good h)).mono (by linarith))
  choose inv hinv using hi
  choose op hop using hm
  have ha : Operations s (20000*P) e inv op :=
    ⟨fun g => (d.good g).1,by positivity,d.unique,he,hinv,hop⟩
  exact ha.group

structure Catalogue {H : Type} [AddCommGroup H] (L : Weights r n) (A B : Finset (Point r n))
    (M : ℝ) (p s : H → Point r n) : Prop where
  inj : Function.Injective p
  mem : ∀ g, p g ∈ A
  covers : ∀ b ∈ B, ∃ g, p g = b
  good : ∀ g, faithful L M (s g)
  close : ∀ g, Rays M (p g) (s g)
  mul : ∀ g h, Rays M (s (g+h)) (s g * s h)

theorem Pool.catalogue (d : Pool L A B P) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (p s : H → Point r n),
      Catalogue L A B (20000*P) p s := by
  let H := ↥(core L A P)
  have ht (g : H) :
      ∃ s, faithful L (4*P) s ∧ Rays (400*P) g.val s :=
    (mem_filter.mp g.property).2
  choose s hs using ht
  have hc := d.close_family s hs
  obtain ⟨inst,hg⟩ := hc.group
  let _ : AddCommGroup H := inst
  refine ⟨H,inst,inferInstance,Subtype.val,s,Subtype.val_injective,?_,?_,?_,?_,hg⟩
  · exact fun g => (mem_filter.mp g.property).1
  · exact fun b hb => ⟨⟨b,d.member hb⟩,rfl⟩
  · exact fun g => ((hs g).1).mono (by linarith [d.pos])
  exact fun g => ((hs g).2).mono (by linarith [d.pos])

end

end ArrayPermanents.Extrema
