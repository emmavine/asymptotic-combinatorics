module

public import BlockLaws.Comparison.Lattice.Short

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open Finset

noncomputable section

variable {D i j k M m : ℕ} {U W : Frame D} {x y : Output D i j k}

abbrev Profile (m i j k : ℕ) := Cell i j k → Fin m

theorem profile_count (m i j k : ℕ) : Fintype.card (Profile m i j k) = m ^ (i*j*k) := by
  simp [Profile,Cell,Fintype.card_fun,mul_assoc]

def Representatives.shift (H : Representatives U W M m) (f : Profile m i j k) :
    Output D i j k := assemble (fun b => H.rep (f b))

theorem Representatives.short (H : Representatives U W M m) (f : Profile m i j k) :
    Short M (H.shift f) := fun b => H.bound (f (cell b)) b.1.1

theorem Short.neg (hx : Short M x) : Short M (-x) := by
  intro b
  simp only [Pi.neg_apply,Int.cast_neg,abs_neg]
  exact hx b

/-- Subtract one representative per free cell. All class tests are applied
    before centering, to integral coordinates. -/
theorem Representatives.decompose (H : Representatives U W M m) (hx : OnGrid U x) :
    ∃ f : Profile m i j k, OnGrid U (x-U.embed (H.shift f)) ∧ OnGrid W (x-U.embed (H.shift f)) := by
  obtain ⟨v,rfl⟩ := hx
  choose f z hz using fun b => (H.classes (marks v b)).exists
  refine ⟨f,⟨v-H.shift f,map_sub _ _ _⟩,assemble z,?_⟩
  rw [← map_sub]
  exact marks_ext fun b => (hz b).symm

theorem Representatives.unique (H : Representatives U W M m) (v : Output D i j k)
    {f g : Profile m i j k} (hf : OnGrid W (U.embed v-U.embed (H.shift f)))
    (hg : OnGrid W (U.embed v-U.embed (H.shift g))) : f = g := by
  obtain ⟨z,hz⟩ := hf
  obtain ⟨w,hw⟩ := hg
  rw [← map_sub] at hz hw
  funext b
  exact (H.classes (marks v b)).unique
    ⟨marks z b,congrArg (fun t => marks t b) hz.symm⟩
    ⟨marks w b,congrArg (fun t => marks t b) hw.symm⟩

theorem Representatives.separate (H : Representatives U W M m)
    {f g : Profile m i j k} (hx : OnGrid U x) (hx' : OnGrid W x) (hy' : OnGrid W y)
    (he : x+U.embed (H.shift f) = y+U.embed (H.shift g)) : x = y ∧ f = g := by
  obtain ⟨v,rfl⟩ := hx
  have hf : OnGrid W (U.embed (v+H.shift f)-U.embed (H.shift f)) := by
    rwa [map_add,add_sub_cancel_right]
  have hg : OnGrid W (U.embed (v+H.shift f)-U.embed (H.shift g)) := by
    rwa [map_add,he,add_sub_cancel_right]
  have h := H.unique _ hf hg
  subst g
  exact ⟨add_right_cancel he,rfl⟩

end
end BlockLaws.Comparison.Lattice
