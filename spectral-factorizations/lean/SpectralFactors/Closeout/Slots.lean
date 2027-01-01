module

public import SpectralFactors.Closeout.Parts

@[expose] public section

/-! Initial and admissible partitions of the oriented bridge set. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}
    {W : I × Bool → Edges V} {s t : I × Bool}

def pool (f : Zero.Frame G R d) := Core.bridge G f.A f.b

def slots (f : Zero.Frame G R d) (B : I → V → Bool) (s : I × Bool) :=
  E f B s.1 s.2

def start (f : Zero.Frame G R d) (B : I → V → Bool) (P : I → Edges V) (s : I × Bool) :=
  slots f B s ∩ P s.1

abbrev Admissible (f : Zero.Frame G R d) (B : I → V → Bool) (W : I × Bool → Edges V) :=
  Transfer.Valid (pool f) (slots f B) W

lemma pool_sub (f : Zero.Frame G R d) : pool f ⊆ f.D := Core.bridge_sub _ _ _

lemma pool_simple (f : Zero.Frame G R d) : Simple (pool f) :=
  f.simple.sub (Core.bridge_in _ _ _)

lemma start_valid (h : Input f B U P) : Admissible f B (start f B P) := by
  refine ⟨fun _ => inter_subset_left.trans (induced_sub _ _),
    fun _ => inter_subset_left,?_,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := h.cross.cover e (f.subD (pool_sub f he))
    obtain ⟨v,hv⟩ := common_bit (f.simple.sub ((h.cross.sub i).trans f.subH))
      (h.cross.allowed i) hi
    exact ⟨(i,v),mem_inter.mpr ⟨mem_induced.mpr ⟨he,hv⟩,hi⟩⟩
  rintro ⟨i,v⟩ ⟨j,w⟩ e hi hj
  obtain ⟨hi,hp⟩ := mem_inter.mp hi
  obtain ⟨hj,hq⟩ := mem_inter.mp hj
  have he : i = j := h.cross.unique _ _ _ hp hq
  subst j
  have hh : v = w := bit_unique (pool_simple f) (mem_induced.mp hi).1
    (mem_induced.mp hi).2 (mem_induced.mp hj).2
  rw [hh]

def fused (W : I × Bool → Edges V) (i : I) := W (i,true) ∪ W (i,false)

lemma mem_fused : e ∈ fused W i ↔ ∃ v, e ∈ W (i,v) := by
  rw [fused,mem_union]
  refine ⟨fun h => h.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩),?_⟩
  rintro ⟨v,hv⟩
  cases v
  · exact .inr hv
  · exact .inl hv

lemma slot_same (hw : Admissible f B W) (s : I × Bool) :
    W s ⊆ same f.H (B s.1) := by
  intro e he
  have hv : e ⊆ level (B s.1) s.2 := (mem_induced.mp (hw.allowed _ he)).2
  have hH := f.subD (pool_sub f (hw.sub _ he))
  obtain ⟨x,y,h,rfl⟩ := (pool_simple f).pair (hw.sub _ he)
  obtain ⟨hx,hy⟩ := link_subset.mp hv
  exact (same_link h).mpr ⟨hH,(mem_level.mp hx).trans (mem_level.mp hy).symm⟩

lemma fused_valid (hw : Admissible f B W) :
    Transfer.Valid (pool f) (fun i => same f.H (B i)) (fused W) := by
  refine ⟨fun i => union_subset (hw.sub _) (hw.sub _),
    fun i => union_subset (slot_same hw _) (slot_same hw _),?_,?_⟩
  · intro e he
    obtain ⟨⟨i,v⟩,hi⟩ := hw.cover e he
    exact ⟨i,mem_fused.mpr ⟨v,hi⟩⟩
  intro i j e hi hj
  obtain ⟨v,hv⟩ := mem_fused.mp hi
  obtain ⟨w,hw'⟩ := mem_fused.mp hj
  exact congrArg Prod.fst (hw.unique _ _ e hv hw')

lemma fused_slot (hw : Admissible f B W) (i : I) (v : Bool) :
    induced (fused W i) (level (B i) v) = W (i,v) := by
  ext e
  rw [mem_induced,mem_fused]
  constructor
  · rintro ⟨⟨w,hw'⟩,hv⟩
    have hh : w = v := bit_unique (pool_simple f) (hw.sub _ hw')
      (mem_induced.mp (hw.allowed _ hw')).2 hv
    rwa [← hh]
  exact fun h => ⟨⟨v,h⟩,(mem_induced.mp (hw.allowed _ h)).2⟩

lemma fused_start (h : Input f B U P) (i : I) :
    fused (start f B P) i = pool f ∩ P i := by
  ext e
  rw [mem_fused,mem_inter]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨(start_valid h).sub _ hv,(mem_inter.mp hv).2⟩
  rintro ⟨he,hi⟩
  obtain ⟨v,hv⟩ := common_bit (f.simple.sub ((h.cross.sub i).trans f.subH))
    (h.cross.allowed i) hi
  exact ⟨v,mem_inter.mpr ⟨mem_induced.mpr ⟨he,hv⟩,hi⟩⟩
end

end SpectralFactors.Closeout
