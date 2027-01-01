module

public import SpectralFactors.Closeout.Slots
public import SpectralFactors.Closeout.Charges

@[expose] public section

/-! Replace the bridge part of each row and compute its new charge. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}
    {W : I × Bool → Edges V} {s t : I × Bool}

def fixed (f : Zero.Frame G R d) (P : I → Edges V) (i : I) := (f.D \ pool f) ∩ P i

def moved (f : Zero.Frame G R d) (P : I → Edges V) (W : I × Bool → Edges V) (i : I) :=
  fixed f P i ∪ fused W i

lemma valid_union {H : Edges V} {A : I → Edges V} (hd : Disjoint G H)
    (hp : Transfer.Valid G A P) (hu : Transfer.Valid H A U) :
    Transfer.Valid (G ∪ H) A (fun i => P i ∪ U i) := by
  refine ⟨fun i => union_subset_union (hp.sub i) (hu.sub i),
    fun i => union_subset (hp.allowed i) (hu.allowed i),?_,?_⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi⟩ := hp.cover e he
      exact ⟨i,mem_union_left _ hi⟩
    obtain ⟨i,hi⟩ := hu.cover e he
    exact ⟨i,mem_union_right _ hi⟩
  intro i j e hi hj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hp.unique i j e hi hj
  · exact (disjoint_left.mp hd (hp.sub i hi) (hu.sub j hj)).elim
  · exact (disjoint_left.mp hd (hp.sub j hj) (hu.sub i hi)).elim
  · exact hu.unique i j e hi hj

lemma moved_valid (h : Input f B U P) (hw : Admissible f B W) : Eligible f B (moved f P W) := by
  have hh := valid_union (sdiff_disjoint : Disjoint (f.D \ pool f) (pool f))
    (restrict_valid h.cross (sdiff_subset.trans f.subD)) (fused_valid hw)
  rw [sdiff_union_of_subset (pool_sub f)] at hh
  exact hh

lemma moved_start (h : Input f B U P) : moved f P (start f B P) = original f P := by
  funext i
  rw [moved,fused_start h]
  ext e
  have hh : e ∈ pool f → e ∈ f.D := fun he => pool_sub f he
  simp only [fixed,original,mem_union,mem_inter,mem_sdiff]
  tauto

lemma charge_fused (hw : Admissible f B W) (i : I) (v : Bool) :
    imbalance f.A (cell f B i true v) (valence (fused W i)) = (W (i,v)).card := by
  have hv := fused_valid hw
  have hs := (pool_simple f).sub (hv.sub i)
  have hc := stable_same hs (hv.allowed i) v
  rw [cell,← charge_restrict hs hc,fused_slot hw]
  exact charge_bridge f (hw.sub _)

lemma charge_moved (hw : Admissible f B W) (U P : I → Edges V) (i : I) (v : Bool) :
    imbalance f.A (cell f B i true v) (need f U (moved f P W) i) =
    imbalance f.A (cell f B i true v) (need f U (fixed f P) i) - (W (i,v)).card := by
  have hd : Disjoint (fixed f P i) (fused W i) :=
    sdiff_disjoint.mono inter_subset_left ((fused_valid hw).sub i)
  have he : need f U (moved f P W) i =
      fun x => need f U (fixed f P) i x - valence (fused W i) x := by
    funext x
    rw [need,need,moved,valence_add hd]
    ring
  rw [he,imbalance_sub,charge_fused hw]
end

end SpectralFactors.Closeout
