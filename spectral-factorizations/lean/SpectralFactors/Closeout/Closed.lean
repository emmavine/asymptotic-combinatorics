module

public import SpectralFactors.Closeout.Skeleton

@[expose] public section

/-! Cell restrictions preserve degrees when all neighbors stay in the cell. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V : Type} [Fintype V] {G H : Edges V} {A S T : Finset V}
    {x y : V} {b : V → Bool} {v : Bool}

def Stable (G : Edges V) (S : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, link x y ∈ G → x ∈ S → y ∈ S

lemma stable_same (hg : Simple G) (hs : G ⊆ same H b) (v : Bool) :
    Stable G (level b v) := by
  intro x y he hx
  have hn := hg.ne (mem_nbr.mpr he)
  exact mem_level.mpr (((same_link hn).mp (hs he)).2.symm.trans (mem_level.mp hx))

lemma common_bit (hg : Simple G) (hs : G ⊆ same H b) {e : Finset V} (he : e ∈ G) :
    ∃ v, e ⊆ level b v := by
  obtain ⟨x,y,h,rfl⟩ := hg.pair he
  exact ⟨b x,link_subset.mpr ⟨mem_level.mpr rfl,stable_same hg hs _ he (mem_level.mpr rfl)⟩⟩

lemma bit_unique (hg : Simple G) {e : Finset V} (he : e ∈ G)
    {w : Bool} (hv : e ⊆ level b v) (hw : e ⊆ level b w) : v = w := by
  obtain ⟨x,y,_,rfl⟩ := hg.pair he
  exact (mem_level.mp (link_subset.mp hv).1).symm.trans (mem_level.mp (link_subset.mp hw).1)

lemma Stable.inter (h : Stable G S) (h' : Stable G T) : Stable G (S ∩ T) := by
  intro x y he hx
  exact mem_inter.mpr ⟨h he (mem_inter.mp hx).1,h' he (mem_inter.mp hx).2⟩

lemma Stable.restrict (h : Stable G S) (hg : Simple G) (hx : x ∈ S) :
    deg (induced G S) x = deg G x := by
  rw [deg_induced hg hx,inter_eq_left.mpr (show nbr G x ⊆ S from
    fun _ hy => h (mem_nbr.mp hy) hx),card_nbr hg]

lemma Stable.sum (h : Stable G S) (hg : Simple G) (T : Finset V) :
    (∑ x ∈ T, valence (induced G S) x) = ∑ x ∈ T ∩ S, valence G x := by
  have he (x : V) :
      valence (induced G S) x = if x ∈ S then valence G x else 0 := by
    by_cases hx : x ∈ S
    · simp [hx,valence,h.restrict hg hx]
    simp [hx,valence,deg_zero (induced_carried G S) hx]
  simp_rw [he]
  rw [← sum_filter]
  congr 1

lemma cell_stable {R d : ℕ} (f : Zero.Frame G R d) (c : V → Bool)
    (hj : H ⊆ f.J) (hh : H ⊆ same f.H c) (a v : Bool) :
    Stable H (level f.b a ∩ level c v) := by
  have hs := f.simple.sub (hj.trans f.inJ)
  exact (stable_same hs hj _).inter (stable_same hs hh _)
end

end SpectralFactors.Closeout
