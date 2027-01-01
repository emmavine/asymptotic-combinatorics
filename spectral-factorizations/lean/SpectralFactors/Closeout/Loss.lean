module

public import SpectralFactors.Closeout.Partition

@[expose] public section

/-! The changed crossing edges are paid for by the transfer and the final remainder. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

lemma unused_tail (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) (he : e ∈ f.J) (hi : e ∈ P i)
    (hn : e ∉ ordinary U D K i) : e ∈ rest G (ordinary U D K) := by
  refine mem_sdiff.mpr ⟨f.inJ he,?_⟩
  intro hc
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hc
  rcases mem_union.mp hj with hu|hw
  · exact disjoint_left.mp (distinct f) (h.internal.sub j hu) (f.subJ he)
  rcases mem_union.mp hw with hd|ht
  · exact disjoint_left.mp f.splitH he (ha.eligible.sub j hd)
  have heq : i = j := h.cross.unique i j e hi (mem_inter.mp (hk.inside j ht)).2
  exact hn (heq.symm ▸ hj)

lemma missing_sub (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) (i : I) :
    P i \ ordinary U D K i ⊆
      (original f P i \ D i) ∪ (rest G (ordinary U D K) ∩ P i) := by
  intro e he
  obtain ⟨hi,hn⟩ := mem_sdiff.mp he
  have hh := h.cross.sub i hi
  rw [← f.coverH] at hh
  rcases mem_union.mp hh with hj|hd
  · exact mem_union_right _ (mem_inter.mpr ⟨unused_tail h ha hk hj hi hn,hi⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hd,hi⟩,
    fun he => hn (mem_union_right _ (mem_union_left _ he))⟩)

lemma overlap_le {E : I → Edges V} (h : Transfer.Valid G E P) (T : Edges V) :
    (∑ i, ((T ∩ P i).card:ℝ)) ≤ T.card := by
  have he (i : I) : (T ∩ G) ∩ P i = T ∩ P i := by
    rw [inter_assoc,inter_eq_right.mpr (h.sub i)]
  have hh := (restrict_valid h (inter_subset_right : T ∩ G ⊆ G)).size
  simp_rw [he] at hh
  rw [← Nat.cast_sum,hh]
  exact Draw.real_card (card_le_card inter_subset_left)

lemma total_budget (h : Input f B U P) :
    (Fintype.card I:ℝ)*(2*budget R d (Fintype.card V)) =
      2*tiny R 52 * ((Fintype.card V:ℝ)*d) := by
  calc
    _ = 2*tiny R 52 * ((Fintype.card V:ℝ)*(per R d*rows R)) := by
      rw [h.rows,budget]
      ring
    _ = _ := by rw [f.scale.per_mul]

lemma loss (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) :
    (∑ i, ((P i \ ordinary U D K i).card:ℝ)) ≤
      2*tiny R 52 * ((Fintype.card V:ℝ)*d) + ((Fintype.card V:ℝ)*f.r₀)/2 := by
  let T := rest G (ordinary U D K)
  have hs : Simple T := f.simple.sub sdiff_subset
  have ht : (Fintype.card V:ℝ)*f.r₀ = 2*T.card := by
    exact_mod_cast hs.size (complement_piece h ha hk).1
  have hh (i : I) : ((P i \ ordinary U D K i).card:ℝ) ≤
      2*budget R d (Fintype.card V) + (T ∩ P i).card :=
    (Draw.real_card (card_le_card (missing_sub h ha hk i))).trans
      ((Transfer.union_bound _ _).trans (add_le_add (ha.loss i) le_rfl))
  apply (sum_le_sum (s:=univ) (fun i _ => hh i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,total_budget h]
  exact add_le_add le_rfl ((overlap_le h.cross T).trans_eq (by linarith only [ht]))

theorem assembly : Assembly := by
  intro V I _ _ _ G R d f B U P D K h ha hk
  exact ⟨_,partition_pieces h ha hk,loss h ha hk⟩
end

end SpectralFactors.Closeout
