module

public import SpectralFactors.Inventory.Adjust

@[expose] public section

/-! Joining the partitions without doubling the local error. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}

def glued (C Q : I → Edges V) (i : I) := C i ∪ Q i

lemma glued_valid (hc : f.Stock f.X B C) (hq : f.Stock f.Y B Q) :
    Valid f.F (eligibleF f.F B) (glued C Q) := by
  refine ⟨fun i => union_subset_union (hc.valid.sub i) (hq.valid.sub i),?_,?_,?_⟩
  · intro i
    exact union_subset ((hc.valid.allowed i).trans (cut_mono f.subXF _))
      ((hq.valid.allowed i).trans (cut_mono f.subYF _))
  · intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi⟩ := hc.valid.cover e he
      exact ⟨i,mem_union.mpr (.inl hi)⟩
    · obtain ⟨i,hi⟩ := hq.valid.cover e he
      exact ⟨i,mem_union.mpr (.inr hi)⟩
  · intro i j e hi hj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact hc.valid.unique i j e hi hj
    · exact (disjoint_left.mp f.splitF (hc.valid.sub i hi) (hq.valid.sub j hj)).elim
    · exact (disjoint_left.mp f.splitF (hc.valid.sub j hj) (hq.valid.sub i hi)).elim
    · exact hq.valid.unique i j e hi hj

lemma take_left (hc : f.Stock f.X B C) (hq : f.Stock f.Y B Q) (i : I) :
    f.X ∩ glued C Q i = C i := by
  ext e
  rw [mem_inter,glued,mem_union]
  exact ⟨fun h => h.2.resolve_right (fun h' =>
    disjoint_left.mp f.splitF h.1 (hq.valid.sub i h')),
    fun h => ⟨hc.valid.sub i h,.inl h⟩⟩

lemma take_right (hc : f.Stock f.X B C) (hq : f.Stock f.Y B Q) (i : I) :
    f.Y ∩ glued C Q i = Q i := by
  ext e
  rw [mem_inter,glued,mem_union]
  exact ⟨fun h => h.2.resolve_left (fun h' =>
    disjoint_left.mp f.splitF (hc.valid.sub i h') h.1),
    fun h => ⟨hq.valid.sub i h,.inr h⟩⟩

lemma load_split (b : V → Bool) (x : V) :
    f.loadF b x = f.local_sum f.X b x + f.local_sum f.Y b x := by
  unfold loadF local_sum starAt F
  rw [filter_union,sum_union (f.splitF.mono (filter_subset _ _) (filter_subset _ _))]

lemma load_zero {S : Finset V} (hs : Carried H S) (hx : x ∉ S) (b : V → Bool) :
    f.local_sum H b x = 0 := by
  have he : starAt H x = ∅ := card_eq_zero.mp (deg_zero hs hx)
  rw [local_sum,he,sum_empty]

structure Assigned (B : I → V → Bool) (C : I → Edges V) : Prop where
  valid : Valid f.F (eligibleF f.F B) C
  counts : ∀ i, (f.X ∩ C i).card = (f.Y ∩ C i).card + f.a*f.r
  degree : ∀ i x,
    |(deg (C i) x:ℝ) - f.loadF (B i) x / Scale.rows R| ≤ 2*capacity R d

theorem join (hc : f.Stock f.X B C) (hq : f.Stock f.Y B Q)
    (he : ∀ i, (C i).card = (Q i).card + f.a*f.r) : f.Assigned B (glued C Q) := by
  refine ⟨f.glued_valid hc hq,?_,?_⟩
  · intro i
    rw [f.take_left hc hq,f.take_right hc hq,he i]
  · intro i x
    rw [glued,deg_add (f.splitF.mono (hc.valid.sub i) (hq.valid.sub i)),f.load_split]
    by_cases hx : x ∈ f.A
    · have hh := f.mem_B.not.mpr (not_not.mpr hx)
      rw [deg_zero (f.carriesY.sub (hq.valid.sub i)) hh,Nat.add_zero,
        f.load_zero f.carriesY hh,add_zero]
      exact hc.approx i x
    · rw [deg_zero (f.carriesX.sub (hc.valid.sub i)) hx,Nat.zero_add,
        f.load_zero f.carriesX hx,zero_add]
      exact hq.approx i x

end Zero.Frame

end

end SpectralFactors
