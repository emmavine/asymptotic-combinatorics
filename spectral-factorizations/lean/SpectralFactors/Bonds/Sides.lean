module

public import SpectralFactors.Vertex.Sample
public import SpectralFactors.Restriction.Size

@[expose] public section

/-! Supports of edge-sampling tests indexed by connected sets. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real

namespace Bonds

variable {P : FinProd} {r : ℝ}
variable {V : Type} [Fintype V] {G : Edges V} {U T S : Finset V} {d j : ℕ}
variable {R : Sample P (Finset V)}

lemma cut_sel (R : Sample P (Finset V)) (G : Edges V) (S : Finset V) (ω : P.Outcome) :
    cut (R.sel G ω) S = R.sel (cut G S) ω := by
  ext e
  simp only [mem_cut, Sample.mem_sel]
  tauto

lemma star_sel (R : Sample P (Finset V)) (G : Edges V) (x : V) (ω : P.Outcome) :
    starAt (R.sel G ω) x = R.sel (starAt G x) ω := by
  rw [← cut_singleton,← cut_singleton,cut_sel]

lemma cut_size (hd : ∀ x, deg G x ≤ d) (S : Finset V) :
    (R.uses (cut G S)).card ≤ d*S.card := by
  refine (R.uses_card _).trans ((deg_le_cut_sum _ _).trans ?_)
  exact (sum_le_sum (s:=S) (fun x _ => hd x)).trans_eq (by simp [Nat.mul_comm])

def ends (G : Edges V) (R : Sample P (Finset V)) (i : P.ι) :=
  (R.bag G i).biUnion id

lemma ends_size (hg : Simple G) (hb : ∀ i, (R.bag G i).card ≤ 2) (i : P.ι) :
    (ends G R i).card ≤ 4 := by
  refine card_biUnion_le.trans ?_
  have h : ∀ e ∈ R.bag G i, (id e).card ≤ 2 :=
    fun e he => (hg _ (R.bag_sub G i he)).le
  exact (sum_le_sum h).trans (by simpa using Nat.mul_le_mul_right 2 (hb i))

def sides (G : Edges V) (U : Finset V) (j : ℕ) :=
  U.powerset.filter fun S => S.card = j ∧ S.card ≤ (U \ S).card ∧ Joined (nbr G) S

lemma mem_sides : S ∈ sides G U j ↔
    S ⊆ U ∧ S.card = j ∧ S.card ≤ (U \ S).card ∧ Joined (nbr G) S := by
  simp [sides]

lemma cut_count (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hd1 : 1 ≤ d)
    (hb : ∀ i, (R.bag G i).card ≤ 2) (hj : 1 ≤ j) (i : P.ι) :
    ((sides G U j).filter (fun S => i ∈ R.uses (cut G S))).card ≤ ((d+1)^10)^j := by
  have h4 : 4 ≤ (d+1)^3*j := by
    exact (show 4 ≤ (2:ℕ)^3 by decide).trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.le_mul_of_pos_right _ hj))
  refine Restrict.rank_count hg hd hd1 hj _ _ ((ends_size hg hb i).trans h4) ?_
  intro S hs
  obtain ⟨hs,hi⟩ := mem_filter.mp hs
  obtain ⟨_,hc,_,hj'⟩ := mem_sides.mp hs
  refine ⟨hc,hj'.mono ?_,?_⟩
  · intro x y hy
    exact Trees.ball_cat (Trees.neighbor hy)
      (Trees.ball_cat (Trees.center G y) (Trees.center G y))
  · obtain ⟨e,he,hi⟩ := mem_image.mp hi
    obtain ⟨hG,hn⟩ := mem_cut.mp he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ S).card by omega)
    exact ⟨x,mem_biUnion.mpr ⟨e,R.mem_bag.mpr ⟨hG,hi⟩,(mem_inter.mp hx).1⟩,(mem_inter.mp hx).2⟩

lemma star_count (hg : Simple G) (hb : ∀ i, (R.bag G i).card ≤ 2)
    (U : Finset V) (i : P.ι) :
    (U.filter (fun x => i ∈ R.uses (starAt G x))).card ≤ 4 := by
  refine le_trans (card_le_card ?_) (ends_size hg hb i)
  intro x hx
  obtain ⟨e,he,hi⟩ := mem_image.mp (mem_filter.mp hx).2
  obtain ⟨he,hx⟩ := mem_star.mp he
  exact mem_biUnion.mpr ⟨e,R.mem_bag.mpr ⟨he,hi⟩,hx⟩

end Bonds

end

end SpectralFactors
