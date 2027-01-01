module

public import SpectralFactors.Pulse.Sum

@[expose] public section

/-! Testing a fixed edge across many independent rows. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

variable (R : Survey P I A B k p η) (h : Margin p η)

def lane (R : Survey P I A B k p η) (e : Finset V) (i : I) := e.image (R.key i)

lemma lane_eq (e : Finset V) (i : I) : lane R e i = support (row R h i) e := by
  ext c
  simp [lane,support,row,eq_comm]

lemma lane_once (e : Finset V) (c : P.ι) :
    Blocks.freq univ (lane R e) c ≤ 1 := by
  let T := univ.filter (fun i => c ∈ lane R e i)
  have hc : T.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hi).2
    obtain ⟨y,_,hy⟩ := mem_image.mp (mem_filter.mp hj).2
    exact R.line i j x y (hx.trans hy.symm)
  change (T.card : ℝ) ≤ 1
  exact_mod_cast hc

lemma lane_size (e : Finset V) (i : I) : (lane R e i).card ≤ e.card := card_image_le

lemma lane_count (hd : ∀ x, deg G x ≤ d) (hB : B ≤ d) (c : P.ι) :
    (G.filter (fun e => c ∈ univ.biUnion (lane R e))).card ≤ 4*(d*d) := by
  let T := G.filter (fun e => c ∈ univ.biUnion (lane R e))
  by_cases hn : T.Nonempty
  · obtain ⟨e,he⟩ := hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp he).2
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    let U := univ.filter (fun y => R.key i y = c)
    have hs : T ⊆ U.biUnion (starAt G) := by
      intro f hf
      obtain ⟨hf,hu⟩ := mem_filter.mp hf
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
      obtain ⟨y,hy,hy'⟩ := mem_image.mp hj
      have hh := R.line j i y x (hy'.trans hx.symm)
      subst j
      exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy'⟩,mem_star.mpr ⟨hf,hy⟩⟩
    have hu : U.card ≤ 4*d := (R.width i c).trans (by omega)
    have hv : (U.biUnion (starAt G)).card ≤ d*U.card := by
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum (s:=U) (fun x _ => hd x)).trans_eq (by simp [Nat.mul_comm])
    exact (card_le_card hs).trans (hv.trans ((Nat.mul_le_mul_left d hu).trans_eq (by ring)))
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

end Pulse

end

end SpectralFactors
