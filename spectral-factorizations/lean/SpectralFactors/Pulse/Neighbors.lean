module

public import SpectralFactors.Pulse.Vertices

@[expose] public section

/-! Concentration around all vertices at once. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

lemma reader_count (R : Code P B μ η) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hB : B ≤ d) (c : P.ι) :
    (univ.filter (fun x => c ∈ (nbr G x).biUnion R.loc)).card ≤ 4*(d*d) := by
  have hh : univ.filter (fun x => c ∈ (nbr G x).biUnion R.loc) ⊆
      (readers R c).biUnion (nbr G) := by
    intro x hx
    obtain ⟨y,hy,hi⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hi⟩,nbr_symm.mp hy⟩
  have hw : (readers R c).card ≤ 4*d := (R.width c).trans (Nat.mul_le_mul_left 4 hB)
  refine (card_le_card hh).trans ((Restrict.union_size _ _
    (fun x => (card_nbr hg x).le.trans (hd x))).trans ?_)
  exact (Nat.mul_le_mul_left _ hw).trans_eq (by ring)

theorem neighbors (R : Code P B μ η) (hd1 : 1 ≤ d) (hg : Simple G)
    (hd : ∀ x, deg G x ≤ d) (hB : B ≤ d)
    (w : V → V → X → ℝ) (hU : 0 ≤ U)
    (hw : ∀ x, ∀ y ∈ nbr G x, ∀ b, 0 ≤ w x y b ∧ w x y b ≤ U)
    (hu : 0 < u) (hv : 8*time d*U^2*(4*B)*d ≤ u^2) :
    Guard P d 1 (fun ω => ∀ x,
      |(∑ y ∈ nbr G x, w x y (R.word y ω)) - ∑ y ∈ nbr G x, first μ y (w x y)| ≤
        u+(48*η*U)*d) := by
  have hη := R.pos
  have hd' (x : V) : ((nbr G x).card : ℝ) ≤ d :=
    Nat.cast_le.mpr ((card_nbr hg x).le.trans (hd x))
  have hz (x : V) (_ : x ∈ univ) := vertex_data R (nbr G x) (w x) (hd' x) (hw x)
  have hc := Spread.targets hd1 univ (nbr G) (fun _ => R.loc)
    (fun x y ω => w x y (R.word y ω)) hz le_rfl hu hv
    (fun c => Spread.charge hd1 (reader_count R hg hd hB c)) (fun x y => first μ y (w x y))
    (by positivity : 0 ≤ 48*η*U) (fun x _ y hy => vertex_error R y (w x y) hU (hw x y hy))
  simpa only [mem_univ,forall_const] using hc

end Pulse

end

end SpectralFactors
