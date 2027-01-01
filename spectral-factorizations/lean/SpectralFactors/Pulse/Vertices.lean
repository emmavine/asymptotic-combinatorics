module

public import SpectralFactors.Spread.Targets
public import SpectralFactors.Letters.Means

@[expose] public section

/-! Sums of bounded functions of vertex symbols. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

def readers (R : Code P B μ η) (c : P.ι) := univ.filter (fun x => c ∈ R.loc x)

lemma readers_size (R : Code P B μ η) (c : P.ι) :
    ((readers R c).card : ℝ) ≤ 4*B := by exact_mod_cast R.width c

lemma vertex_data (R : Code P B μ η) (S : Finset V) (w : V → X → ℝ)
    (hs : (S.card : ℝ) ≤ N) (hw : ∀ x ∈ S, ∀ b, 0 ≤ w x b ∧ w x b ≤ U) :
    Spread.Data P S R.loc (fun x ω => w x (R.word x ω)) (4*B) N U := by
  refine ⟨hs,fun x _ => (R.size x).trans (by decide),?_,?_,?_,by positivity⟩
  · intro c
    exact (Blocks.sub (subset_univ S) R.loc c).trans (readers_size R c)
  · intro x _ ω ω' he
    dsimp only
    rw [R.dep x ω ω' he]
  · exact fun x hx _ _ => Spread.osc (hw x hx _) (hw x hx _)

lemma vertex_error (R : Code P B μ η) (x : V) (w : X → ℝ)
    (hU : 0 ≤ U) (hw : ∀ b, 0 ≤ w b ∧ w b ≤ U) :
    |P.expect (fun ω => w (R.word x ω)) - first μ x w| ≤ 48*η*U :=
  R.mean x w hU (fun b => by rw [abs_of_nonneg (hw b).1]; exact (hw b).2)

theorem vertices (R : Code P B μ η) (hd : 1 ≤ d) (S : Finset V)
    (w : V → X → ℝ) (hs : (S.card : ℝ) ≤ N)
    (hU : 0 ≤ U) (hw : ∀ x ∈ S, ∀ b, 0 ≤ w x b ∧ w x b ≤ U)
    (hu : 0 < u) (hv : 8*Spread.clock d N*U^2*(4*B)*N ≤ u^2) :
    Guard P d 1 (fun ω =>
      |(∑ x ∈ S, w x (R.word x ω)) - ∑ x ∈ S, first μ x (w x)| ≤ u+(48*η*U)*N) := by
  have hη := R.pos
  exact Spread.target hd (vertex_data R S w hs hw) hu hv _
    (by positivity) (fun x hx => vertex_error R x (w x) hU (hw x hx))

end Pulse

end

end SpectralFactors
