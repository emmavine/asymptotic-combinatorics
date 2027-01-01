module

public import SpectralFactors.Heavy.Geometry
public import SpectralFactors.Pulse.Sum

@[expose] public section

/-! Estimates on the graph of vertices with small degree. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse

namespace Heavy

variable {V X : Type} [Fintype V] [Fintype X] {A : Finset V} {B d : ℕ}
variable {μ : V → X → ℝ} {w : V → V → X → X → ℝ} {η U u D M l h ε : ℝ} {x y : V}
variable {P : FinProd} {G : Edges V} {R : Code P B μ η}

/-- Analytic hypotheses for the low-degree subgraph and all high-degree stars. -/
structure Tests (G : Edges V) (M : ℝ) (B d : ℕ) (η U u ε : ℝ) : Prop where
  pos : 0 < G.card
  heavy : 0 < M
  degree : ∀ x, deg G x ≤ d
  large : 1 ≤ d
  top : 0 ≤ U
  err : 0 < u
  cost : u + 192*η*U ≤ ε
  graph : 8*Spread.clock d G.card*U^2*(4*B*min (d:ℝ) (G.card/M))*G.card ≤
    (u*G.card)^2
  star : ∀ x ∈ high G M, 8*Spread.clock d (deg G x)*U^2*(4*B)*deg G x ≤
    (u*deg G x)^2

/-- Two target means. The high-degree endpoint is held fixed in the second one. -/
structure Targets (G : Edges V) (A : Finset V) (μ : V → X → ℝ)
    (w : V → V → X → X → ℝ) (l h : ℝ) : Prop where
  low : ∀ x y, link x y ∈ light G A →
    l ≤ second μ x y (w x y) ∧ second μ x y (w x y) ≤ h
  fixed : ∀ x ∈ A, ∀ y, link x y ∈ G → y ∉ A → ∀ a,
    l ≤ first μ y (w x y a) ∧ first μ y (w x y a) ≤ h

lemma Tests.eps (z : Tests G M B d η U u ε) (hη : 0 ≤ η) : 0 ≤ ε := by
  have hh := z.top
  have hu := z.err
  exact le_trans (by positivity) z.cost

lemma light_estimate (R : Code P B μ η) (hg : Simple G) (z : Tests G M B d η U u ε)
    (hw : Bounded G w U) (ht : Targets G (high G M) μ w l h) :
    Guard P d 1 (fun ω => Range l h (light G (high G M)).card (ε*G.card)
      (∑ e ∈ light G (high G M), value w (fun x => R.word x ω) e)) := by
  have hsub := light_sub G (high G M)
  have hc : ((light G (high G M)).card : ℝ) ≤ G.card := Nat.cast_le.mpr (card_le_card hsub)
  have hd := light_degree (D:=(d:ℝ)) (fun x => Nat.cast_le.mpr (z.degree x)) z.heavy
  have hm := z.heavy
  have hp := z.pos
  have hu := z.err
  apply (edges R z.large (hg.sub hsub) hc hd (by positivity) z.top (hw.sub hsub)
    (by positivity : 0 < u*G.card) z.graph).imp
  intro ω hω
  refine range_sum _ (ideal μ w) (hω.trans ?_) ?_
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right z.cost (Nat.cast_nonneg _)
  · intro e he
    obtain ⟨x,y,_,he',hr⟩ := view_eq (hg.sub hsub) he
    rw [ideal,hr]
    exact ht.low x y (he' ▸ he)

end Heavy

end

end SpectralFactors
