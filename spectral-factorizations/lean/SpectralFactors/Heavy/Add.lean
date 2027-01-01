module

public import SpectralFactors.Heavy.Centers

@[expose] public section

/-! Combining all the edge tests, including the exceptional pairs. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse

namespace Heavy

variable {V X : Type} [Fintype V] [Fintype X] {A : Finset V} {B d : ℕ}
variable {μ : V → X → ℝ} {w : V → V → X → X → ℝ} {η U u D M l h ε : ℝ} {x y : V}
variable {P : FinProd} {G : Edges V} {R : Code P B μ η}

lemma estimate (R : Code P B μ η) (hg : Simple G) (z : Tests G M B d η U u ε)
    (hw : Bounded G w U) (hs : SymmetricOn G w) (ht : Targets G (high G M) μ w l h)
    (hl : 0 ≤ l) (hu : l ≤ U) (hh : 0 ≤ h) :
    Guard P d (1+8*M) (fun ω =>
      Range l h G.card (3*ε*G.card + U*((high G M).card : ℝ)^2)
        (∑ e ∈ G, value w (fun x => R.word x ω) e)) := by
  let g (x : V) (ω : P.Outcome) :=
    Range l h (deg (cut G (high G M)) x) (ε*deg G x)
      (∑ e ∈ starAt (cut G (high G M)) x, value w (fun z => R.word z ω) e)
  have hc := Guard.all (high G M) g (fun x hx => center_estimate R hg z hw hs ht hx)
  have hn : ((high G M).card : ℝ)*4 ≤ 8*M := by
    linarith only [high_size hg z.pos z.heavy]
  apply ((light_estimate R hg z hw ht).both (hc.mono hn)).imp
  intro ω hω
  exact total_range hg _ _ (z.eps R.pos.le) hl hu hh
    (fun _ he => hw.eval hg he _) hω.1 hω.2

lemma Range.mono {a b c d N s t y : ℝ} (h : Range a b N s y)
    (hl : c*N-t ≤ a*N-s) (hu : b*N+s ≤ d*N+t) :
    Range c d N t y :=
  ⟨hl.trans h.1,h.2.trans hu⟩

lemma Range.absolute {a N t v : ℝ} (h : Range a a N t v) :
    |v - a*N| ≤ t := by
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

end Heavy

end

end SpectralFactors
