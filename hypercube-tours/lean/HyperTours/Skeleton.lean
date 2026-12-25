module

public import HyperTours.Assembly
public import HyperTours.Layers

/-!
# The skeleton of the proof of Theorem 1

Each `...Step` is the statement that one lemma of the article follows from the previous ones.
This file only checks that the named statements and the steps together give Theorem 1. All of
them are proved in the folders `Prob`, `Layer` and `Join`, and put together in `Final.lean`.
`Assembly.hypercubeLimit_of` is Section 9.
-/

@[expose] public section

open MeasureTheory

namespace HyperTours

/-- Lemma 6.2 from Lemmas 4.1, 4.2, 5.1, 5.2, 5.3 and 6.1. -/
def CompletionStep : Prop := LocalRule → Prices → Completion

/-- Lemma 6.3: from the conditioned marks to the unconditioned ones. -/
def LayerStep : Prop := Completion → LayerFactors

/-- Lemma 7.2: level by level, change of measure, switches. -/
def FewStep : Prop := LayerFactors → Contacts → Switching → FewCycles

/-- Lemma 8.1: pigeonhole on the end pairs and Gaussian concentration. -/
def FreshStep : Prop := FewCycles → GaussianConcentration → FreshCovers

/-- The second part of Theorem 1: exponential and uniform costs are Lipschitz functions of
Gaussian variables. -/
def ConcentrationStep : Prop := HypercubeLimit → GaussianConcentration → HypercubeConcentration

/-- Theorem 1 from the named statements. -/
theorem theorem1_of_named
    -- the lemmas
    (rule : LocalRule) (prices : Prices) (contacts : Contacts) (switching : Switching)
    (join : TourJoin) (gauss : GaussianConcentration)
    -- the implications between them
    (s1 : CompletionStep) (s2 : LayerStep) (s3 : FewStep) (s4 : FreshStep)
    (s5 : ConcentrationStep) : HypercubeLimit ∧ HypercubeConcentration := by
  have fresh : FreshCovers := s4 (s3 (s2 (s1 rule prices)) contacts switching) gauss
  have lim := hypercubeLimit_of fresh join
  exact ⟨lim, s5 lim gauss⟩

end HyperTours
