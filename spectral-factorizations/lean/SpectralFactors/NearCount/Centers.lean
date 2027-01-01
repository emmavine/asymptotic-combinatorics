module

public import SpectralFactors.Entropy.Words
public import SpectralFactors.Hamming.Final

@[expose] public section

/-! Every successful word has a nearby center, encoded by a partition. -/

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
variable [Nonempty V]
variable (qH : Deck f.H (f.eligibleH B) (f.weightsH B) R d)

def distanceSet {X Z : Type} (E : Finset X) (p q : X → Z) :=
  E.filter fun e => p e ≠ q e

lemma mem_distanceSet {X Z : Type} {E : Finset X} {p q : X → Z} {x : X} :
    x ∈ distanceSet E p q ↔ x ∈ E ∧ p x ≠ q x := mem_filter

def owner (Q : Option I → Edges V) (e : Finset V) : Option I :=
  if h : ∃ i, e ∈ Q i then h.choose else none

lemma owner_of {Q : Option I → Edges V} (hq : Q ∈ f.family I) (he : e ∈ G)
    {i : Option I} (hi : e ∈ Q i) : owner Q e = i := by
  have hh : ∃ j, e ∈ Q j := ⟨i,hi⟩
  rw [owner,dif_pos hh]
  exact ((f.all_parts Q hq).2 e he).unique hh.choose_spec hi

def word (ω : qH.table.law.Outcome) (e : Finset V) := some (qH.table.label ω e)

lemma word_injective {ω ω' : qH.table.law.Outcome}
    (h : ∀ e ∈ f.H, f.word qH ω e = f.word qH ω' e) : ω = ω' :=
  qH.table.ext (fun e he => Option.some.inj (h e he))

lemma word_dist (ω : qH.table.law.Outcome) {Q : Option I → Edges V} (hq : Q ∈ f.family I) :
    ((distanceSet f.H (f.word qH ω) (owner Q)).card:ℝ) ≤
      ∑ i, (((qH.table.part ω i) \ Q (some i)).card:ℝ) := by
  let lost (i : I) := (qH.table.part ω i) \ Q (some i)
  have he : distanceSet f.H (f.word qH ω) (owner Q) ⊆ univ.biUnion lost := by
    intro e hh
    obtain ⟨he,hd⟩ := mem_distanceSet.mp hh
    let i := qH.table.label ω e
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨qH.table.chosen he,?_⟩⟩
    intro hi
    exact hd (f.owner_of hq (f.subH he) hi).symm
  have ht := real_card ((card_le_card he).trans card_biUnion_le)
  rw [Nat.cast_sum] at ht
  exact ht

lemma center {ω : qH.table.law.Outcome} (hB : f.MatrixOK B) (hω : ω ∈ f.accepted qH) :
    ∃ Q ∈ f.family I, ((distanceSet f.H (f.word qH ω) (owner Q)).card:ℝ) ≤
      f.radius := by
  obtain ⟨hp,hr⟩ := (f.accepts qH).mp hω
  obtain ⟨Q,hq,hl⟩ := f.resolve qH hB hp hr
  exact ⟨Q,hq,(f.word_dist qH ω hq).trans hl⟩

end Zero.Frame

end

end SpectralFactors
