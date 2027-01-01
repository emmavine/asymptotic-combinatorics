module

public import SpectralFactors.Resolution.Family
public import SpectralFactors.Closeout.Final

@[expose] public section

/-! Producing a partition close to every successful crossing assignment. -/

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

variable {ω : qH.table.law.Outcome}

lemma certified (hB : f.MatrixOK B) (hC : f.Assigned B C)
    (hω : 0 < qH.table.law.weight ω) (hr : f.Ready qH ω) :
    Closeout.Input f B C (qH.table.part ω) := by
  refine ⟨hB.rows,fun i => (hB.good i).balance,hC.valid,hC.counts,
    qH.valid hω,?_,f.approx qH hB hC hr,hr.robust,hr.broad⟩
  exact fun i x => qH.full_upper (qH.table.part_sub ω i) (hr.degree i) x

theorem resolve (hB : f.MatrixOK B) (hω : 0 < qH.table.law.weight ω) (hr : f.Ready qH ω) :
    ∃ Q ∈ f.family I, (∑ i, (((qH.table.part ω i) \ Q (some i)).card:ℝ)) ≤ f.radius := by
  obtain ⟨C,hC⟩ := f.assign hB
  obtain ⟨Q,hq,hl⟩ := Closeout.finish (f.certified qH hB hC hω hr)
  exact ⟨Q,f.mem_family.mpr hq,hl⟩

lemma has_partition (hB : f.MatrixOK B) : (f.family I).Nonempty := by
  have q := hB.crossDeck f
  obtain ⟨ω,hω,hr⟩ := f.ready_witness hB q
  obtain ⟨Q,hq,_⟩ := f.resolve q hB hω hr
  exact ⟨Q,hq⟩

theorem obtainable (hi : Fintype.card I = Scale.rows R) : (f.family I).Nonempty := by
  obtain ⟨B,hB⟩ := f.matrix hi
  exact f.has_partition hB

end Zero.Frame

end

end SpectralFactors
