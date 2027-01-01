module

public import SpectralFactors.Drift.Error

@[expose] public section

/-! Guarded estimates of local and total weights for each ordinary row. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}

def SizeControl (H : Edges V) (b : V → Bool) :=
  small R ≤ H.card →
    |(∑ e ∈ H, f.valF b e) - H.card| ≤ tiny R 100*H.card

lemma enough (z : Large R d) : 2*Scale.error R ≤ tiny R 100 :=
  z.absorb (by norm_num) (by decide)

variable (T : Code P (tile R) (plain f.p) (slack R))

lemma local_accurate : Guard P d 12 (fun ω => f.Accurate (fun x => T.word x ω)) := by
  have hh (H : Edges V) (hs : H ⊆ G) :
      Guard P d 4 (fun ω => f.TestH H (fun x => T.word x ω)) :=
    Prepared.stars f.scale T (f.simple.sub hs) (f.base.upper hs)
      (f.wH_bound H) (f.wH_symm H)
  have hf : Guard P d 4 (fun ω => f.TestF (fun x => T.word x ω)) :=
    Prepared.stars f.scale T f.simpleF (f.base.upper f.inF)
      (f.wF_bound f.F) (f.wF_symm f.F)
  have hg := (hf.both (hh _ f.inD)).both (hh _ f.inJ)
  rw [show (4:ℝ)+4+4 = 12 by norm_num] at hg
  exact hg.imp fun _ h => f.accurate h.1.1 h.1.2 h.2

lemma size_control (hs : f.Side H) :
    Guard P d d (fun ω => f.SizeControl H (fun x => T.word x ω)) := by
  have z := f.scale
  by_cases hn : small R ≤ H.card
  · have hh : H ⊆ G := (f.side_sub hs).trans f.inF
    have hl := z.tiny_pos 100
    have hu := z.tiny_one 100
    apply (Prepared.interval z T (f.simple.sub hh) hn (f.base.upper hh)
      (f.wF_bound H) (f.wF_symm H) (f.high_targets hs hn)
      (by linarith) (by linarith only [z.weight_one,hl]) (by linarith)).imp
    intro ω h _
    have ht := mul_le_mul_of_nonneg_right (enough z) (Nat.cast_nonneg H.card : (0:ℝ) ≤ _)
    change |(∑ e ∈ H, value f.wF (fun x => T.word x ω) e) - H.card| ≤ _
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,ht]
  · exact Spread.pure_guard d (Nat.cast_nonneg _) (fun _ h => (hn h).elim)

end Zero.Frame

end

end SpectralFactors
