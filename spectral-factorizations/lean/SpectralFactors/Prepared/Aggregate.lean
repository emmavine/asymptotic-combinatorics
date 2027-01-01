module

public import SpectralFactors.Prepared.Local

@[expose] public section

/-! Estimates for the full edge set and for sparse pieces. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse Scale

namespace Prepared

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {R d k : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {x y : V} {P : FinProd} {G H : Edges V} {e : Finset V}
variable {w : V → V → X → X → ℝ} {l h D N : ℝ}

variable (z : Large R d)
include z

lemma on_graph (T : Code P (tile R) μ (slack R))
    (hg : Simple G) (hd : ∀ x, deg G x ≤ d) (hs : (G.card : ℝ) ≤ N*d)
    (hn : (d:ℝ) ≤ N) (hw : Bounded G w (weight R)) :
    Guard P d 1 (fun ω =>
      |(∑ e ∈ G, value w (fun x => T.word x ω) e) - ∑ e ∈ G, ideal μ w e| ≤
        precision R*(N*d)) := by
  have hp := mul_pos (z.dpos.trans_le hn) z.dpos
  have hc : peak R * d ≤ N*d := mul_le_mul_of_nonneg_right
    ((z.degree (i:=900) (by decide)).trans hn) z.dpos.le
  exact (edges T z.large hg hs (fun x => Nat.cast_le.mpr (hd x)) z.dpos.le
    z.weight_pos.le hw (mul_pos (z.tiny_pos 130) hp) (pool z hc le_rfl z.dpos.le)).imp
      fun _ h => h.trans (mean_error z hp.le)

lemma interval (T : Code P (tile R) μ (slack R)) (hg : Simple G)
    (hn : small R ≤ G.card) (hd : ∀ x, deg G x ≤ d)
    (hw : Bounded G w (weight R)) (hs : SymmetricOn G w)
    (ht : Heavy.Targets G (Heavy.high G (peak R)) μ w l h)
    (hl : 0 ≤ l) (hu : l ≤ weight R) (hh : 0 ≤ h) :
    Guard P d d (fun ω =>
      Heavy.Range l h G.card (error R*G.card) (∑ e ∈ G, value w (fun x => T.word x ω) e)) := by
  apply (sum z T hg hn hd hw hs ht hl hu hh).imp
  intro ω hω
  have he := mul_le_mul_of_nonneg_right z.loose (Nat.cast_nonneg G.card : (0:ℝ) ≤ G.card)
  exact hω.mono (by linarith) (by linarith)

end Prepared

end

end SpectralFactors
