module

public import SpectralFactors.Prepared.Numbers
public import SpectralFactors.Pulse.Across

@[expose] public section

/-! Global control of a large part and normalization across rows. -/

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

lemma tests (hn : small R ≤ G.card) (hd : ∀ x, deg G x ≤ d) :
    Heavy.Tests G (peak R) (tile R) d (slack R) (weight R) (tolerance R) (precision R) := by
  refine ⟨?_,z.peak_pos,hd,z.large,z.weight_pos.le,z.tiny_pos _,z.noise,
    sparse_pool z (by positivity),?_⟩
  · have hh := z.small_pos.trans_le hn
    exact_mod_cast hh
  · intro x hx
    exact volume z ((z.monotone (by decide : 900 ≤ 3100)).trans
      ((z.count_left hn).trans (Heavy.mem_high.mp hx)))

/-- Total weight for arbitrary degree distribution inside the part. -/
theorem sum (T : Code P (tile R) μ (slack R)) (hg : Simple G)
    (hn : small R ≤ G.card) (hd : ∀ x, deg G x ≤ d)
    (hw : Bounded G w (weight R)) (hs : SymmetricOn G w)
    (ht : Heavy.Targets G (Heavy.high G (peak R)) μ w l h)
    (hl : 0 ≤ l) (hu : l ≤ weight R) (hh : 0 ≤ h) :
    Guard P d d (fun ω =>
      Heavy.Range l h G.card (4*precision R*G.card) (∑ e ∈ G, value w (fun x => T.word x ω) e)) :=
  (Heavy.sum_bounds T hg (tests z hn hd) hw hs ht hl hu hh (z.heavy_error hn)).mono z.peak_fit

theorem normalized (T : Survey P I A (tile R) k p (slack R))
    (hm : Margin p (slack R)) (hi : Fintype.card I = Scale.rows R)
    (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    {w : V → V → Bool → Bool → ℝ} (hw : Bounded G w (weight R)) :
    Guard P d 1 (fun ω => ∀ e ∈ G,
      |(∑ i, value w (fun x => T.bit i x ω) e) - Scale.rows R * ideal (plain p) w e| ≤
        precision R*Scale.rows R) := by
  have hh : (0:ℝ) < Fintype.card I := by rw [hi]; exact_mod_cast z.rows_pos
  apply (Pulse.across T hm z.large hg hd z.tile_le (hi.le.trans z.rows_le)
    z.weight_pos.le hw (mul_pos (z.tiny_pos 130) hh) (line_variance z hi)).imp
  intro ω hω e he
  rw [← hi]
  exact (hω _ he).trans (mean_error z hh.le)

end Prepared

end

end SpectralFactors
