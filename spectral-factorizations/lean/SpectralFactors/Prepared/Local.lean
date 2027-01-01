module

public import SpectralFactors.Prepared.Main

@[expose] public section

/-! Local tests on vertex and edge functions at the chosen scales. -/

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

lemma vertex (T : Code P (tile R) μ (slack R))
    (S : Finset V) (w : V → X → ℝ) (hs : (S.card : ℝ) ≤ N) (hn : (d:ℝ) ≤ N)
    (hw : ∀ x ∈ S, ∀ b, 0 ≤ w x b ∧ w x b ≤ weight R) :
    Guard P d 1 (fun ω =>
      |(∑ x ∈ S, w x (T.word x ω)) - ∑ x ∈ S, first μ x (w x)| ≤ precision R*N) := by
  have hp := z.dpos.trans_le hn
  exact (vertices T z.large S w hs z.weight_pos.le hw (mul_pos (z.tiny_pos 130) hp)
    (volume z ((z.degree (by decide)).trans hn))).imp fun _ h => h.trans (mean_error_one z hp.le)

lemma around (T : Code P (tile R) μ (slack R)) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (w : V → V → X → ℝ)
    (hw : ∀ x, ∀ y ∈ nbr G x, ∀ b, 0 ≤ w x y b ∧ w x y b ≤ weight R) :
    Guard P d 1 (fun ω => ∀ x,
      |(∑ y ∈ nbr G x, w x y (T.word y ω)) - ∑ y ∈ nbr G x, first μ y (w x y)| ≤
        precision R*d) := by
  exact (neighbors T z.large hg hd z.tile_le w z.weight_pos.le hw
    (mul_pos (z.tiny_pos 130) z.dpos) (local_variance z)).imp
    fun _ h x => (h x).trans (mean_error_one z z.dpos.le)

theorem stars (T : Code P (tile R) μ (slack R)) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hw : Bounded G w (weight R)) (hs : SymmetricOn G w) :
    Guard P d 4 (fun ω => ∀ x,
      |(∑ e ∈ starAt G x, value w (fun y => T.word y ω) e) -
        ∑ y ∈ nbr G x, first μ y (w x y (T.word x ω))| ≤ precision R*d) := by
  let g (a : X) (ω : P.Outcome) := ∀ x,
    |(∑ y ∈ nbr G x, w x y a (T.word y ω)) - ∑ y ∈ nbr G x, first μ y (w x y a)| ≤
      precision R*d
  have hg' := Guard.all univ g (fun a _ => around z T hg hd (fun x y => w x y a)
    (fun x y hy => hw x y (mem_nbr.mp hy) a))
  have hk : ((univ : Finset X).card : ℝ) * 1 ≤ 4 := by
    rw [mul_one,card_univ]
    exact_mod_cast T.small
  apply (hg'.mono hk).imp
  intro ω h x
  rw [hs.sum hg]
  exact h (T.word x ω) (mem_univ _) x

end Prepared

end

end SpectralFactors
