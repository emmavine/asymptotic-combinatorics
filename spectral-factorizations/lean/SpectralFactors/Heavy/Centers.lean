module

public import SpectralFactors.Heavy.Estimate

@[expose] public section

/-! Testing each symbol at a high-degree center without conditioning its neighbors. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse

namespace Heavy

variable {V X : Type} [Fintype V] [Fintype X] {A : Finset V} {B d : ℕ}
variable {μ : V → X → ℝ} {w : V → V → X → X → ℝ} {η U u D M l h ε : ℝ} {x y : V}
variable {P : FinProd} {G : Edges V} {R : Code P B μ η}

lemma center_target (R : Code P B μ η) (hg : Simple G) (z : Tests G M B d η U u ε)
    (hw : Bounded G w U) (ht : Targets G (high G M) μ w l h)
    (hx : x ∈ high G M) (a : X) :
    Guard P d 1 (fun ω => Range l h (deg (cut G (high G M)) x) (ε*deg G x)
      (∑ y ∈ nbr (cut G (high G M)) x, w x y a (R.word y ω))) := by
  let J := cut G (high G M)
  have he : (nbr J x).card = deg J x := card_nbr (hg.sub (cut_sub _ _)) x
  have hc : ((nbr J x).card : ℝ) ≤ deg G x :=
    Nat.cast_le.mpr (he.le.trans (deg_mono (cut_sub _ _) _))
  have hb (y : V) (hy : y ∈ nbr J x) (b : X) :
      0 ≤ w x y a b ∧ w x y a b ≤ U := hw _ _ (crosses hg hx hy).1 _ _
  have hx' : (0:ℝ) < deg G x :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast z.pos) z.heavy) (mem_high.mp hx)
  have hu := mul_pos z.err hx'
  apply (vertices R z.large (nbr J x) (fun y => w x y a) hc z.top hb hu (z.star _ hx)).imp
  intro ω hω
  have hη := R.pos
  have hU := z.top
  change Range l h (deg J x) _ _
  rw [← he]
  refine range_sum _ (fun y => first μ y (w x y a)) (hω.trans ?_) ?_
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by nlinarith only [mul_nonneg hη.le hU]) z.cost) (Nat.cast_nonneg _)
  · intro y hy
    obtain ⟨hl,hr⟩ := crosses hg hx hy
    exact ht.fixed _ hx _ hl hr a

lemma center_estimate (R : Code P B μ η) (hg : Simple G) (z : Tests G M B d η U u ε)
    (hw : Bounded G w U) (hs : SymmetricOn G w) (ht : Targets G (high G M) μ w l h)
    (hx : x ∈ high G M) :
    Guard P d 4 (fun ω => Range l h (deg (cut G (high G M)) x) (ε*deg G x)
      (∑ e ∈ starAt (cut G (high G M)) x, value w (fun z => R.word z ω) e)) := by
  let J := cut G (high G M)
  let g (a : X) (ω : P.Outcome) := Range l h (deg J x) (ε*deg G x)
      (∑ y ∈ nbr J x, w x y a (R.word y ω))
  have hh := Guard.all univ g (fun a _ => center_target R hg z hw ht hx a)
  have hk : ((univ : Finset X).card : ℝ) * 1 ≤ 4 := by
    rw [mul_one,card_univ]
    exact_mod_cast R.small
  apply (hh.mono hk).imp
  intro ω hω
  rw [(hs.sub (cut_sub _ _)).sum (hg.sub (cut_sub _ _))]
  exact hω (R.word x ω) (mem_univ _)

end Heavy

end

end SpectralFactors
