module

public import SpectralFactors.Pulse.Edges

@[expose] public section

/-! Comparisons of edge sums and star sums with independent targets. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

variable {w : V → V → X → X → ℝ}

/-- Compare an edge sum to its value under independent prescribed marginals. -/
theorem edges (R : Code P B μ η) (hd1 : 1 ≤ d) (hg : Simple G) (hs : (G.card : ℝ) ≤ N)
    (hd : ∀ x, (deg G x : ℝ) ≤ D) (hD : 0 ≤ D) (hU : 0 ≤ U) (hw : Bounded G w U)
    (hu : 0 < u) (hv : 8*Spread.clock d N*U^2*(4*B*D)*N ≤ u^2) :
    Guard P d 1 (fun ω =>
      |(∑ e ∈ G, value w (fun x => R.word x ω) e) - ∑ e ∈ G, ideal μ w e| ≤
        u+(192*η*U)*N) := by
  have hη := R.pos
  exact Spread.target hd1 (edge_data R hg hs hd hD hw) hu hv _
    (by positivity) (fun _ he => edge_error R hg he hU hw)

def SymmetricOn (G : Edges V) (w : V → V → X → X → ℝ) : Prop :=
  ∀ x y, link x y ∈ G → ∀ a b, w x y a b = w y x b a

lemma SymmetricOn.sub (h : SymmetricOn G w) (hs : H ⊆ G) : SymmetricOn H w :=
  fun x y he => h x y (hs he)

lemma SymmetricOn.link_value (h : SymmetricOn G w) (hg : Simple G)
    (he : link x y ∈ G) (f : V → X) : value w f (link x y) = w x y (f x) (f y) :=
  view_link (hg.ne (mem_nbr.mpr he)) _ (h _ _ he _ _)

lemma SymmetricOn.sum (h : SymmetricOn G w) (hg : Simple G) (f : V → X) (x : V) :
    (∑ e ∈ starAt G x, value w f e) = ∑ y ∈ nbr G x, w x y (f x) (f y) := by
  rw [sum_star hg]
  exact sum_congr rfl fun _ hy => h.link_value hg (mem_nbr.mp hy) f

lemma ideal_bound (hg : Simple G) {c : ℝ}
    (h : ∀ x y, link x y ∈ G → c ≤ second μ x y (w x y)) (he : e ∈ G) :
    c ≤ ideal μ w e := by
  obtain ⟨x,y,_,he',hr⟩ := view_eq hg he
  rw [ideal,hr]
  exact h _ _ (he' ▸ he)

lemma ideal_eq (hg : Simple G) {c : ℝ}
    (h : ∀ x y, link x y ∈ G → second μ x y (w x y) = c) (he : e ∈ G) :
    ideal μ w e = c := by
  obtain ⟨x,y,_,he',hr⟩ := view_eq hg he
  rw [ideal,hr]
  exact h _ _ (he' ▸ he)

end Pulse

end

end SpectralFactors
