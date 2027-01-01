module

public import SpectralFactors.Pulse.Ends
public import SpectralFactors.Transfer.Distance

@[expose] public section

/-! Bounds and expectations of local edge functions. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

def Bounded (G : Edges V) (w : V → V → X → X → ℝ) (U : ℝ) : Prop :=
  ∀ x y, link x y ∈ G → ∀ a b, 0 ≤ w x y a b ∧ w x y a b ≤ U

variable {w : V → V → X → X → ℝ}

lemma Bounded.sub (h : Bounded G w U) (hs : H ⊆ G) : Bounded H w U :=
  fun x y he => h x y (hs he)

lemma Bounded.eval (h : Bounded G w U) (hg : Simple G) (he : e ∈ G) (f : V → X) :
    0 ≤ value w f e ∧ value w f e ≤ U := by
  obtain ⟨x,y,_,he',hr⟩ := view_eq hg he
  unfold value
  rw [hr]
  exact h x y (he' ▸ he) _ _

lemma edge_error (R : Code P B μ η) (hg : Simple G) (he : e ∈ G) (hU : 0 ≤ U)
    (hw : Bounded G w U) :
    |P.expect (fun ω => value w (fun x => R.word x ω) e) - ideal μ w e| ≤ 192*η*U := by
  obtain ⟨x,y,hne,he',hr⟩ := view_eq hg he
  simp only [value,ideal,hr]
  exact R.joint hne (w x y) hU fun a b => by
    obtain ⟨hl,hu⟩ := hw x y (he' ▸ he) a b
    rwa [abs_of_nonneg hl]

lemma edge_freq (R : Code P B μ η) (hd : ∀ x, (deg G x : ℝ) ≤ D) (hD : 0 ≤ D)
    (c : P.ι) : Blocks.freq G (support R) c ≤ 4*B*D := by
  refine le_trans (Blocks.cover ((readers R c).biUnion (starAt G)) ?_)
    ((Transfer.affected G _ hd).trans (mul_le_mul_of_nonneg_right (readers_size R c) hD))
  intro e he hi
  obtain ⟨x,hx,hr⟩ := (support_read R).mp hi
  exact mem_biUnion.mpr ⟨x,hr,mem_star.mpr ⟨he,hx⟩⟩

lemma edge_data (R : Code P B μ η) (hg : Simple G) (hs : (G.card : ℝ) ≤ N)
    (hd : ∀ x, (deg G x : ℝ) ≤ D) (hD : 0 ≤ D) (hw : Bounded G w U) :
    Spread.Data P G (support R) (fun e ω => value w (fun x => R.word x ω) e) (4*B*D) N U :=
  ⟨hs,fun _ he => support_size R hg he,edge_freq R hd hD,fun _ he => observation R hg he w,
    fun _ he _ _ => Spread.osc (hw.eval hg he _) (hw.eval hg he _),by positivity⟩

end Pulse

end

end SpectralFactors
