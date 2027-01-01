module

public import SpectralFactors.Pulse.Lines

@[expose] public section

/-! Simultaneous normalization for every edge. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget

namespace Pulse

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U u D N : ℝ} {x y : V} {P : FinProd}
variable {G H : Edges V} {R : Code P B μ η} {e : Finset V}

variable (R : Survey P I A B k p η) (h : Margin p η)

lemma line_data (e : Finset V) (w : I → P.Outcome → ℝ)
    (he : e.card ≤ 4) (hp : ∀ i, P.DependsOn (w i) (lane R e i))
    (hw : ∀ i ω, 0 ≤ w i ω ∧ w i ω ≤ U) :
    Spread.Data P univ (lane R e) w 1 (Fintype.card I) U :=
  ⟨by simp,fun i _ => (lane_size R e i).trans he,lane_once R e,fun i _ => hp i,
    fun i _ ω ω' => Spread.osc (hw i ω) (hw i ω'),by norm_num⟩

theorem across (R : Survey P I A B k p η) (h : Margin p η)
    (hd1 : 1 ≤ d) (hg : Simple G) (hd : ∀ x, deg G x ≤ d)
    (hB : B ≤ d) (hi : Fintype.card I ≤ d)
    {w : V → V → Bool → Bool → ℝ} (hU : 0 ≤ U) (hw : Bounded G w U)
    (hu : 0 < u) (hv : 8*time d*U^2*Fintype.card I ≤ u^2) :
    Guard P d 1 (fun ω => ∀ e ∈ G,
      |(∑ i, value w (fun x => R.bit i x ω) e) - Fintype.card I * ideal (plain p) w e| ≤
        u+(192*η*U)*Fintype.card I) := by
  let f (e : Finset V) (i : I) (ω : P.Outcome) := value w (fun x => R.bit i x ω) e
  have hz (e : Finset V) (he : e ∈ G) :
      Spread.Data P univ (lane R e) (f e) 1 (Fintype.card I) U := by
    refine line_data R _ _ (by rw [hg _ he]; decide) ?_ (fun _ _ => hw.eval hg he _)
    intro i
    rw [lane_eq R h]
    exact observation (row R h i) hg he w
  have hh (e : Finset V) (he : e ∈ G) (i : I) (_ : i ∈ univ) :
      |P.expect (f e i) - ideal (plain p) w e| ≤ 192*η*U :=
    edge_error (row R h i) hg he hU hw
  have hη := h.pos
  have hc := Spread.targets hd1 G (fun _ => univ) (lane R) f hz (Nat.cast_le.mpr hi) hu
    (by simpa using hv) (fun c => Spread.charge hd1 (lane_count R hd hB c))
    (fun e _ => ideal (plain p) w e) (by positivity) hh
  simpa only [f,sum_const,card_univ,nsmul_eq_mul] using hc

end Pulse

end

end SpectralFactors
