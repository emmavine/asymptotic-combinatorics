module

public import SpectralFactors.Heavy.Add

@[expose] public section

/-! Uniform interval estimates for the total weight of a sparse part. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Letters Budget Pulse

namespace Heavy

variable {V X : Type} [Fintype V] [Fintype X] {A : Finset V} {B d : ℕ}
variable {μ : V → X → ℝ} {w : V → V → X → X → ℝ} {η U u D M l h ε : ℝ} {x y : V}
variable {P : FinProd} {G : Edges V} {R : Code P B μ η}

/-- An interval estimate uniform in the order of the graph and its internal degrees. -/
theorem sum_bounds (R : Code P B μ η) (hg : Simple G) (z : Tests G M B d η U u ε)
    (hw : Bounded G w U) (hs : SymmetricOn G w) (ht : Targets G (high G M) μ w l h)
    (hl : 0 ≤ l) (hu : l ≤ U) (hh : 0 ≤ h) (he : U*(2*M)^2 ≤ ε*G.card) :
    Guard P d (1+8*M) (fun ω =>
      Range l h G.card (4*ε*G.card) (∑ e ∈ G, value w (fun x => R.word x ω) e)) := by
  apply (estimate R hg z hw hs ht hl hu hh).imp
  intro ω hω
  have hc := high_size hg z.pos z.heavy
  have hm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) z.top).trans he
  exact hω.mono (by linarith) (by linarith)

theorem constant_sum (R : Code P B μ η) (hg : Simple G) (z : Tests G M B d η U u ε)
    (hw : Bounded G w U) (hs : SymmetricOn G w) (ht : Targets G (high G M) μ w l l)
    (hl : 0 ≤ l) (hu : l ≤ U) (he : U*(2*M)^2 ≤ ε*G.card) :
    Guard P d (1+8*M) (fun ω =>
      |(∑ e ∈ G, value w (fun x => R.word x ω) e) - l*G.card| ≤ 4*ε*G.card) :=
  (sum_bounds R hg z hw hs ht hl hu hl he).imp (fun _ h => h.absolute)

end Heavy

end

end SpectralFactors
