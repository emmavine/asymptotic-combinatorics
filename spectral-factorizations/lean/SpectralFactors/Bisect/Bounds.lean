module

public import SpectralFactors.Bisect.Statement

@[expose] public section

/-! The graph and its double as inputs for the restriction theorem. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double

variable {V : Type} [Fintype V] {P : FinProd} {G : Edges V} {U : Finset V}
    {d : ℕ} {L Q a ε p : ℝ} {R : Sample P (V × Bool)}

namespace Rules

variable (b : Rules d L Q a ε p)
include b

lemma hd : 1 ≤ d := by have := b.size; omega

lemma degree_bound (hu : Carried G U) (hc : Close G U Q ε) (x : V) :
    (deg G x : ℝ) ≤ 2*Q := by
  by_cases hx : x ∈ U
  · linarith only [(abs_le.mp (hc x hx)).2,b.margin,b.error]
  rw [deg_zero hu hx,Nat.cast_zero]
  linarith only [b.margin,b.error]

lemma degree_lower (hc : Close G U Q ε) {x : V} (hx : x ∈ U) :
    a ≤ deg G x := by linarith only [(abs_le.mp (hc x hx)).1,b.margin,b.gap]

lemma input (hs : Simple G) (hu : Carried G U) (hc : Close G U Q ε)
    (he : Expands (copies G) (tube U) a)
    (hb : ∀ i, (R.bag (tube U) i).card ≤ 4) (hp : ∀ x ∈ tube U, R.density x = p) :
    Restrict.Input (copies G) (tube U) R (2*Q) a 4 p p := by
  refine ⟨simple hs,carried hs hu,?_,?_,he,fun i => by exact_mod_cast hb i,?_⟩
  · intro x
    rw [degree hs]
    exact b.degree_bound hu hc _
  · intro x hx
    rw [degree hs]
    exact b.degree_lower hc (mem_tube.mp hx)
  intro x hx
  rw [hp x hx]
  exact ⟨le_rfl,le_rfl⟩

lemma expansion (z : Restrict.Input (copies G) (tube U) R (2*Q) a 4 p p) :
    Guard P d 2 (fun ω => Expands (induced (copies G) (R.sel (tube U) ω))
      (R.sel (tube U) ω) (p*a/64)) := by
  have ha : 0 < a := by linarith only [b.positive]
  have hL : 0 < L := by linarith only [b.large]
  have hQ : 0 < Q := by linarith only [ha,b.gap]
  refine Guard.expansion b.hd b.large (b.scale.trans (by linarith)) b.cap b.clock
    (by linarith only [b.large]) (by norm_num) b.probability ha
    (by linarith only [b.positive]) ?_ ?_ ?_ ?_ z
  · rw [div_le_iff₀ hL]
    linarith only [b.width]
  · linarith
  · linarith only [hQ,b.gap,mul_le_of_le_one_left ha.le b.probability_le]
  exact le_of_eq (by ring)

end Rules
end

end SpectralFactors.Bisect
