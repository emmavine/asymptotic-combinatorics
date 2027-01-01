module

public import SpectralFactors.Bisect.Statement

@[expose] public section

/-! Reduction to an orientation law and a simultaneous sampling certificate. -/

namespace SpectralFactors.Bisect

open Finset Real
open scoped Classical

noncomputable section

open ArcMarginals Double

variable {V : Type} [Fintype V] {P : FinProd} {G : Edges V} {U A : Finset V}
    {d : ℕ} {L Q a ε p : ℝ}

structure Selection (G : Edges V) (U : Finset V) (a ε p : ℝ)
    (R : Sample P (V × Bool)) (ω : P.Outcome) : Prop where
  expansion : Expands (induced (copies G) (R.sel (tube U) ω))
    (R.sel (tube U) ω) (p*a/64)
  neighbors : ∀ x ∈ tube U,
    |((R.sel (nbr (copies G) x) ω).card : ℝ) - p * deg G x.1| ≤ ε

def RestrictionStep : Prop :=
  ∀ {V : Type} [Fintype V] {P : FinProd} {G : Edges V} {U : Finset V}
    {d : ℕ} {L Q a ε p : ℝ} {R : Sample P (V × Bool)}, Rules d L Q a ε p →
    Simple G → Carried G U → Close G U Q ε → Expands (copies G) (tube U) a →
    (∀ i, (R.bag (tube U) i).card ≤ 4) → (∀ x ∈ tube U, R.density x = p) →
    Guard P d 3 (Selection G U a ε p R)

structure Orientation (G : Edges V) (U : Finset V) (ε : ℝ)
    (R : Sample P (V × Bool)) (A : P.Outcome → Finset V) : Prop where
  blocks : ∀ i, (R.bag (tube U) i).card ≤ 4
  uniform : ∀ x ∈ tube U, R.density x = 1/2
  selected : ∀ ω, R.sel (tube U) ω = transversal U (A ω)
  inside : ∀ ω, A ω ⊆ U
  balanced : ∀ ω, (A ω).card = (U \ A ω).card
  discrepancy : ∀ ω,
    |(∑ x ∈ A ω, (deg G x : ℝ)) - ∑ x ∈ U \ A ω, (deg G x : ℝ)| ≤ 2*ε

def PairStep : Prop :=
  ∀ {V : Type} [Fintype V] {G : Edges V} {U : Finset V} {Q ε : ℝ},
    Even U.card → 0 < ε → Close G U Q ε →
    ∃ (P : FinProd) (R : Sample P (V × Bool)) (A : P.Outcome → Finset V),
      Orientation G U ε R A

lemma degree_selected {W : Type} [Fintype W] {H : Edges W} {T : Finset W}
    (hs : Simple H) (hu : Carried H T) (R : Sample P W) (ω : P.Outcome)
    {x : W} (hx : x ∈ R.sel T ω) :
    deg (induced H (R.sel T ω)) x = (R.sel (nbr H x) ω).card := by
  rw [deg_induced hs hx,R.sel_inter (hu.nbr_sub _)]

lemma degree_transversal (hs : Simple G) (hu : Carried G U) (A : Finset V)
    {x : V} (hx : x ∈ U) :
    deg (induced (copies G) (transversal U A)) (embed A x) = deg (cut G A) x := by
  have he := (transversalBoundary (A := A) hs hu {x} (singleton_subset_iff.mpr hx)).2.2.2
  rw [show transversal {x} A = {embed A x} by simp [transversal],cut_singleton,
    cut_singleton] at he
  exact he

theorem assemble (hp : PairStep) (hr : RestrictionStep) : Bisection := by
  intro V _ G U d L Q a ε b hs hu hev hc he
  obtain ⟨P,R,A,h⟩ := hp hev b.error hc
  have hg := hr b hs hu hc he h.blocks h.uniform
  have hbase := Budget.base_two (by have := b.size; omega : 1 ≤ d)
  have pay : (3:ℝ) ≤ Budget.base d ^ 30 :=
    (show (3:ℝ) ≤ 2^30 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hbase _)
  obtain ⟨ω,_,hω⟩ := hg.exists_pos pay
  refine ⟨A ω,h.inside ω,h.balanced ω,h.discrepancy ω,?_,?_⟩
  · have hh := hω.expansion
    rw [h.selected,show (1/2:ℝ)*a/64 = a/128 by ring] at hh
    exact transfer hs hu hh
  intro x hx
  have hb : embed (A ω) x ∈ R.sel (tube U) ω := by rw [h.selected,mem_transversal_embed]; exact hx
  have hdeg := degree_selected (simple hs) (carried hs hu) R ω hb
  rw [h.selected,degree_transversal hs hu _ hx] at hdeg
  have hh := hω.neighbors _ (R.sel_sub _ _ hb)
  rw [← hdeg,one_div,inv_mul_eq_div] at hh
  exact hh
end

end SpectralFactors.Bisect
