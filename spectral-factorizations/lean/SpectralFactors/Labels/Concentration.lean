module

public import SpectralFactors.Labels.Parts

@[expose] public section

/-! Concentration and expansion for one cell of a categorical assignment. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer

namespace Labels

variable {V I : Type} [Fintype I] {G H : Edges V} {e f : Finset V} {d : ℕ} {u : ℝ}

namespace Table

variable [Fintype V] (T : Table G I)

theorem degrees (hd : 1 ≤ d) (hg : Simple G) (hg' : ∀ x, deg G x ≤ d)
    (hh : H ⊆ G) (i : I) (hu : 0 < u) (ht : 4*time d*d ≤ u^2) :
    Guard T.law d 1 (fun ω => ∀ x,
      |(deg (H ∩ T.part ω i) x : ℝ) - ∑ e ∈ starAt H x, T.p e i| ≤ u) := by
  apply (Bonds.additive (U:=univ) hd (hg.sub hh) (fun x => (deg_mono hh x).trans (hg' x))
    (T.color_sparse i hh) hu ht).imp
  intro ω h x
  rw [T.inter_color hh,← T.color_star i hh]
  exact h x (mem_univ _)

theorem count (hd : 1 ≤ d) (hh : H ⊆ G) (i : I) (hu : 0 < u)
    (ht : 4*(time d + H.card / base d^10)*H.card ≤ u^2) :
    Guard T.law d 1 (fun ω =>
      |((H ∩ T.part ω i).card : ℝ) - ∑ e ∈ H, T.p e i| ≤ u) := by
  apply (Bonds.total hd (T.color_sparse i hh) hu ht).imp
  intro ω h
  rw [T.inter_color hh,← T.color_mass i hh]
  exact h

theorem expansion (hd : 1 ≤ d) (hg : Simple G) (hg' : ∀ x, deg G x ≤ d)
    (hh : H ⊆ G) (i : I) {S : Finset V} (hs : Carried H S)
    {p a : ℝ} (hp : 0 < p) (hlo : ∀ e ∈ H, p ≤ T.p e i) (hx : Expands H S a)
    (ht : 96*time d ≤ p*a) :
    Guard T.law d 1 (fun ω => Expands (H ∩ T.part ω i) S (p*a/2)) := by
  have he (e) (he : e ∈ H) : p ≤ (T.color i).density e := by
    rw [T.color_prob i (hh he)]
    exact hlo e he
  apply (Bonds.expansion hd (hg.sub hh) hs (fun x => (deg_mono hh x).trans (hg' x))
    (T.color_sparse i hh) hp he hx ht).imp
  intro ω h
  rw [T.inter_color hh]
  exact h

end Table

end Labels

end

end SpectralFactors
