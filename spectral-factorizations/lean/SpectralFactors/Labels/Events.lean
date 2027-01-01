module

public import SpectralFactors.Labels.Law

@[expose] public section

/-! Sampling arbitrary events on each label. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer

namespace Labels

variable {V I : Type} [Fintype I] {G H : Edges V} {e f : Finset V} {d : ℕ} {u : ℝ}

namespace Table

variable (T : Table G I)

def sample (A : Finset V → I → Prop) : Sample T.law (Finset V) where
  key := T.key
  hit e ω := A e (T.label ω e)
  dep e := by
    intro ω ω' he
    exact congrArg (A e) (T.label_dep e ω ω' he)

lemma sparse (A : Finset V → I → Prop) (hh : H ⊆ G) (i : T.law.ι) :
    ((T.sample A).bag H i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨he,h₁⟩ := (T.sample A).mem_bag.mp he
  obtain ⟨hf,h₂⟩ := (T.sample A).mem_bag.mp hf
  exact T.key_inj (hh he) (hh hf) (h₁.trans h₂.symm)

lemma marginal (A : Finset V → I → Prop) (he : e ∈ G) :
    (T.sample A).density e = ∑ i, if A e i then T.p e i else 0 :=
  T.prob he (A e)

def color (i : I) := T.sample (fun _ j => j = i)

lemma color_sparse (i : I) (hh : H ⊆ G) (c : T.law.ι) :
    ((T.color i).bag H c).card ≤ 2 :=
  (T.sparse _ hh c).trans (by decide)

lemma color_prob (i : I) (he : e ∈ G) :
    (T.color i).density e = T.p e i := T.prob_label he i

lemma color_mass (i : I) (hh : H ⊆ G) :
    (T.color i).mass H = ∑ e ∈ H, T.p e i :=
  sum_congr rfl fun _ he => T.color_prob i (hh he)

lemma color_star (i : I) (hh : H ⊆ G) (x : V) :
    (T.color i).mass (starAt H x) = ∑ e ∈ starAt H x, T.p e i :=
  T.color_mass i ((star_sub _ _).trans hh)

end Table

end Labels

end

end SpectralFactors
