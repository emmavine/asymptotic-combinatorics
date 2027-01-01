module

public import ProperPlex.Colors.Assemble
public import ProperPlex.Colors.Cost

/-! # Simultaneous probabilities with the cost required for counting -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Selection Probabilities Colors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}
    {A : E → Finset V} {n r ρ q w : ℕ} {α η : ℝ} {k : Fin m → ℕ}
    {X : Finset V} {G : Finset E} {ok : ℕ → Prop}

/-- Use a large colour for the complement. All other colours keep their phase constraints.
The exponential majorant and its cost agree with the corresponding fields of ProductWitness. -/
theorem colors (hs : Scale n r) (ha : 0 < α) (hk : PartSizes α ρ ok k)
    (hη : 0 < η) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hp : ∀ i, ∃ f, Single A n r ρ (k i) (active A X) G f)
    (hr : colorOrder α m η ≤ r) :
    ∃ b p, Law A n r ρ α k b (active A X) G p ∧
      ∃ d : E → ℝ, (∀ e i, p e i ≤ ((k i : ℝ) / ρ) * Real.exp (d e)) ∧
        (∑ e, d e) ≤ η * Fintype.card E := by
  obtain ⟨b, hb⟩ := hk.2.2
  choose f hf using hp
  have hρ := hg.degree_pos hs.n_pos
  have hu := Colors.budget hs ha hη hr
  have h := assemble ha hk hρ hg.reg hb hu hf
  exact ⟨b, mix b f, h, price α η G, pointwise ha hη hk hρ hu h, total_price ha hs hg hc hu⟩

/-- After construction, the remaining hypothesis is just the central mass bound. -/
theorem product_of_law_mass (hs : Scale n r) (ha : 0 < α) (hk : PartSizes α ρ ok k)
    (hη : 0 < η) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hp : ∀ i, ∃ f, Single A n r ρ (k i) (active A X) G f)
    (hr : colorOrder α m η ≤ r)
    (hm : ∀ b p, Law A n r ρ α k b (active A X) G p →
        Real.exp (-η * Fintype.card E) ≤ mass A k p) : ProductWitness A ρ k η := by
  obtain ⟨b, p, hl, hd⟩ := colors hs ha hk hη hg hc hp hr
  exact hl.witness hd (hm b p hl)

end ProperPlex

end
