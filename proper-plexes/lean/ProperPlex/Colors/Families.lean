module

public import ProperPlex.Colors.Main
public import ProperPlex.Probabilities.Families

/-! # The law and cost for Latin squares and Steiner triple systems -/

@[expose] public section

noncomputable section

namespace ProperPlex

open Finset Selection Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}
    {A : E → Finset V} {n r ρ q w : ℕ} {α η : ℝ} {k : Fin m → ℕ} {ok : ℕ → Prop}

/-- Common exceptional sets, the law, and the cost estimate. -/
def ColorLaws (A : E → Finset V) (n r ρ : ℕ) (α : ℝ) (k : Fin m → ℕ) (η : ℝ) : Prop :=
  ∃ X G, Common A n r X G ∧ ∃ b p, Law A n r ρ α k b (active A X) G p ∧
    ∃ d : E → ℝ, (∀ e i, p e i ≤ ((k i : ℝ) / ρ) * Real.exp (d e)) ∧
      (∑ e, d e) ≤ η * Fintype.card E

theorem ColorLaws.witness (hl : ColorLaws A n r ρ α k η)
    (hm : ∀ X G, Common A n r X G → ∀ b p, Law A n r ρ α k b (active A X) G p →
        Real.exp (-η * Fintype.card E) ≤ mass A k p) : ProductWitness A ρ k η := by
  obtain ⟨X, G, hc, b, p, hl, hd⟩ := hl
  exact hl.witness hd (hm X G hc b p hl)

theorem Probabilities.Available.laws (h : Available A n r ρ ok)
    (hs : Scale n r) (ha : 0 < α) (hk : PartSizes α ρ ok k)
    (hη : 0 < η) (hg : Geometry A n ρ q w) (hr : colorOrder α m η ≤ r) :
    ColorLaws A n r ρ α k η := by
  obtain ⟨X, G, hc, hp⟩ := h
  refine ⟨X, G, hc, colors hs ha hk hη hg hc (fun i => hp _ (hk.2.1 i).2 ?_) hr⟩
  exact (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hk.1

theorem latin_laws {L : Square n} (hL : IsLatin L) (hs : Scale n r) (ha : 0 < α)
    (hk : PartSizes α n (latinOK n) k) (hη : 0 < η) (hr : colorOrder α m η ≤ r) :
    ColorLaws (latin L) n r n α k η :=
  (latin_available hs hL).laws hs ha hk hη (latin_geometry hL) hr

theorem steiner_laws {B : System n} (hB : IsSteiner B) (hs : Scale n r) (ha : 0 < α)
    (hk : PartSizes α ((n - 1) / 2) (steinerOK n) k) (hη : 0 < η)
    (hr : colorOrder α m η ≤ r) : ColorLaws (steiner B) n r ((n - 1) / 2) α k η :=
  have hn := (show 9 ≤ phaseOrder by decide).trans (phase_parameters hs).1
  (steiner_available hs hB).laws hs ha hk hη (steiner_geometry hB hn) hr

end ProperPlex

end
