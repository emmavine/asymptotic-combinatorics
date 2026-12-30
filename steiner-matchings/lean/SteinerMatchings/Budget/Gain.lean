module

public import SteinerMatchings.Budget.Subset

@[expose] public section

/-! Large-order gains for all rows, with a separate gain away from the pooled diagonal. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

variable {u : Choice r j}

theorem gain_bounds (hh : 1 ≤ H) (hN : 0 < N) : 1 ≤ Scalar.gain H N ∧
    Scalar.gain H N ≤ H ∧ Scalar.gain H N ^ 6 ≤ N := by
  unfold Scalar.gain
  split
  · exact ⟨hh,le_rfl,by assumption⟩
  · exact ⟨le_rfl,hh,by rw [one_pow]; exact_mod_cast hN⟩

theorem Valid.common (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (l : ℕ) :
    Scalar.gain H (j+p)^j * (Scalar.units n p * ‖Rows.orderTerm w D k p l v j‖) ≤
    Scalar.size (price r R) (r+2) R n j p * damp (r+2) n (1-value w v) := by
  obtain ⟨h₁,h₂,h₃⟩ := gain_bounds g.ready.one g.positive
  refine g.sum hf hk hR l (pow_nonneg (zero_le_one.trans h₁) _) ?_
  intro u _
  refine ⟨fun _ => Scalar.gain H (j+p),
    ⟨fun _ => h₁,fun _ => h₂,fun _ _ => Or.inl h₃⟩,?_⟩
  simp

theorem Valid.one_gain (g : Valid w v R (j+p) β H D)
    (h₁ : ∃ i, u i ≠ none ∨ v = Laws.center n) :
    ∃ a : Fin j → ℝ, Gains w v p H u a ∧ H ≤ ∏ i, a i := by
  obtain ⟨i,hi⟩ := h₁
  refine ⟨fun t => if t=i then H else 1,⟨?_,?_,?_⟩,?_⟩
  · intro t
    split
    · exact g.ready.one
    · exact le_rfl
  · intro t
    split
    · exact le_rfl
    · exact g.ready.one
  · intro t ht
    split
    · rename_i he
      subst t
      exact Or.inr (hi.resolve_left (not_not.mpr ht))
    · left
      rw [one_pow]
      exact_mod_cast g.positive
  · simp

theorem Valid.fixed (g : Valid w v R (j+p) β H D) (hf : FreeMode v h p)
    (hk : (r+2)*k+h+D.card=n) (hR : 4*R ≤ n) (l : ℕ)
    (s : Finset (Choice r j))
    (hs : p ≤ 2 → ∀ u ∈ s, ∃ i, u i ≠ none ∨ v = Laws.center n) :
    (if p ≤ 2 then H else 1) * (Scalar.units n p * ‖∑ u ∈ s, Rows.item w D k p l v u‖) ≤
    Scalar.size (price r R) (r+2) R n j p := by
  have hh := g.ready.one
  have hc := price_one r R
  have hb := g.moment.pos
  have hu := units_nonneg n p
  have hz : 0 ≤ Scalar.size (price r R) (r+2) R n j p := by
    rw [Scalar.size,← g.scale]
    positivity
  refine le_trans ?_ (mul_le_of_le_one_right hz (damp_le (r+2) n (sub_nonneg.mpr g.data.le)))
  refine g.sum hf hk hR l (by split <;> positivity) ?_
  intro u hu
  split
  · rename_i hp
    exact g.one_gain (hs hp u hu)
  · refine ⟨fun _ => 1,⟨fun _ => le_rfl,fun _ => hh,fun _ _ => Or.inl ?_⟩,by simp⟩
    rw [one_pow]
    exact_mod_cast g.positive

end Budget

end

end SteinerMatchings
