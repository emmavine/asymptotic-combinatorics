module

public import SteinerMatchings.Budget.Letters

@[expose] public section

/-! Using the mixed estimate with the individual gains of the selected masks. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows

namespace Budget

variable {d n r R N k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {β H τ : ℝ}

open SteinerMatchings.Localization (bracket)
open Exposure (slots readSlot)

variable {a : Fin j → ℝ} {u : Choice r j}

def listGain (p : ℕ) (a : Fin j → ℝ) : Index j p → ℝ :=
  Sum.elim a (fun _ => 1)

structure Gains (w : Table (r+2) n) (v : Vec (Fin n)) (p : ℕ) (H : ℝ)
    (u : Choice r j) (a : Fin j → ℝ) : Prop where
  lower : ∀ i, 1 ≤ a i
  upper : ∀ i, a i ≤ H
  main : ∀ i, u i = none → a i ^ 6 ≤ ((j+p:ℕ):ℝ) ∨ v = Laws.center n

theorem Gains.pos (b : Gains w v p H u a) : 0 ≤ ∏ i, a i :=
  prod_nonneg fun i _ => zero_le_one.trans (b.lower i)

theorem Valid.average (g : Valid w v R (j+p) β H D) (b : Gains w v p H u a) :
    let M := bundle w v p u
    (∏ i, a i) * (∑ x, ‖Rows.coeff M x‖ * Exposure.weight β (light R H β (1-value w v) D v)
      (masks M) x) ≤ Exposure.constant (r+2) ^ (j+p) * β^(2*j+p) := by
  intro M
  have hh (i : Index j p) :
      Exposure.Measure w (Fintype.card (Index j p)) H (listGain p a i)
        (masks M i) (M i).positive := by
    rw [index_size]
    cases i with
    | inl i => exact Rows.measure g.data g.ready.pair (u i) (b.main i)
    | inr i => exact free_measure g.data _ _ _
  have ha (i : Index j p) : Exposure.Allow β H (listGain p a i) (masks M i).card := by
    cases i with
    | inl i =>
      refine allowance g.dimension g.moment.pos g.ready (b.lower i) (b.upper i) ?_
      change (row w v (u i)).mask.card = 1 → _
      have := row_lower w v (u i)
      intro he
      omega
    | inr i => exact allowance g.dimension g.moment.pos g.ready le_rfl g.ready.one (fun _ => rfl)
  have he := Exposure.mixed (D := light R H β (1-value w v) D v) hh g.data.bal g.data.rep
    (by rw [index_size]; exact g.funds) (fun i => (M i).nonempty) ha
  have hl : ∏ i, listGain p a i = ∏ i, a i := by
    rw [Fintype.prod_sum_type]
    simp [listGain]
  rw [hl,index_size] at he
  unfold M at he
  rw [width_sum] at he
  simpa only [Rows.coeff,norm_prod,Row.positive,M] using he

end Budget

end

end SteinerMatchings
