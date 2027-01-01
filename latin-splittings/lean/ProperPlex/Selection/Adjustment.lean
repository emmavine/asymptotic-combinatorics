module

public import ProperPlex.Selection.GridParameters

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

open Transfer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n r : ℕ} {ok : ℕ → Prop}
  {Γ : Gauges A ok} {C c : ℝ}

namespace Stage

variable {s : Stage V E r}

variable {k : ℕ}

theorem Valid.retained_loss (h : s.Valid C n q A Γ)
    (hs : Scale n r) (hg : Geometry A n ρ q w) :
    (univ \ retained A s.X s.B).card ≤ n * r^25 := by
  have hr : 48 ≤ r := by have := hs.large; omega
  exact hg.retained_loss hs (h.letter_bound hr) (h.cell_bound hr)

theorem Valid.many (h : s.Valid C n q A Γ) (hs : Scale n r) (hg : Geometry A n ρ q w) :
    16*n*r^50 < (retained A s.X s.B).card :=
  hg.many_retained hs (h.retained_loss hs hg)

theorem Final.adjust (h : s.Final C n q A Γ ((n : ℝ)^20))
    (hs : Scale n r) (hg : Geometry A n ρ q w)
    (ha : ArithmeticLaw A n q w (r^50) ok) (hk : ok k) :
    ∃ W : E → ℝ, (∀ e ∉ active A s.X, W e = 0) ∧ (∀ v, starSum A W v = 0) ∧
      (∀ e, |W e| ≤ 1 / (r : ℝ)^3) ∧
      Matched A (retained A s.X s.B) q w k r s.θ (s.rows A) W n := by
  have hh := h.toValid.many hs hg
  have hb := h.toValid.letter_bound (by have := hs.large; omega)
  have hc := hs.reserve_cost hb (reserved_card hg.three hg.linear s.X)
  have hd := h.stable.compatible (retained_supported hg.three _ _ _) hh hc ha (s.lifts A) hk
  exact adjust_grid hs hg (lt_of_le_of_lt (Nat.zero_le _) hh) (s.lifts A) hd

end Stage

end

end ProperPlex.Selection
