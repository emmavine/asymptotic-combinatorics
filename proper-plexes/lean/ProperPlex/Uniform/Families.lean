module

public import ProperPlex.Uniform.Step

@[expose] public section

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

variable {ok : ℕ → Prop} {Γ : Gauges A ok}
  {U : Directions b A q w D p} {M : ℕ} [NeZero M] {L : ℝ} {a z : Domain b V M}
  {e : E} {i j : Fin m}

variable {K : ℝ}

variable {η : ℝ}

variable [NeZero n]

theorem Large.latin (h : Large α m η L n (logLevel n)) (ha : 0 < α) (hL : Adequate m α L)
    (hη : 0 < η) (hj : Combine α m η L n (logLevel n)) {S : Square n} (hS : IsLatin S)
    (hk : PartSizes α n (latinOK n) k) : ProductWitness (ProperPlex.latin S) n k η := by
  apply (latin_laws hS h.scale ha hk hη h.colors).witness
  intro X G hc b p hp
  have hw := latin_classes hS h.scale ha (cutoff_one m)
    (tailOrder_class.trans h.tails) hc hp
  exact h.mass ha hL hj (latin_geometry hS) hc hk hp (by simp)
    (latin_grid_gauges S h.scale.n_pos b _) hw

theorem Large.steiner (h : Large α m η L n (logLevel n)) (ha : 0 < α) (hL : Adequate m α L)
    (hη : 0 < η) (hj : Combine α m η L n (logLevel n)) {B : System n} (hB : IsSteiner B)
    (hk : PartSizes α ((n-1)/2) (steinerOK n) k) :
    ProductWitness (ProperPlex.steiner B) ((n-1)/2) k η := by
  apply (steiner_laws hB h.scale ha hk hη h.colors).witness
  intro X G hc b p hp
  have hw := steiner_classes hB h.scale ha (cutoff_one m)
    (tailOrder_class.trans h.tails) hc hp
  exact h.mass ha hL hj (steiner_geometry hB h.nine) hc hk hp (by rw [Fintype.card_fin]; omega)
    (steiner_grid_gauges hB h.scale.n_pos b (three_dvd_modulus n)) hw

end

end ProperPlex.Central
