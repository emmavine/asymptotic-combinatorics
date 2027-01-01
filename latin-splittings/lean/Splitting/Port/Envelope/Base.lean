module

/- Adapted from ProperPlex/Envelope/Base.lean of the library ProperPlex. -/

public import Splitting.Port.Low.Main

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

variable {H : E → ℝ} {T : ℝ}

/-- The factor two covers the removal of a cell mean or another component. -/
def peak (A : E → Finset V) (a : Domain b V M) (e : E) :=
  Classical.choose (exists_max_image univ (fun i => |cellLift A a e i|) ⟨b,mem_univ b⟩)

def envelope (A : E → Finset V) (a : Domain b V M) (e : E) :=
  2 * |cellLift A a e (peak A a e)|

theorem envelope_nonneg (A : E → Finset V) (a : Domain b V M) (e : E) :
    0 ≤ envelope A a e := by unfold envelope; positivity

theorem le_half (A : E → Finset V) (a : Domain b V M) (e : E) (i : Fin m) :
    |cellLift A a e i| ≤ envelope A a e / 2 := by
  have he := (Classical.choose_spec
    (exists_max_image univ (fun j => |cellLift A a e j|) ⟨b,mem_univ b⟩)).2 i (mem_univ i)
  rw [envelope,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact he

theorem diff_le_envelope (A : E → Finset V) (a : Domain b V M) (e : E) (i j : Fin m) :
    |cellLift A a e i - cellLift A a e j| ≤ envelope A a e := by
  exact (abs_sub _ _).trans ((add_le_add (le_half A a e i)
    (le_half A a e j)).trans_eq (by ring))

theorem noise_le_envelope (hl : Law A n r ρ α k b D G p) (a : Domain b V M)
    (e : E) (i : Fin m) : |noise A p a e i| ≤ envelope A a e := by
  apply (abs_sub _ _).trans
  exact (add_le_add (le_half A a e i) (Covariance.mean_bound (hl.nonneg e) (hl.total e)
    (le_half A a e))).trans_eq (by ring)

theorem Low.envelope_le (h : Low A D r a) (he : e ∈ D) :
    envelope A a e ≤ 16 / (r : ℝ)^6 :=
  (mul_le_mul_of_nonneg_left (h.lift_le he (peak A a e))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end

end ProperPlex.Central
