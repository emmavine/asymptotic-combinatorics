module

/- Adapted from ProperPlex/Central/Base.lean of the library ProperPlex. -/

public import Splitting.Port.Diagonal.Main
public import Splitting.Port.GridBox.Main
public import ProperPlex.Window.Main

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

/-- Local arguments in radians with their cell means removed. -/
def noise (A : E → Finset V) (p : E → Fin m → ℝ)
    (a : Domain b V M) (e : E) (i : Fin m) :=
  centered (p e) (cellLift A a e) i

def cubic (D : Finset E) (p : E → Fin m → ℝ) (j : E × Fin m) :=
  if j.1 ∈ D then -(p j.1 j.2) / 6 else 0

def tilt (A : E → Finset V) (D : Finset E) (p : E → Fin m → ℝ)
    (a : Domain b V M) (j : E × Fin m) :=
  if j.1 ∈ D then -(p j.1 j.2) * noise A p a j.1 j.2 / 2 else 0

def model (Γ : Gauges A ok) (hs : Scale n r) (hl : Law A n r ρ α k b D G p)
    (U : Directions b A q w D p) (M : ℕ) [NeZero M] :
    Box (Domain b V M) (E × Fin m) where
  S := box Γ b M (width n r)
  μ a := gridWeight A k p a / boxMass A k p Γ b M (width n r)
  pos a _ := div_nonneg (gridWeight_nonneg _ _ _ a) (zero_le_one.trans
    (one_le_boxMass _ _ hl.total _ _ _ (growth_of_scale hs).width_pos.le))
  total := by
    have hh := one_le_boxMass A k hl.total Γ b M (growth_of_scale hs).width_pos.le
    rw [← sum_div]
    exact div_self (zero_lt_one.trans_le hh).ne'
  X j a := noise A p a j.1 j.2
  A := cubic D p
  σ s t := U.sigma s.1 s.2 t.1 t.2

theorem noise_lift {ξ : Angles b V} (he : ∀ i, cellLift A a e i = radians A ξ e i)
    (p : E → Fin m → ℝ) (i : Fin m) :
    noise A p a e i = form A p e i ξ := by
  rw [noise,form,funext he]

theorem noise_box (hs : Scale n r) (ht : triples A)
    (hl : Law A n r ρ α k b D G p) (ha : a ∈ box Γ b M (2*width n r))
    (e : E) (i : Fin m) :
    |noise A p a e i| ≤ 96 * width n r := by
  obtain ⟨g,_,hz,he,_⟩ := box_lift hs ht ha
  rw [noise_lift (he e)]
  have hw := (growth_of_scale hs).width_pos
  exact (form_max ht hl (by positivity) hz _ _).trans_eq (by ring)

theorem noise_small (hs : Scale n r) (ht : triples A)
    (hl : Law A n r ρ α k b D G p) (ha : a ∈ box Γ b M (2*width n r))
    (e : E) (i : Fin m) :
    |noise A p a e i| ≤ radius n r := by
  apply (noise_box hs ht hl ha e i).trans
  unfold radius width
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast hs.pow_step (by have := hs.large; omega : 96 ≤ r) (by decide : 2 < 3)

theorem in_double {w : ℝ} (hw : 0 ≤ w) (ha : a ∈ box Γ b M w) : a ∈ box Γ b M (2*w) :=
  box_mono _ _ _ (by linarith : w ≤ 2*w) ha

end

end ProperPlex.Central
