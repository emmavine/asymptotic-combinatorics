module

/- Adapted from ProperPlex/Envelope/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Envelope.Squares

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

theorem envelope_le {h : ℝ} (hh : ∀ i, |center (cell A (angles a) e i)| ≤ h) :
    envelope A a e ≤ 16 * h := by
  rw [envelope,cellLift,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi),← mul_assoc]
  exact mul_le_mul (by linarith only [Real.pi_lt_four]) (hh _) (abs_nonneg _) (by norm_num)

theorem envelope_max (ht : triples A) (ht' : 0 ≤ T)
    (hx : ∀ i v, |angles a i v| ≤ T) (e : E) : envelope A a e ≤ 48*T := by
  rw [show 48*T = 16 * (3*T) by ring]
  exact envelope_le (fun i => (turnDist_le_abs _).trans (cell_abs_le ht ht' hx e i))

theorem envelope_box (hs : Scale n r) (ht : triples A)
    (ha : a ∈ box Γ b M (2*width n r)) (e : E) : envelope A a e ≤ 96*width n r := by
  obtain ⟨g,_,hz,he,_⟩ := box_lift hs ht ha
  have hw := (growth_of_scale hs).width_pos
  rw [envelope,he,radians,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi),← mul_assoc]
  exact (mul_le_mul (by linarith only [Real.pi_lt_four] : 2 * (2 * Real.pi) ≤ 16)
    (cell_abs_le ht (by positivity) hz _ _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem envelope_load (A : E → Finset V) (a : Domain b V M) (e : E) :
    envelope A a e ≤ 16 * load A (angles a) e :=
  envelope_le (fun i => (turnDist_le_abs _).trans (load_abs A (angles a) i e))

theorem envelope_total (hr : regular A ρ) (D : Finset E) (a : Domain b V M) :
    ∑ e ∈ D, envelope A a e ≤ 16 * ρ * sizeOne (angles a) := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun e _ _ => envelope_nonneg A a e)).trans
  apply (sum_le_sum fun e _ => envelope_load A a e).trans_eq
  rw [← mul_sum,load_sum hr,mul_assoc]

end

end ProperPlex.Central
