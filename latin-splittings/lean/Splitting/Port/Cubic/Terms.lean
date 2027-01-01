module

/- Adapted from ProperPlex/Cubic/Terms.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Sum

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

variable {f : E} {N R P : ℝ} {h : Fine (n : ℝ) r M}

variable {T : ℝ} {w₁ w₂ : E → ℝ}

open Transfer

variable {g : Domain b V M}

theorem third_scalar {u d x H B : ℝ} (hu : 0 ≤ u) (hd : |d| ≤ H) (hh : H ≤ B)
    (hx : |x| ≤ B) :
    |-(u)/6 * (d+x)^3 - (-(u)/6 * x^3 + (-u)*d/2*x^2)| ≤ u * (H^2 * B) := by
  rw [show -(u)/6 * (d+x)^3 - (-(u)/6 * x^3 + (-u)*d/2*x^2) =
    -(u * (d^2 * ((d+3*x)/6))) by ring,abs_neg,abs_mul,abs_of_nonneg hu,abs_mul,abs_pow]
  apply mul_le_mul_of_nonneg_left _ hu
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hd 2) _ (abs_nonneg _) (sq_nonneg _)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6),div_le_iff₀ (by norm_num : (0:ℝ) < 6)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [hd,hh,hx,abs_nonneg x]

theorem Low.cubic_error (ha : Low A D r a) (hs : Scale n r) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hl : Law A n r ρ α k b D G p) (hz : z ∈ box Γ b M (width n r)) :
    |third A D p a z - (cubicPhase A D p z + mixedPhase A D p a z)| ≤ 1/(r : ℝ) := by
  rw [third,cubicPhase,mixedPhase,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hr := h.r_pos
  apply le_trans _ ((ha.cube_cost h).trans (show 4096/(r : ℝ)^2 ≤ 1/r by
    field_simp
    linarith only [h.high]))
  refine sum_le_sum fun e he => ?_
  rw [cubicCell,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun i => p e i * (envelope A a e ^ 2 * (16 / (r : ℝ)^6))) ?_).trans_eq
  · rw [← sum_mul,hl.total,one_mul]
  intro i _
  exact third_scalar (hl.nonneg e i) (noise_le_envelope hl a e i)
    (ha.envelope_le he) ((noise_box hs ht hl (in_double h.width_pos.le hz) e i).trans h.width_bound)

end

end ProperPlex.Central
