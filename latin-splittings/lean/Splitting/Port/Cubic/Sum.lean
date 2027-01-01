module

/- Adapted from ProperPlex/Cubic/Sum.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Mixed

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

theorem Low.cube_cost (ha : Low A D r a) (h : Fine (n : ℝ) r M) :
    ∑ e ∈ D, envelope A a e ^ 2 * (16 / (r : ℝ)^6) ≤ 4096 / (r : ℝ)^2 := by
  have hr := h.r_pos
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right ha.envelope_sq_sum (by positivity :
    0 ≤ 16 / (r : ℝ)^6)).trans_eq
  field_simp
  ring

theorem Low.tail_bound (ha : Low A D r a) (hs : Scale n r) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) :
    tail5 A D a (96*width n r) ≤ 1 / (r : ℝ) := by
  have hr := h.r_pos
  have hw := h.width_pos
  have h₀ : 16 / (r : ℝ)^6 ≤ 1 := (short_scale hs).trans (by norm_num)
  apply (sum_le_sum fun e he => fifth_le (envelope_nonneg A a e)
    (by positivity : 0 ≤ 96*width n r) (ha.envelope_le he) h₀).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have h₁ := (mul_le_mul_of_nonneg_right (cells_count hg D)
    (by positivity : 0 ≤ (96*width n r)^5)).trans h.width_fifth
  apply (mul_le_mul_of_nonneg_left (add_le_add (ha.cube_cost h) h₁)
    (by norm_num : (0:ℝ) ≤ 384)).trans
  field_simp
  linarith only [h.high]

theorem Low.log_bound (ha : Low A D r a) (hs : Scale n r) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) :
    expense A D a (96*width n r) ≤ 1 / (r : ℝ) := by
  have hr := h.r_pos
  have hw := h.width_pos
  have h₀ : 16 / (r : ℝ)^6 ≤ 1 := (short_scale hs).trans (by norm_num)
  apply (sum_le_sum fun e he => mixed_le (envelope_nonneg A a e)
    (by positivity) (ha.envelope_le he) h.width_bound h₀).trans
  rw [sum_add_distrib,← mul_sum]
  conv_lhs => rhs; rw [← sum_mul,← mul_sum]
  have h₁ : 8 * (∑ e ∈ D, envelope A a e) * (96*width n r)^3 ≤ 128 * (1/(r : ℝ)^2) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha.envelope_sum hg)
      (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ (96*width n r)^3)).trans
    convert mul_le_mul_of_nonneg_left h.width_cube (by norm_num : (0:ℝ) ≤ 128) using 1
    ring
  apply (add_le_add (mul_le_mul_of_nonneg_left (ha.cube_cost h)
    (by norm_num : (0:ℝ) ≤ 24)) h₁).trans
  field_simp
  linarith only [h.high]

end

end ProperPlex.Central
