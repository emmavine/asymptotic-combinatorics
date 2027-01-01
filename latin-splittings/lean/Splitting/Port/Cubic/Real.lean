module

/- Adapted from ProperPlex/Cubic/Real.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Weight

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

theorem re_lower {w z : ℂ} {B d R : ℝ} (hr : 0 < R)
    (hp : NearPhase z w (3/R)) (he : ‖z‖ = B*d)
    (hu : d ≤ 2) (hd : |d-1| ≤ 4/R) (hb : 0 ≤ B) :
    B * (w.re - 10/R) ≤ z.re := by
  have hh := (Complex.abs_re_le_norm _).trans hp.close
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    he] at hh
  have hz : |w.re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hp.unit
  have hx : |(d-1)*w.re| ≤ 4/R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans hd
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hb
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hb)
    (by positivity : 0 ≤ 3/R)
  rw [show 10/R = 4/R + 2 * (3/R) by ring]
  linarith only [h₁,h₂,(abs_le.mp hh).1]

theorem gain_budget (hr : Ready N R L) : 10 / R ≤ gain L / 2 := by
  have hp := hr.r_pos
  have he := Real.exp_pos (cost L)
  have hc := hr.need
  unfold requirement at hc
  unfold gain
  field_simp
  have hh := le_mul_of_one_le_right (by positivity : 0 ≤ 200 * Real.exp (cost L))
    (one_le_pow₀ hr.one (n := 3))
  linarith only [hh,hc,he]

theorem Low.re_lower (ha : Low A D r a) (hs : Scale n r) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) (hl : Law A n r ρ α k b D G p)
    (hm : (m : ℝ) ≤ r) (hk : ∀ i, ok (k i)) (hr : Ready n r L)
    (hc : Stationary A D p a (1 / (r : ℝ))) (hz : z ∈ box Γ b M (width n r)) :
    Real.exp (-action A D p (angles a) / 2) * gridWeight A k p z *
      ((expansion A D p a z).re - gain L / 2) ≤ (integrand A k p (angles (a+z))).re := by
  obtain ⟨d,hd,_,hu,hv⟩ := ha.weight hs h hg hl hc hz
  have hb := mul_nonneg (Real.exp_pos (-action A D p (angles a) / 2)).le
    (gridWeight_nonneg A k p z)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (gain_budget hr) _) hb).trans
    (Central.re_lower h.r_pos (ha.phase hs h hg hl hm hk hz) hd hu hv hb)

end

end ProperPlex.Central
