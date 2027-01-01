module

/- Adapted from ProperPlex/Ratios/Main.lean of the library ProperPlex. -/

public import Splitting.Port.Ratios.Expense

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

theorem Rounded.ratio (hz : Rounded n (U.u e i) z) (h : Fine (n : ℝ) r M)
    (hs : Scale n r) (hx : sizeOne (U.u e i) ≤ (r : ℝ)/n) (hm : (m : ℝ) ≤ r)
    (hV : Fintype.card V ≤ 3*n) (hg : Geometry A n ρ q w)
    (hl : Law A n r ρ α k b D G p) (Γ : Gauges A ok) : Ratio A k p Γ n r z e i := by
  intro a ha
  obtain ⟨y,hy,hc⟩ := represents_box ha
  obtain ⟨t,ht,hu⟩ := weight_comparison h hg.three hl hy hc
    (fun f _ => hz.d_bound h hg.three f) (fun f _ => (hz.env h hg.three f).trans h.width_upper)
  refine ⟨Real.exp t,ht,h.real_exp (noise_small hs hg.three hl (in_double h.width_pos.le ha) e i) ?_⟩
  have h₁ := abs_le.mp (hu.trans (hz.expense h hx hm hV hg D))
  have h₂ := abs_le.mp (hz.action_small h hg hl)
  have h₃ := abs_le.mp (hz.slope_small h hg hl hy hc)
  have h₄ : 0 ≤ step n * radius n r ^ 3 := mul_nonneg h.step_pos.le (pow_nonneg h.radius_pos.le _)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄]

theorem shifts (h : Fine (n : ℝ) r M) (hs : Scale n r)
    (ha : 0 < α) (hu : α ≤ 1) (hm : (m : ℝ) ≤ r) (hcst : totalC m α ≤ r)
    (hV : Fintype.card V ≤ 3*n) (hg : Geometry A n ρ q w) (hc : Common A n r X G)
    (hl : Law A n r ρ α k b (active A X) G p) (U : Directions b A q w (active A X) p)
    (hb : Border A k p Γ n r b M) :
    ∀ j, ∃ s : Shift (model Γ hs hl U M) (step n) (slack n) (radius n r) j, s.Boundary := by
  rintro ⟨e,i⟩
  have hx := (U.total hg hs hc hV ha hu hl e i).trans
    (div_le_div_of_nonneg_right hcst (Nat.cast_nonneg _))
  obtain ⟨z,hz⟩ := rounded_exists h hx
  have hr := hz.ratio h hs hx hm hV hg hl Γ
  exact ⟨hz.shift h hg.three hs hl hr, hz.boundary h hg.three hs hl hr hb⟩

end

end ProperPlex.Central
