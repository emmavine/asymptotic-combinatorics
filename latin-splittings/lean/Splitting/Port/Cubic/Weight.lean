module

/- Adapted from ProperPlex/Cubic/Weight.lean of the library ProperPlex. -/

public import Splitting.Port.Cubic.Terms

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

theorem Low.weight (ha : Low A D r a) (hs : Scale n r) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) (hl : Law A n r ρ α k b D G p)
    (hc : Stationary A D p a (1 / (r : ℝ))) (hz : z ∈ box Γ b M (width n r)) :
    ∃ d : ℝ, gridWeight A k p (a+z) =
        Real.exp (-action A D p (angles a) / 2) * gridWeight A k p z * d ∧
      0 ≤ d ∧ d ≤ 2 ∧ |d-1| ≤ 4/(r : ℝ) := by
  obtain ⟨y,hy,hy'⟩ := represents_box hz
  have hr := h.r_pos
  have hu : ∀ i v, |y i v| ≤ 1 :=
    fun i v => (hy i v).trans (by linarith only [h.width_upper])
  obtain ⟨t,ht,he⟩ := weight_comparison h hg.three hl hy hy'
    (z := a) (fun e he i j => by rw [ha.diff hs he]; exact diff_le_envelope _ _ _ _ _)
    (fun e he => (ha.envelope_le he).trans (short_scale hs))
  have hi := abs_le.mp (hc y hu)
  have he' := abs_le.mp (he.trans (ha.log_bound hs h hg))
  let v := t + action A D p (angles a) / 2
  have hv : |v| ≤ 2/(r : ℝ) := by
    unfold v
    rw [show 2/(r : ℝ) = 2*(1/(r : ℝ)) by ring,abs_le]
    constructor <;> linarith only [he'.1,he'.2,hi.1,hi.2,one_div_pos.mpr hr]
  have hw : 4/(r : ℝ) ≤ 1 := (div_le_one hr).mpr (by linarith only [h.large])
  have hw' : 2/(r : ℝ) ≤ 1 := (div_le_one hr).mpr (by linarith only [h.large])
  have hu' := (Real.abs_exp_sub_one_le (hv.trans hw')).trans
    ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring : 2*(2/(r : ℝ)) = 4/(r : ℝ)))
  refine ⟨Real.exp v,?_,(Real.exp_pos _).le,by linarith only [(abs_le.mp hu').2,hw],hu'⟩
  rw [ht,mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  congr 2
  unfold v
  ring

theorem Low.phase (ha : Low A D r a) (hs : Scale n r) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) (hl : Law A n r ρ α k b D G p)
    (hm : (m : ℝ) ≤ r) (hk : ∀ i, ok (k i)) (hz : z ∈ box Γ b M (width n r)) :
    NearPhase (integrand A k p (angles (a+z))) (expansion A D p a z) (3/(r : ℝ)) := by
  have hx := (ha.character hs h hg.three hl hk hz).phase_shift (ha.cubic_error hs h hg.three hl hz)
  refine ⟨hx.unit,hx.close.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
  exact (add_le_add (add_le_add (ha.tail_bound hs h hg) (h.linear_budget hm)) le_rfl).trans_eq (by ring)

end

end ProperPlex.Central
