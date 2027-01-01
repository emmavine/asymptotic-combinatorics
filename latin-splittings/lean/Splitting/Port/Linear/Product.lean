module

/- Adapted from ProperPlex/Linear/Product.lean of the library ProperPlex. -/

public import Splitting.Port.Linear.Factor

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

theorem wave_close (t : ℝ) : ‖wave t - 1‖ ≤ 8 * turnDist t := by
  rw [(turns_center t).wave_eq,← wave_zero]
  change ‖Box.char (2*Real.pi*center t) - Box.char (2*Real.pi*0)‖ ≤ _
  apply (Box.char_lip _ _).trans
  rw [mul_zero,sub_zero,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

theorem Low.wave (h : Low A D r a) (hl : Law A n r ρ α k b D G p) (y : Angles b V) :
    NearPhase (Transfer.wave (imbalance A k D p a y)) 1 (8*m/(n : ℝ)^10) := by
  refine ⟨norm_one,?_⟩
  rw [wave_norm,Complex.ofReal_one,mul_one,one_mul]
  exact (wave_close _).trans ((mul_le_mul_of_nonneg_left (h.imbalance_small hl y)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

theorem decomposition (h : Fine (n : ℝ) r M) (ht : triples A)
    (hl : Law A n r ρ α k b D G p) (hk : ∀ i, ok (k i))
    (hz : z ∈ box Γ b M (width n r)) (a : Domain b V M) :
    ∃ y : Angles b V, integrand A k p (angles (a+z)) =
      (∏ e ∈ D, centerChar (p e) (together A p a z e)) * wave (imbalance A k D p a y) := by
  obtain ⟨g,hg,hx⟩ := mem_box.mp hz
  let y := angles (z-g)
  have hc : Represents A z y := hg.sub_cell z
  have he := hc.lift h ht (fun i v => (hx i v).trans (by linarith only [h.width_pos]))
  refine ⟨y,?_⟩
  rw [← hg.integrand_sub hk p (a+z),add_sub_assoc,(angles_add a (z-g)).integrand,
    integrand_active hl]
  change (∏ e ∈ D, Fourier.char (p e) (cell A (angles a + y) e)) *
    wave (-linear k (angles a + y)) = _
  rw [prod_congr rfl (fun e _ => factor (he e) a p),prod_mul_distrib,mul_assoc,
    ← wave_sum,← wave_add,imbalance,sub_eq_add_neg]

end

end ProperPlex.Central
