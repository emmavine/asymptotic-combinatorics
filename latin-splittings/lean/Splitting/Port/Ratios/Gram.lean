module

/- Adapted from ProperPlex/Ratios/Gram.lean of the library ProperPlex. -/

public import Splitting.Port.Ratios.Budget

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

theorem Rounded.slope_eq (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (ht : triples A) (hl : Law A n r ρ α k b D G p) (y : Angles b V) :
    Fourier.slope A D p (angles z) y / 2 = gram A D p (angles z) y := by
  simp_rw [Fourier.slope,hz.diff h ht,increment,cov_pairs (hl.total _),← mul_sum,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem Rounded.action_small (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) (hl : Law A n r ρ α k b D G p) :
    |action A D p (angles z) / 2| ≤ step n * (radius n r ^ 3 / 64) := by
  have he := h.step_pos
  have hu (e) : pairAvg (p e) (fun i j => d A (angles z) e i j ^ 2) ≤ (96*step n)^2 := by
    rw [← pairAvg_const (hl.total e) ((96*step n)^2)]
    apply pairAvg_mono (hl.nonneg e)
    intro i j
    rw [hz.diff h hg.three,sq_le_sq]
    exact (increment_abs_le hg.three (by positivity) hz.bound e i j).trans
      ((le_of_eq (by ring : 48 * (2 * step n) = 96 * step n)).trans (le_abs_self _))
  have hs := sum_le_sum (s := D) fun e _ => hu e
  rw [sum_const,nsmul_eq_mul] at hs
  have hc := (hs.trans (mul_le_mul_of_nonneg_right (cells_count hg D) (sq_nonneg _))).trans
    (h.square_budget.trans (mul_le_mul_of_nonneg_left h.cube_budget he.le))
  have hn := action_nonneg hl.nonneg A D (angles z)
  rw [abs_of_nonneg (by positivity : 0 ≤ action A D p (angles z)/2)]
  unfold pairAvg at hc
  unfold action at *
  linarith only [hn,hc]

theorem Rounded.slope_small (hz : Rounded n (U.u e i) z) (h : Fine (n : ℝ) r M)
    (hg : Geometry A n ρ q w) (hl : Law A n r ρ α k b D G p)
    (hy : ∀ i v, |y i v| ≤ width n r) (ha : Represents A a y) :
    |Fourier.slope A D p (angles z) y / 2 - step n * noise A p a e i| ≤
      step n * (radius n r ^ 3 / 64) := by
  have he := h.step_pos
  have hp := h.pos
  have hw := h.width_pos
  have hc := ha.lift h hg.three (fun i v => (hy i v).trans (by linarith only [hw]))
  rw [hz.slope_eq h hg.three hl,noise_lift (hc e),← U.represents]
  have hi := gram_add A D p (angles z - step n • U.u e i) (step n • U.u e i) y
  rw [sub_add_cancel,gram_scale] at hi
  rw [hi,add_sub_cancel_right]
  have hu (f) : |∑ j, p f j * form A p f j (angles z - step n • U.u e i) *
      form A p f j y| ≤ 48/(M : ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (g := fun j => p f j * (48/(M : ℝ))) ?_).trans_eq
    · rw [← sum_mul,hl.total,one_mul]
    intro j _
    rw [abs_mul,abs_mul,abs_of_nonneg (hl.nonneg _ _)]
    have hf := form_max hg.three hl (by positivity) hz.close f j
    have hh := form_max hg.three hl hw.le hy f j
    exact (mul_le_of_le_one_right (mul_nonneg (hl.nonneg _ _) (abs_nonneg _))
      (by linarith only [hh,h.width_upper,hw])).trans
      (mul_le_mul_of_nonneg_left (hf.trans_eq (by ring)) (hl.nonneg _ _))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun f _ => hu f).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans _ (h.cost.trans (mul_le_mul_of_nonneg_left h.cube_budget he.le))
  rw [← mul_div_assoc,mul_comm _ (48:ℝ)]
  apply div_le_div_of_nonneg_right _ hp.le
  exact mul_le_mul (by norm_num) (cells_count hg D) (by positivity) (by norm_num)

end

end ProperPlex.Central
