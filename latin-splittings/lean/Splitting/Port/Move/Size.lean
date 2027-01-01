module

/- Adapted from ProperPlex/Move/Size.lean of the library ProperPlex. -/

public import Splitting.Port.Move.Round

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

theorem Rounded.size (hz : Rounded n x z) (hV : Fintype.card V ≤ 3*n) :
    sizeOne (angles z) ≤ step n * sizeOne x + 3*m*(n : ℝ)/M := by
  have hc : (Fintype.card (Free b) : ℝ) ≤ m := by exact_mod_cast Covariance.free_card b
  have hd : (Fintype.card V : ℝ) ≤ 3*(n : ℝ) := by exact_mod_cast hV
  have hs : 0 ≤ step n := by unfold step; positivity
  have ht (i v) : |angles z i v| ≤ step n * |x i v| + 1/(M : ℝ) := by
    have hh := hz.close i v
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
    calc
      _ = |step n * x i v + (angles z i v - step n * x i v)| := by
        rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by rw [abs_mul,abs_of_nonneg hs]) hh)
  apply (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun v _ => ht i v))).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  apply add_le_add le_rfl
  calc
    _ = (Fintype.card (Free b) : ℝ) * (Fintype.card V : ℝ) / M := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((mul_le_mul hc hd (by positivity)
      (by positivity)).trans_eq (by ring)) (by positivity)

theorem Rounded.total (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (hx : sizeOne x ≤ (r : ℝ)/n) (hm : (m : ℝ) ≤ r)
    (hV : Fintype.card V ≤ 3*n) : (n : ℝ) * sizeOne (angles z) ≤ 2*r*step n := by
  have hn := h.n_pos
  have hp := h.pos
  have hs := h.step_pos
  have a1 : (n : ℝ) * (step n * sizeOne x) ≤ r * step n :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hs.le) hn.le).trans_eq
      (by field_simp)
  have a2 : (n : ℝ) * (3*m*(n : ℝ)/M) ≤ r * step n := by
    calc
      _ = (m : ℝ) * (3 * (n : ℝ)^2/M) := by ring
      _ ≤ _ := by
        apply mul_le_mul hm _ (by positivity) (by positivity)
        apply le_trans _ (mul_le_of_le_one_right hs.le (show slack n ≤ 1 from
          div_le_one_of_le₀ (one_le_pow₀ h.n_one) (by positivity)))
        apply le_trans _ h.cost
        gcongr
        norm_num
  apply (mul_le_mul_of_nonneg_left (hz.size hV) hn.le).trans
  rw [mul_add]
  linarith only [a1,a2]

theorem Rounded.mass (hz : Rounded n x z) (h : Fine (n : ℝ) r M)
    (hx : sizeOne x ≤ (r : ℝ)/n) (hm : (m : ℝ) ≤ r)
    (hV : Fintype.card V ≤ 3*n) (hg : Geometry A n ρ q w) (D : Finset E) :
    ∑ e ∈ D, envelope A z e ≤ 32*r*step n := by
  apply (envelope_total hg.reg D z).trans
  rw [mul_assoc]
  have hw := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hg.degree_hi : (ρ : ℝ) ≤ n) (size_pos (angles z))
  exact (mul_le_mul_of_nonneg_left (hw.trans (hz.total h hx hm hV))
    (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

end

end ProperPlex.Central
