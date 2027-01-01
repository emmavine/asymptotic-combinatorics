module

public import ArrayPermanents.Extrema.Faithful
public import ArrayPermanents.Law.Products

@[expose] public section

/-! Removing amplitudes at a bounded counting cost. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {u v : Point d n} {M C K : ℝ}

theorem telescope {X : Type*} (S : Finset X) (f g : X → ℂ)
    (hM : 1 ≤ M) (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ M^S.card * ∑ i ∈ S, ‖f i-g i‖ := by
  have hp : 0 ≤ M := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hprod : ‖∏ j ∈ S, f j‖ ≤ M^S.card := by
      rw [norm_prod]
      simpa using prod_le_prod₀ (s:=S) (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ,sum_insert hi,mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ S, f j) _).trans
      (add_le_add ?_ ?_)
    · rw [← sub_mul,norm_mul,mul_comm (M^S.card * M)]
      exact mul_le_mul_of_nonneg_left
        (hprod.trans (le_mul_of_one_le_right (by positivity) hM)) (norm_nonneg _)
    · rw [← mul_sub,norm_mul,mul_comm (M^S.card),mul_assoc]
      exact mul_le_mul (hg _) ih (norm_nonneg _) hp

theorem norm_eval_sub (hw : Polystochastic w) (u v : Point d n) :
    ‖eval w u - eval w v‖ ≤ ∑ x, prob w x * ‖monomial u x - monomial v x‖ := by
  unfold eval monomial
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.prob_nonneg x)])

theorem spin_near (h : Frame w u) (hk : n*(1-level w u) ≤ K) :
    Rays (8*K) u (spin u) := by
  intro i
  refine ⟨1,norm_one,?_⟩
  simp only [one_mul,spin]
  refine (sum_le_sum (s:=univ) (fun t _ =>
    PerfectCovers.Half.Round.projection_error (u (i,t)))).trans ?_
  exact (h.loss i).trans (by linarith)

theorem frame_sup (h : Frame w u) (p : Coord d n) : ‖u p‖ ≤ 2 := by
  have hl := h.large
  exact (h.sup p).trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

theorem spin_eval (hd : 2 ≤ d) (hw : Polystochastic w) (h : Frame w u)
    (hk : n*(1-level w u) ≤ K) :
    (n:ℝ) * ‖eval w (spin u) - eval w u‖ ≤ 2^d * ((d:ℝ) * (8*K)) := by
  let f (i : Fin d) (t : Fin n) := |‖u (i,t)‖^2 - 1|
  have hn := h.size
  have he (x : Cell d n) : ‖monomial (spin u) x - monomial u x‖ ≤ 2^d * ∑ i, f i (x i) := by
    have hh := telescope univ (fun i => spin u (i,x i)) (fun i => u (i,x i))
      (show (1:ℝ) ≤ 2 by norm_num) (fun i => by rw [spin_flat]; norm_num)
      (fun i => frame_sup h _)
    rw [card_univ,Fintype.card_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => PerfectCovers.Stability.unit_defect _) (by positivity))
  have hb (i : Fin d) : (n:ℝ) * (∑ x, prob w x * f i (x i)) ≤ 8*K := by
    rw [hw.one_real hd hn i (f i),mul_div_cancel₀ _ (by positivity)]
    exact (h.loss i).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left (norm_eval_sub hw (spin u) u) (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ (n:ℝ) * ∑ x, (2:ℝ)^d * ∑ i, prob w x * f i (x i) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he x) (hw.prob_nonneg x)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_sum]
      simpa using (sum_le_sum (s:=univ) fun i _ => hb i)

/-- The factor C scales the cost, so the rounding radius is independent of it. -/
def budget (d : ℕ) (C K : ℝ) : ℝ := 8*K + C*(2*K+2*(2^d*((d:ℝ)*(8*K))))

theorem spin_good (hd : 2 ≤ d) (hw : Polystochastic w) (hc : 0 ≤ C)
    (h : Frame w u) (hK : 0 ≤ K) (hk : n*(1-level w u) ≤ K) :
    faithful (tilt w C) (budget d C K) (spin u) := by
  refine ⟨spin_flat _,?_⟩
  rw [slack_eq (by omega) h.size hw hc (spin_flat _)]
  have he := spin_eval hd hw h hk
  rw [h.real] at he
  have hs := Complex.re_le_norm (eval w u - eval w (spin u))
  rw [Complex.sub_re,h.real,Complex.ofReal_re,norm_sub_rev] at hs
  have ht := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold budget
  rw [mul_assoc]
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hc)
  linarith

end

end ArrayPermanents.Extrema
