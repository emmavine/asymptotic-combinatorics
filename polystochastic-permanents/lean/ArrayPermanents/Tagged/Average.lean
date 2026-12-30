module

public import ArrayPermanents.Tagged.Letters

@[expose] public section

/-! Proper marginals control all the conditional means. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal SteinerMatchings SteinerMatchings.Exposure Real

namespace Tagged

variable {d n N : ℕ} {β H : ℝ} {D : Fin (d*n) → ℝ} {w : Weights d n}

def bound (d : ℕ) : ℝ := 2^(d+1)

def rowPrice (d : ℕ) : ℝ := bound d * (3*(d:ℝ))^d + 1

theorem rowPrice_pos (d : ℕ) : 0 < rowPrice d := by
  unfold rowPrice bound
  positivity

structure Row (w : Weights d n) (H : ℝ) (s : Finset (Fin d)) (μ : Weights d n) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  upper : ∀ x, μ x ≤ bound d * prob w x
  small : s.card = 2 → (∑ x, μ x) * H^6 ≤ 1

theorem proper_mean (hw : Polystochastic w) (b : Funds d (d*n) N β H D)
    {E : Finset (Fin (d*n))} (he : E.card ≤ d*N) (s : Finset (Fin d)) :
    ∑ x, prob w x * ∏ i ∈ properSet s, cost β (H^6) D E (tag i (x i)) ≤
      (3*(d:ℝ))^d := by
  have hd : 0 < d := by have := b.dim; omega
  have hn := (Nat.mul_pos_iff_of_pos_left hd).mp b.order
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [hw.prod_real hn (properSet_ne hd s) (fun i t => cost β (H^6) D E (tag i t))]
  refine (prod_le_prod₀ (s := properSet s) (fun i _ => div_nonneg
      (sum_nonneg fun _ _ => zero_le_one.trans (one_cost b.toCharge _ _)) (by positivity))
      (fun i _ => part_sum b he i)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by linarith) ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem Row.average {s : Finset (Fin d)} {μ : Weights d n} (h : Row w H s μ)
    (hw : Polystochastic w) (b : Funds d (d*n) N β H D)
    {E : Finset (Fin (d*n))} (he : E.card ≤ d*N) (a : ℝ) :
    ∑ x, μ x * conditional β H a D E s (letters x) ≤ rowPrice d := by
  simp only [conditional_eq,mul_add,sum_add_distrib,← sum_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_mean hw b he s)
      (by unfold bound; positivity))
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.upper x)
      (prod_nonneg fun _ _ => zero_le_one.trans (one_cost b.toCharge _ _))
  · split
    · exact h.small ‹_›
    · simp

end Tagged

end

end ArrayPermanents
