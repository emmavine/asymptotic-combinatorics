module

public import SteinerMatchings.Exposure.Domination

@[expose] public section

/-! Conditional integration for complex coefficients after taking absolute values. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal Real

namespace Exposure

variable {d n N : ℕ} {β a H : ℝ} {D : Fin n → ℝ} {w μ : Laws.Table d n}
    {s : Finset (Fin d)}

def bound (d : ℕ) := (2:ℝ)^(2*d+2)

def rowConstant (d : ℕ) := bound d * (4 * 4^d) + 1

theorem bound_one (d : ℕ) : 1 ≤ bound d := one_le_pow₀ (by norm_num)
theorem bound_pos (d : ℕ) : 0 < bound d := zero_lt_one.trans_le (bound_one d)

theorem rowConstant_pos (d : ℕ) : 0 < rowConstant d := by
  unfold rowConstant bound
  positivity

structure Measure (w : Laws.Table d n) (N : ℕ) (H a : ℝ) (s : Finset (Fin d))
    (μ : Laws.Table d n) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  upper : ∀ x, μ x * (n:ℝ)^d ≤ bound d * (w x + 1)
  small : s.card = 2 → (∑ x, μ x) * H^6 ≤ 1
  gain : ∀ x, μ x ≠ 0 → s.card = 2 → ties s x ≠ 0 → a^6 ≤ N

theorem Measure.rebate (h : Measure w N H a s μ) (b : Funds d n N β H D)
    {x : Word d n} (hx : μ x ≠ 0) :
    (if s.card = 2 ∧ ties s x ≠ 0 then a^6 else 1) ≤ (N:ℝ)^(ties s x) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast b.size
  split
  · rename_i he
    have hu := pow_le_pow_right₀ hn (show 1 ≤ ties s x from Nat.pos_of_ne_zero he.2)
    rw [pow_one] at hu
    exact (h.gain x hx he.1 he.2).trans hu
  · exact one_le_pow₀ hn

theorem Measure.pointwise (h : Measure w N H a s μ) (b : Funds d n N β H D)
    (E : Finset (Fin n)) (x : Word d n) :
    μ x * conditional β H a D E s x ≤
    μ x * iid β N (cost β (H^6) D E) (trim s x) x +
    μ x * (if s.card = 2 then H^6 else 0) := by
  by_cases hx : μ x = 0
  · simp [hx]
  rw [← mul_add,conditional,iid,internal,ties_trim]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (h.rebate b hx)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr b.pos.le) _)
        (prod_nonneg fun _ _ => b.toCharge.pos_cost E _))) _) (h.nonneg _)

theorem Measure.integrate (h : Measure w N H a s μ) (hw : Laws.Balanced w)
    (hc : Repetition w) (b : Funds d n N β H D) {E : Finset (Fin n)}
    (he : E.card ≤ d*N) :
    ∑ x, μ x * iid β N (cost β (H^6) D E) (trim s x) x ≤ bound d * (4 * 4^d) := by
  have hn := b.order
  refine le_of_mul_le_mul_right ?_ (show 0 < (n:ℝ)^d by positivity)
  have hh := mul_le_mul_of_nonneg_left (trimmed_sum hw hc b he s) (bound_pos d).le
  refine le_trans ?_ (hh.trans_eq (by ring))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_right_comm,← mul_assoc (bound d)]
  exact mul_le_mul_of_nonneg_right (h.upper x) (iid_nonneg b.pos (b.toCharge.pos_cost E) _)

theorem Measure.average (h : Measure w N H a s μ) (hw : Laws.Balanced w)
    (hc : Repetition w) (b : Funds d n N β H D) {E : Finset (Fin n)}
    (he : E.card ≤ d*N) :
    ∑ x, μ x * conditional β H a D E s x ≤ rowConstant d := by
  refine (sum_le_sum (s := univ) (fun x _ => h.pointwise b E x)).trans ?_
  rw [sum_add_distrib,← sum_mul]
  refine add_le_add (h.integrate hw hc b he) ?_
  split
  · rename_i ht
    exact h.small ht
  · simp

end Exposure

end

end SteinerMatchings
