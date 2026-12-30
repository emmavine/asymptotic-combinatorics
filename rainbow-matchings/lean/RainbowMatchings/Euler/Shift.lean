module

public import RainbowMatchings.Euler.Integral

@[expose] public section

/-! The Euler iterates of each monomial times the exponential satisfy a shift recurrence. -/

namespace RainbowMatchings.Euler

open Finset
open scoped BigOperators Classical

noncomputable section

variable {h L : ℕ} {C R : ℝ} {f w : ℕ → ℝ}

open Real

/-- The same finite linear expression controls the smooth functions and the tested sums. -/
def shift (h : ℕ) (w F : ℕ → ℝ) (s : ℕ) :=
  (s:ℝ) * F s + ∑ i ∈ range (4*h+2), a w i * F (s+i+1)

def value (h : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, s, x => x^s * exp (G h w x)
  | r+1, s, x => shift h w (fun t => value h w r t x) s

lemma value_zero (h : ℕ) (w : ℕ → ℝ) (s : ℕ) :
    value h w 0 s = fun x => x^s * exp (G h w x) := by
  funext x
  rw [value]

lemma value_next (h : ℕ) (w : ℕ → ℝ) (r s : ℕ) :
    value h w (r+1) s = fun x => shift h w (fun t => value h w r t x) s := by
  funext x
  rw [value]

lemma shift_mul (h : ℕ) (w F : ℕ → ℝ) (s : ℕ) (m : ℝ) :
    m * shift h w F s = shift h w (fun t => m * F t) s := by
  rw [shift, shift, mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

lemma shift_deriv (h : ℕ) (w : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (s : ℕ) (x : ℝ)
    (hd : ∀ t, DifferentiableAt ℝ (F t) x) :
    HasDerivAt (fun y => shift h w (fun t => F t y) s)
      (shift h w (fun t => deriv (F t) x) s) x := by
  have hs : HasDerivAt (fun y => ∑ i ∈ range (4*h+2), a w i * F (s+i+1) y)
      (∑ i ∈ range (4*h+2), a w i * deriv (F (s+i+1)) x) x := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hd _).hasDerivAt.const_mul _
  exact ((hd s).hasDerivAt.const_mul (s:ℝ)).add hs

lemma initial_shift (h : ℕ) (w : ℕ → ℝ) (s : ℕ) (x : ℝ) :
    x * ((s:ℝ) * x^(s-1) * exp (G h w x) + x^s * (exp (G h w x) * logSlope h w x)) =
      shift h w (fun t => x^t * exp (G h w x)) s := by
  rw [shift, mul_add]
  congr 1
  · cases s with
    | zero => simp
    | succ s => rw [Nat.succ_sub_one, pow_succ x s]; ring
  · rw [logSlope, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_succ, pow_add]; ring

/-- The proof only needs differentiability at the current stage, simultaneously at all shifts. -/
theorem value_step (h : ℕ) (w : ℕ → ℝ) (r s : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (value h w r s) x ∧
      euler (value h w r s) x = value h w (r+1) s x := by
  induction r generalizing s with
  | zero =>
    have hd : HasDerivAt (fun y => y^s * exp (G h w y)) _ x :=
      (hasDerivAt_pow s x).mul (G_deriv h w x).exp
    rw [value_zero]
    refine ⟨hd.differentiableAt, ?_⟩
    rw [euler, hd.deriv, value_next, initial_shift]
    simp only [value_zero]
  | succ r ih =>
    have hd := shift_deriv h w (value h w r) s x (fun t => (ih t).1)
    rw [value_next h w r s]
    refine ⟨hd.differentiableAt, ?_⟩
    rw [euler, hd.deriv, shift_mul, value_next h w (r+1) s]
    exact congrArg (fun F => shift h w F s) (funext fun t => (ih t).2)

lemma value_iterate (h : ℕ) (w : ℕ → ℝ) (r s : ℕ) :
    (euler^[r]) (value h w 0 s) = value h w r s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    exact funext fun x => (value_step h w r s x).2

lemma profile_iterate (h : ℕ) (hz : w 1 = 0) (r : ℕ) :
    (euler^[r]) (profile h w) 1 = value h w r 0 1 := by
  have h₀ : profile h w = value h w 0 0 := by
    rw [profile_eq h hz, value_zero]
    simp
  rw [h₀, value_iterate]

end

end RainbowMatchings.Euler
