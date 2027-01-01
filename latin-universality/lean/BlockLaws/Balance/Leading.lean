module

public import BlockLaws.Balance.Simple
public import BlockLaws.Balance.Determinant
public import BlockLaws.Balance.Rebuild

@[expose] public section

namespace BlockLaws.Balance

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {m x r : ℕ}

theorem centre_term (n i r : ℕ) :
    1 / (((n:ℝ) * Real.sqrt (2 * Real.pi))^(i^3) *
      Real.sqrt ((r:ℝ)^(i^3) / ((i:ℝ)+1) ^ (3*(i+1)*i^2))) = mainTerm n i r := by
  have hh (b : ℕ) : Real.sqrt ((r:ℝ)^b) = Real.sqrt r ^ b := by
    induction b with
    | zero => simp
    | succ k h => rw [pow_succ,Real.sqrt_mul (by positivity),h,pow_succ]
  rw [Real.sqrt_div (by positivity),hh,mainTerm,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
    ← mul_assoc (n:ℝ),mul_pow _ (Real.sqrt r),← mul_div_assoc,one_div,inv_div]

theorem reference_equal (A : Array3 n 1) (ha : Simple A r) (hn : 0 < n)
    (he : n = (i+1)*m) (hx : r*n^2 = (i+1)^3*x) :
    reference A (fun _ => (r:ℤ)) (fun _ : Colour i => m) (fun _ : Colour i => m)
      (fun _ : Colour i => m) (fun _ => (x:ℤ)) = mainTerm n i r := by
  have hc : Fintype.card (Block 1 i i i) = i^3 := by
    simp [Block,Pair]
    ring
  rw [reference,at_origin A hn he hx,neg_zero,zero_div, Real.exp_zero,hc,
    det_equal A hn he (ha.gram_eq hn),centre_term]

/-- The probability of perfect balance, uniformly in the choice of a
simple orthogonal array and the number of classes. -/
theorem balanced : Balanced := by
  intro r hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C,c,hC,_,N,hN,hU⟩ :=
    local_law 1 zero_lt_one r 1 1 hr' zero_lt_one zero_lt_one le_rfl
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i m x hi he hp hx A ha
  have hn' := hN.trans hn
  have hs := valid_equal hn' hi he hp
  have hh := (hU n hn _ _ _ hs hs hs A _ ha.bound ha.1 (ha.gen hr)).2.1
    (fun _ => (x:ℤ)) (by rw [at_origin A hn' he hx]; positivity)
  rw [reference_equal A ha hn' he hx] at hh
  rw [probability_eq A ha (arithmetic he hx)]
  exact hh

end
end BlockLaws.Balance
