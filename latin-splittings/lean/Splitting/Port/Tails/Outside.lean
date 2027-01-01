module

/- Adapted from ProperPlex/Tails/Outside.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Reconstruct
public import Splitting.Port.Tails.Above

/-! # The whole tail of one class outside a translated box -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem tailCost_linear (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) :
    100 * (r : ℝ) ≤ tailCost α r := by
  have hh : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
    exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) r
  linarith only [tailCost_large hs ha hr, hh, Nat.cast_nonneg (α := ℝ) r]

theorem tailCost_one (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) :
    1 ≤ tailCost α r := by
  linarith only [tailCost_linear hs ha hr, (growth_of_scale hs).large]

theorem tailCost_two_exp (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) :
    2 ≤ Real.exp (tailCost α r) := by
  linarith only [tailCost_one hs ha hr, Real.add_one_le_exp (tailCost α r)]

theorem sizes_exp (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r)
    (hv : Fintype.card V ≤ 3 * n) :
    ((Icc 1 (Fintype.card V)).card : ℝ) ≤ Real.exp (tailCost α r) := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact (vertices_exp hs hv).trans (Real.exp_le_exp.mpr
    (by linarith only [tailCost_linear hs ha hr, Nat.cast_nonneg (α := ℝ) r]))

theorem Classes.outside (s : Classes A (active A X) p Γ n r b (modulus n) (cutoff m) (classC α m (cutoff m)))
    (hs : Scale n r) (ha : 0 < α) (hr : tailOrder α m ≤ r) (hg : Geometry A n ρ q w)
    (hc : Common A n r X G) (hp : Law A n r ρ α k b (active A X) G p)
    (hk : ∀ i, ok (k i)) (hv : Fintype.card V ≤ 3 * n) (hgrid : GridGauges Γ b (modulus n))
    (hu : u ∈ s.centers) (hh : width n r / 4 ≤ h) (hh' : h ≤ width n r) :
    (∑ a ∈ s.members u \ shiftSet u (box Γ b (modulus n) h), gridWeight A k p a) ≤
      Real.exp (-6 * tailCost α r) * boxMass A k p Γ b (modulus n) (width n r) := by
  let B := box Γ b (modulus n) (width n r)
  let Z := boxMass A k p Γ b (modulus n) (width n r)
  have hz : 0 ≤ Z := zero_le_one.trans
    (one_le_boxMass _ _ hp.total _ _ _ (growth_of_scale hs).width_pos.le)
  refine (weighted_cover _ (gaugeSet Γ b (modulus n)) B (Icc 1 (Fintype.card V))
    (Records b V (modulus n)) (fun _ g c y => u + decode c + y + g) (gridWeight A k p)
    (fun j y => Real.exp (1 - α ^ 2 * j * (r : ℝ) ^ 4 / 16384) * gridWeight A k p y)
    (fun _ _ y _ => mul_nonneg (Real.exp_pos _).le (gridWeight_nonneg _ _ _ y))
    (fun _ => s.reconstruction hs ha hr hg hc hp hk hv hu hh hh')).trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 (Fintype.card V), Real.exp (-7 * tailCost α r) * Z := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_univ, ← mul_sum,
        ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (fixed_weight hs ha hr hv hgrid (mem_Icc.mp hj).1) hz
    _ ≤ Real.exp (tailCost α r) * (Real.exp (-7 * tailCost α r) * Z) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sizes_exp hs ha hr hv)
        (mul_nonneg (Real.exp_pos _).le hz)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add, show tailCost α r + -7 * tailCost α r =
        -6 * tailCost α r by ring]

end ProperPlex.Fourier

end
