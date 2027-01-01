module

/- Adapted from ProperPlex/Tails/Above.lean of the library ProperPlex. -/

public import Splitting.Port.Tails.Scale

/-! # Weight of the whole complement of the working level -/

@[expose] public section

noncomputable section

namespace ProperPlex.Fourier

open Finset Selection Window Probabilities

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m n r ρ q w : ℕ} [NeZero n] {α C K h : ℝ} {b : Fin m} {k : Fin m → ℕ}
    {A : E → Finset V} {p : E → Fin m → ℝ} {D G : Finset E} {X L : Finset V}
    {ok : ℕ → Prop} {Γ : Gauges A ok} {u x y z : Domain b V (modulus n)}

theorem domain_exp (hs : Scale n r) (hv : Fintype.card V ≤ 3 * n) (b : Fin m) :
    (Fintype.card (Domain b V (modulus n)) : ℝ) ≤ Real.exp (400 * m * (n : ℝ) * r) := by
  rw [domain_card, Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (modulus_exp hs) _).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hw : ((m - 1) * Fintype.card V : ℕ) ≤ m * (3 * n) :=
    Nat.mul_le_mul (Nat.sub_le _ _) hv
  calc
    _ ≤ ((m : ℝ) * (3 * n)) * (101 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ (m : ℝ) * n * r by positivity]

theorem sum_above (hs : Scale n r) (hv : Fintype.card V ≤ 3 * n)
    (hp : Law A n r ρ α k b D G p) :
    (∑ a ∈ univ \ level A D p n r b (modulus n) (cutoff m), gridWeight A k p a) ≤
      Real.exp (-(n : ℝ) * r) := by
  calc
    _ ≤ ∑ _a : Domain b V (modulus n), Real.exp (-(cutoff m * n * r) / 8) := by
      refine le_trans ?_ (sum_le_univ_sum_of_nonneg
        (s := univ \ level A D p n r b (modulus n) (cutoff m)) fun _ => (Real.exp_pos _).le)
      refine sum_le_sum fun a ha => (gridWeight_decay hp a).trans (Real.exp_le_exp.mpr ?_)
      have hh := le_of_not_ge (mt mem_level.mpr (mem_sdiff.mp ha).2)
      linarith only [hh]
    _ ≤ Real.exp (400 * m * (n : ℝ) * r) * Real.exp (-(cutoff m * n * r) / 8) := by
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right (domain_exp hs hv b) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, cutoff]; congr 1; ring

theorem above_relative (hs : Scale n r) (hv : Fintype.card V ≤ 3 * n)
    (hp : Law A n r ρ α k b D G p) (Γ : Gauges A ok) :
    (∑ a ∈ univ \ level A D p n r b (modulus n) (cutoff m), gridWeight A k p a) ≤
      Real.exp (-6 * tailCost α r) * boxMass A k p Γ b (modulus n) (width n r) := by
  refine (sum_above hs hv hp).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_boxMass A k hp.total Γ b (modulus n) (growth_of_scale hs).width_pos.le))
  exact Real.exp_le_exp.mpr (by linarith only [tailCost_nr hs α])

end ProperPlex.Fourier

end
