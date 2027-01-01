module

public import BlockLaws.Expansion.Averages

/-!
# Real and complex moments of a letter

The moment controlling the absolute error adds the two real variances.
The signed quadratic coefficient subtracts them and retains the mixed term.
-/

@[expose] public section

namespace BlockLaws.Expansion
open Finset Matrix
noncomputable section

variable {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
  {F : Fin n → Colour k → ι → ℝ} {w t : ι → ℝ}

/-- The real mixed second moment. -/
def mixed (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) : ℝ :=
  ∑ z, avg r (fun c => (w ⬝ᵥ F z c) * (t ⬝ᵥ F z c))

theorem packet_centered (hc : centred r F) (w t : ι → ℝ) (z : Fin n) :
    cavg r (packet F w t z) = 0 := by
  unfold packet
  rw [cavg_add, cavg_mul_right, cavg_real, cavg_real, hc z w, hc z t]
  simp

theorem packet_norm {e : ℝ} (hw : ∀ z c, |w ⬝ᵥ F z c| ≤ e)
    (ht : ∀ z c, |t ⬝ᵥ F z c| ≤ e) (z : Fin n) (c : Colour k) :
    ‖packet F w t z c‖ ≤ 2 * e := by
  rw [packet]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
  exact add_le_add (hw z c) (ht z c)

theorem packet_norm_sq (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ)
    (z : Fin n) (c : Colour k) :
    ‖packet F w t z c‖ ^ 2 = (w ⬝ᵥ F z c) ^ 2 + (t ⬝ᵥ F z c) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, packet, sq]

theorem moment_sum (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) :
    (∑ z, moment r (packet F w t z)) = ss r F w + ss r F t := by
  simp only [moment, avg, packet_norm_sq, mul_add, sum_add_distrib, ss]

theorem quadratic_sum (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ) (w t : ι → ℝ) :
    (∑ z, quadratic r (packet F w t z)) =
      ((ss r F w - ss r F t : ℝ) : ℂ) / 2 + (mixed r F w t : ℂ) * Complex.I := by
  simp only [quadratic, cavg, ss, mixed, avg, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, ← sum_sub_distrib, Finset.sum_div,
    Finset.sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun c _ => ?_
  rw [packet, add_sq, mul_pow, Complex.I_sq]
  ring

end
end BlockLaws.Expansion
