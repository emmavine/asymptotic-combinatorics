module

public import RainbowMatchings.Circle.Rescale

@[expose] public section

/-! A near-unit bound on the enlarged circle. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model

namespace Circle

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

theorem blend (hn : 2 ≤ n) (h : Factorization s χ) {z : ℂ} (hz : ‖z‖ ≤ 5/4)
    (x w : Plane n) :
    ‖(Laws.linear x ^ 2 * alt s w +
      z * (tr χ x x w - Laws.linear x ^ 2 * alt s w)) * Laws.linear w‖ ≤
      (1+12 / Real.sqrt n)*(‖writeVec x‖^2 * ‖writeVec w‖^2) := by
  let a := (1-z)*Laws.linear x^2*(alt s w-Laws.linear w)*Laws.linear w
  have he : (Laws.linear x ^ 2 * alt s w +
      z * (tr χ x x w - Laws.linear x ^ 2 * alt s w)) * Laws.linear w =
        tr χ x x (rescale z w) * Laws.linear w + a := by
    rw [tr_rescale]; unfold a; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖tr χ x x (rescale z w)*Laws.linear w‖ ≤ ‖writeVec x‖^2 * ‖writeVec w‖^2 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (tr_bound h _ _ _) (norm_nonneg _)).trans ?_
    rw [mul_assoc _ ‖writeVec (rescale z w)‖,← pow_two]
    exact mul_le_mul_of_nonneg_left (rescale_bound (Fin.pos s) hz w) (sq_nonneg _)
  have h₂ : ‖a‖ ≤ 12 / Real.sqrt n * (‖writeVec x‖^2 * ‖writeVec w‖^2) := by
    have hz' : ‖1-z‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    unfold a
    simp only [norm_mul,norm_pow]
    calc
      _ ≤ 3*‖writeVec x‖^2*(4 / Real.sqrt n * ‖writeVec w‖)*‖writeVec w‖ := by
        gcongr
        · exact linear_bound (Fin.pos s) _
        · exact alt_delta hn w s
        · exact linear_bound (Fin.pos s) _
      _ = _ := by ring
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

theorem bound (hn : 2 ≤ n) (h : Factorization s χ) {z : ℂ} (hz : ‖z‖ ≤ 5/4)
    (v : Space (Twin n)) :
    ‖fourth s χ z (readVec v)‖ ≤ (1+12 / Real.sqrt n)*‖v‖^4 := by
  have he := block_decomp (readVec v)
  rw [write_read,Fin.sum_univ_two] at he
  let x := blocks (readVec v) 0
  let w := blocks (readVec v) 1
  have hu : 4*(‖writeVec x‖^2 * ‖writeVec w‖^2) ≤ ‖v‖^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,he]
    change 4*(‖writeVec x‖^2 * ‖writeVec w‖^2) ≤ (‖writeVec x‖^2+‖writeVec w‖^2)^2
    nlinarith [sq_nonneg (‖writeVec x‖^2-‖writeVec w‖^2)]
  rw [fourth,mul_assoc (4:ℂ),norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  refine (mul_le_mul_of_nonneg_left (blend hn h hz x w) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Circle

end

end RainbowMatchings
