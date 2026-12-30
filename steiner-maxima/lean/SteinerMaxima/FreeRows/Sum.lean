module

public import SteinerMaxima.FreeRows.Error

@[expose] public section

/-! Summation of the free row errors. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

def totalError (C P B W : ℝ) (n : ℕ) : ℝ :=
  10^17 * (C * (1+B)^2 + P + C*W) / n

lemma numeric (hn : 0 < (n:ℝ)) {B W : ℝ} (hb : 0 ≤ B) (hw : 0 ≤ W)
    (hc : 0 ≤ C) (hp : 0 ≤ P) :
    10^7 * (C * (100000 / (n:ℝ) * (B*B)) +
      (C/n) * (4 * 100000 * B) + C * (4 * (200000 / n) * B) +
      (C/n) * 200000 + (C/n) * W + (P/(n:ℝ)^2) * (n * 100000) +
      C * (400000 / n)) ≤ totalError C P B W n := by
  unfold totalError
  field_simp
  linarith only [hc, hp, mul_nonneg hc hb, mul_nonneg hc (sq_nonneg B), mul_nonneg hc hw]

lemma total_mass (h : Mass t) (hn : 0 < n) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ ≤ (n:ℝ)*100000 := by
  simpa using sum_le_sum (s:=univ) (fun x _ => h.total hn x)

lemma total_cut (h : Mass t) (hn : 0 < n) :
    ∑ x, ∑ y, ∑ a, ‖cut t x y a‖ ≤ 200000 := by
  refine (sum_le_sum (s:=univ) (fun x _ => cut_bound h x)).trans ?_
  simp [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),hn.ne']

lemma total_rho (t : Table n) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * twoCost a = ∑ x, rho t x := by
  simp [twoCost, rho]

lemma total_bill (ht : Centered u t) (h : Mass t) (hf : Piled t)
    (hn : 0 < n) (H : Site n) (hc : 0 ≤ C) (hp : 0 ≤ P) :
    ∑ x, ∑ y, ∑ a, ‖t x y a‖ * bill u H C (C/n) (P/(n:ℝ)^2) x y a ≤
      totalError C P (∑ i, loss u H i) (∑ x, rho t x) n := by
  have ha := h.cross (loss u H) (loss u H) (loss_nonneg u H) (loss_nonneg u H)
  have hb := aggregate ht.sym2 ht.sym3 ht.sym4 (h.total hn) u H
  have hw := aggregate (cut_two ht.sym2) (cut_three ht.sym3) (cut_four ht.sym4)
    (cut_bound h) u H
  have he (x y : Fin n) (a : Tail n) :
      ‖t x y a‖ * bill u H C (C/n) (P/(n:ℝ)^2) x y a =
        10^7 * (C * (‖t x y a‖ * (loss u H x * loss u H y)) +
          (C/n) * (‖t x y a‖ * losses u H (row x y a)) +
          C * (‖cut t x y a‖ * losses u H (row x y a)) +
          (C/n) * ‖cut t x y a‖ + (C/n) * (‖t x y a‖ * twoCost a) +
          (P/(n:ℝ)^2) * ‖t x y a‖ + C * (‖t x y a‖ * pile x y a)) := by
    rw [bill, norm_cut]
    ring
  simp only [he, sum_add_distrib, ← mul_sum, total_rho]
  have hB := sum_nonneg (s:=univ) (fun i _ => loss_nonneg u H i)
  have hW : 0 ≤ ∑ x, rho t x := by unfold rho; positivity
  refine le_trans ?_ (numeric (by positivity) hB hW hc hp)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha hc)
    (mul_le_mul_of_nonneg_left hb (by positivity)))
    (mul_le_mul_of_nonneg_left hw hc))
    (mul_le_mul_of_nonneg_left (total_cut h hn) (by positivity))) le_rfl)
    (mul_le_mul_of_nonneg_left (total_mass h hn) (by positivity)))
    (mul_le_mul_of_nonneg_left (pile_bound ht.sym4 hf hn) hc)

end FreeRows

end

end SteinerMaxima
