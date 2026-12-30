module

public import RainbowMatchings.Model.Slots

@[expose] public section

/-! Transport of the cubic factor and the product of means. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi

namespace Model

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

def fixed (s : Fin n) (v : PairVec n) :=
  Laws.linear (blocks v 0)^2 * alt s (blocks v 1)

def colour (χ : Coloring n) (v : PairVec n) :=
  tr χ (blocks v 0) (blocks v 0) (blocks v 1)

def fourth (s : Fin n) (χ : Coloring n) (z : ℂ) (v : PairVec n) :=
  4 * (fixed s v + z * (colour χ v - fixed s v)) * Laws.linear (blocks v 1)

theorem sub_first (χ : Coloring n) (x x' y w : Plane n) :
    tr χ (x - x') y w = tr χ x y w - tr χ x' y w := by
  simp only [tr,Pi.sub_apply,sub_mul,sub_div,sum_sub_distrib]

theorem sub_last (χ : Coloring n) (x y w w' : Plane n) :
    tr χ x y (w-w') = tr χ x y w - tr χ x y w' := by
  simp only [tr,Pi.sub_apply,mul_sub,sub_div,sum_sub_distrib]

theorem sub_lin (x y : Plane n) :
    Laws.linear (x-y) = Laws.linear x - Laws.linear y := by
  simp only [Laws.linear,Pi.sub_apply,sub_div,sum_sub_distrib]

theorem sub_alt (s : Fin n) (x y : Plane n) :
    alt s (x-y) = alt s x - alt s y := by
  rw [alt,sub_lin,Pi.sub_apply,alt,alt]
  ring

theorem sub_block (x y : Space (Twin n)) (i : Fin 2) :
    blocks (readVec x) i - blocks (readVec y) i = blocks (readVec (x-y)) i := rfl

variable {x y : Space (Twin n)} {R u : ℝ}

theorem size_linear (s : Fin n) (hx : ‖x‖ ≤ R) (i : Fin 2) :
    ‖Laws.linear (blocks (readVec x) i)‖ ≤ R :=
  (linear_bound (Fin.pos s) _).trans ((block_le x i).trans hx)

theorem size_colour (h : Factorization s χ) (hx : ‖x‖ ≤ R) :
    ‖colour χ (readVec x)‖ ≤ R^3 := by
  have hr := le_trans (norm_nonneg _) hx
  refine (tr_bound h _ _ _).trans ?_
  rw [pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul ((block_le x 0).trans hx) ((block_le x 0).trans hx)
    (norm_nonneg _) hr) ((block_le x 1).trans hx) (norm_nonneg _) (by positivity)

theorem size_fixed (hn : 2 ≤ n) (h : Factorization s χ) (hx : ‖x‖ ≤ R) :
    ‖fixed s (readVec x)‖ ≤ 4 * R^3 := by
  rw [fixed,norm_mul,norm_pow]
  have hw := (alt_bound hn h (blocks (readVec x) 1)).trans
    (mul_le_mul_of_nonneg_left ((block_le x 1).trans hx) (by norm_num))
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (size_linear s hx 0) 2)
    hw (norm_nonneg _) (sq_nonneg _)).trans (le_of_eq (by ring))

theorem move_colour (h : Factorization s χ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hu : 0 ≤ u) (hv : quiet χ (x-y) u) :
    ‖colour χ (readVec x) - colour χ (readVec y)‖ ≤ 3*u*R^2 := by
  let a := blocks (readVec x) 0
  let b := blocks (readVec y) 0
  let w := blocks (readVec x) 1
  let z := blocks (readVec y) 1
  have ha : ‖writeVec a‖ ≤ R := (block_le x _).trans hx
  have hb : ‖writeVec b‖ ≤ R := (block_le y _).trans hy
  have hw : ‖writeVec w‖ ≤ R := (block_le x _).trans hx
  have hr := le_trans (norm_nonneg _) hx
  have h₁ : ‖tr χ (a-b) a w‖ ≤ u*R*R := by
    refine (first_slot h hu hv a w).trans ?_
    gcongr
  have h₂ : ‖tr χ (a-b) b w‖ ≤ u*R*R := by
    refine (first_slot h hu hv b w).trans ?_
    gcongr
  have h₃ : ‖tr χ b b (w-z)‖ ≤ u*R*R := by
    refine (last_slot h hu hv b b).trans ?_
    gcongr
  change ‖tr χ a a w - tr χ b b z‖ ≤ _
  rw [show tr χ a a w - tr χ b b z =
    tr χ (a-b) a w + tr χ (a-b) b w + tr χ b b (w-z) by
      rw [sub_first,sub_first,sub_last,tr_swap h b a w]; abel]
  refine (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  exact le_of_eq (by ring)

theorem move_fixed (hn : 2 ≤ n) (h : Factorization s χ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hu : 0 ≤ u) (hv : quiet χ (x-y) u) :
    ‖fixed s (readVec x) - fixed s (readVec y)‖ ≤ 12*u*R^2 := by
  let a := Laws.linear (blocks (readVec x) 0)
  let b := Laws.linear (blocks (readVec y) 0)
  let w := alt s (blocks (readVec x) 1)
  let z := alt s (blocks (readVec y) 1)
  have hr := le_trans (norm_nonneg _) hx
  have ha : ‖a‖ ≤ R := size_linear s hx _
  have hb : ‖b‖ ≤ R := size_linear s hy _
  have hab : ‖a-b‖ ≤ u := by
    unfold a b
    rw [← sub_lin,sub_block]
    exact small_vertex h hu hv
  have hwz : ‖w-z‖ ≤ 4*u := by
    unfold w z
    rw [← sub_alt,sub_block]
    exact small_alt hn h hu hv
  have hw : ‖w‖ ≤ 4*R := (alt_bound hn h _).trans
    (mul_le_mul_of_nonneg_left ((block_le x 1).trans hx) (by norm_num))
  change ‖a^2*w - b^2*z‖ ≤ _
  rw [show a^2*w - b^2*z = (a-b)*(a+b)*w + b^2*(w-z) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow]
  have hsum := (norm_add_le _ _).trans (add_le_add ha hb)
  calc
    _ ≤ u*(R+R)*(4*R) + R^2*(4*u) := by gcongr
    _ = _ := by ring

end Model

end

end RainbowMatchings
