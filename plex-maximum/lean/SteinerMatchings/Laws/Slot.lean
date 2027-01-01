module

public import SteinerMatchings.Laws.Tensor

@[expose] public section

/-! Bounds at a chosen slot and the difference in that slot. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Laws

variable {d n r : ℕ}

def switch (s : Finset (Fin d)) (x y : Vec (Fin n)) (i : Fin d) : Vec (Fin n) :=
  if i ∈ s then x else y

theorem difference (w : Table d n) (i : Fin d) (z z' : Fin d → Vec (Fin n))
    (h : ∀ j, j ≠ i → z j = z' j) :
    evaluate w z - evaluate w z' =
      evaluate w (Function.update z i (z i - z' i)) := by
  rw [evaluate,evaluate,evaluate,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  rw [← mul_sub]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => z' j (x j)) (mem_univ i),
    ← mul_prod_erase _ (fun j => Function.update z i (z i - z' i) j (x j)) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, z' j (x j)) = ∏ j ∈ univ.erase i, z j (x j) := by
    exact prod_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  have he' : (∏ j ∈ univ.erase i, Function.update z i (z i - z' i) j (x j)) =
      ∏ j ∈ univ.erase i, z j (x j) := by
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,he',Function.update_self,Pi.sub_apply,sub_mul]

variable {w : Table (r+2) n}

def controller (w : Table (r+2) n) := Slices.square (pieces w)

theorem Balanced.controller_good (h : Balanced w) (hn : 0 < n) (hr : 0 < r) :
    Localization.Control (controller w) := (h.flat hn hr).control

theorem Balanced.first (h : Balanced w) (hn : 0 < n) (hr : 0 < r)
    (z : Fin (r+2) → Vec (Fin n)) {u R : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R)
    (hz : ∀ i, i ≠ 0 → ‖writeVec (z i)‖ ≤ R)
    (hx : ‖writeVec (z 0)‖ ≤ u ∨
      ‖controller w (writeVec (z 0)) (writeVec (z 0))‖ ≤ u^2) :
    ‖evaluate w z‖ ≤ u * R^(r+1) := by
  rw [evaluate_split]
  refine ((h.flat hn hr).sharp _ _ _ hu hx).trans ?_
  rw [lift_norm,mul_assoc,pow_succ']
  have he : (∏ i : Fin r, ‖writeVec (z i.succ.succ)‖) ≤ R^r := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (f := fun i : Fin r => ‖writeVec (z i.succ.succ)‖)
        (g := fun _ => R) (fun _ _ => norm_nonneg _)
        (fun i _ => hz _ (Fin.succ_ne_zero _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hz _ (Fin.succ_ne_zero _)) he
    (by positivity) hR) hu

theorem Symmetric.at_slot (hs : Symmetric w) (h : Balanced w) (hn : 0 < n) (hr : 0 < r)
    (z : Fin (r+2) → Vec (Fin n)) (i : Fin (r+2)) {u R : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R)
    (hz : ∀ j, j ≠ i → ‖writeVec (z j)‖ ≤ R)
    (hx : ‖writeVec (z i)‖ ≤ u ∨
      ‖controller w (writeVec (z i)) (writeVec (z i))‖ ≤ u^2) :
    ‖evaluate w z‖ ≤ u * R^(r+1) := by
  let σ := Equiv.swap 0 i
  have he : σ 0 = i := Equiv.swap_apply_left _ _
  rw [← hs.permute σ]
  apply h.first hn hr _ hu hR
  · intro j hj
    exact hz (σ j) (fun h => hj (σ.injective (h.trans he.symm)))
  · simpa only [Function.comp_apply,he]

end Laws

end

end SteinerMatchings
