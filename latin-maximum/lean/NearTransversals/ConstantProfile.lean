module

public import NearTransversals.MixedSector

@[expose] public section

/-! The exact series about the constant direction. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n k j : ℕ} {w : Array3 n}

def fullRows (j : ℕ) : Fin j → Kind := fun _ => .triple

def constantMean (w : Array3 n) (j : ℕ) := rowMean w (fun _ => 1) 1 (fullRows j)

def constantItem (w : Array3 n) (k m j : ℕ) :=
  if j ≤ m then (k.choose j:ℂ) * constantMean w j else 0

def constantSum (w : Array3 n) (k m : ℕ) := ∑ j ∈ range (k+1), constantItem w k m j

theorem full_degree (j : ℕ) (i : Fin 3) : rowDegree (fullRows j) i = j := by
  simp [rowDegree,rowPlaces,occurrences,fullRows,Kind.places]

theorem pass_full (j m : ℕ) : Pass m (fullRows j) ↔ j ≤ m := by
  change (∀ i, rowDegree (fullRows j) i ≤ m) ↔ _
  simp [full_degree]

theorem full_form (w : Array3 n) (j : ℕ) (z : Point n) :
    rowForm w (center n) 1 (fullRows j) z =
      cubic w (remainder (center n) z)^j * freeForm z^(n-j) := by
  rw [rowForm_prod]
  simp only [full_degree,Kind.eval_triple,prod_const,card_univ,
    Fintype.card_fin,prod_pow,freeForm]
  simp [fullRows,Kind.eval_triple]

theorem constant_expansion (hw : Polystochastic w) (hn : 0 < n) (hk : k ≤ n) :
    partialForm w k = fun z =>
      ∑ j ∈ range (k+1), (k.choose j:ℂ) * rowForm w (center n) 1 (fullRows j) z := by
  funext z
  rw [partialForm,center_split hw hn,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [full_form,show n-j = (k-j)+(n-k) by omega,pow_add]
  ring

theorem constant_eq (hw : Polystochastic w) (hk : k < n) (p : Parameters) :
    part w k p.α (center n) = constantSum w k ⌊p.α*n⌋₊ := by
  have hn := Nat.zero_lt_of_lt hk
  rw [part,constant_expansion hw hn hk.le,
    pairing_sum _ (fun j => rowForm w (center n) 1 (fullRows j)) _
      (fun j _ => rowForm_poly _ _ _ _) (sector_poly _ _),constantSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [rowForm_sector hn _ (unit_center hn) _ _ _ (param_cut _ _),pass_full,scaled_center hn,
    constantItem,constantMean,mul_ite,mul_zero]

end

end NearTransversals
