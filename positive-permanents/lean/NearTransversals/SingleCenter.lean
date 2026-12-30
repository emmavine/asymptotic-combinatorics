module

public import NearTransversals.SingleRead
public import NearTransversals.ConstantSector

@[expose] public section

/-! The diagonal degree of a full row is three. The cutoff is divided by three. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n k : ℕ} {w : Array3 n} {u : Point n} {E : System n}

theorem Uniform.prod_overlap (h : Uniform u) (z : Plane n) :
    (∏ i, overlap u (repeatPoint z) i) = overlap u (repeatPoint z) 0 ^ 3 := by
  calc
    _ = ∏ _i : Fin 3, overlap u (repeatPoint z) 0 :=
      prod_congr rfl fun i _ => h.overlap_eq (uniform_repeat z) i 0
    _ = _ := by simp

theorem free_repeat (z : Plane n) : freeForm (repeatPoint z) = linear z ^ 3 :=
  (uniform_center n).prod_overlap z

theorem full_slots (j : ℕ) : (slots (fullRows j)).card = 3*j := by
  simp [slots_card,arity,fullRows,mul_comm]

theorem full_row (w : Array3 n) (j : ℕ) (z : Plane n) :
    rowPoly w (center n) 1 (fullRows j) z =
      cubic w (remainder (center n) (repeatPoint z))^j * linear z^(n-3*j) := by
  rw [row_product (uniform_center n),full_slots]
  simp [fullRows,Kind.eval_triple,linear]

theorem center_expansion (hw : Polystochastic w) (hn : 0 < n) (hk : 3*k ≤ n) :
    partialPower w k = fun z =>
      ∑ j ∈ range (k+1), (k.choose j:ℂ) * rowPoly w (center n) 1 (fullRows j) z := by
  funext z
  rw [partialPower,cubicForm,center_split hw hn,free_repeat,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [full_row,show n-3*j = 3*(k-j)+(n-3*k) by omega,pow_add,pow_mul]
  ring

theorem full_mean (w : Array3 n) (j : ℕ) :
    mean w (fun _ => 1) 1 (fullRows j) = Reveal.wordMean n (probability w) (letters univ) j := by
  rw [mean,Reveal.wordMean]
  refine sum_congr rfl fun v _ => ?_
  simp only [fullRows,arity,supports,Kind.places,Kind.weight,Complex.ofReal_prod,card_univ,
    Fintype.card_fin,Reveal.counts,Function.comp_def,common]
  rfl

theorem center_series (hE : IsSteiner E) (hk : k < n/3) (p : Parameters) :
    contribution (incidence E) k p.α (center n) =
      Reveal.wordSum n (probability (incidence E)) (letters univ) k (⌊p.α*n⌋₊/3) := by
  have hn : 0 < n := by omega
  rw [contribution,center_expansion (incidence_poly hE) hn (by omega),
    pair_sum _ (fun j => rowPoly (incidence E) (center n) 1 (fullRows j)) _
      (fun j _ => row_poly _ _ _ _) (projected_poly _ _),Reveal.wordSum]
  refine sum_congr rfl fun j _ => ?_
  rw [sector_row hE hn (unit_center hn) (uniform_center n) _ _ _ (param_cut _ _),full_slots,
    scaled_center hn,full_mean,mul_ite,mul_zero]
  have hi : 3*j ≤ ⌊p.α*n⌋₊ ↔ j ≤ ⌊p.α*n⌋₊/3 := by omega
  simp only [hi]

end

end NearTransversals.OneBlock
