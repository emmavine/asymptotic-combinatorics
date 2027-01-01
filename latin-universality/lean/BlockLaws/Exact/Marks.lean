module

public import BlockLaws.Exact.Tensor

/-!
# Projection of a mark array

Subtracting its common line mean in every cell simultaneously removes
the constant direction on all three axes. For the Gram calculation,
only the second array needs this projection.
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
  {s : Sizes i} {t : Sizes j} {u : Sizes k}

def marks (A : Array3 n D) (d : Fin D) : Grid n := fun x y z => A x y z d

def projected (A : Array3 n D) (l : Mark D) (d : Fin D) : Grid n :=
  fun x y z => marks A d x y z - (l d : ℝ) / n

theorem projected_zero (hn : 0 < n) (h : Lines A l) (d : Fin D) :
    Vanishing (projected A l d) := by
  have he (v : Fin n → ℝ) (hv : (∑ x, v x) = (l d : ℝ)) :
      (∑ x, (v x - (l d : ℝ) / n)) = 0 := by
    rw [sum_sub_distrib, hv, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    field_simp
    ring
  have hl := Model.lines_real h
  exact ⟨fun y z => he (fun x => marks A d x y z) (hl.1 y z d),
    fun x z => he (fun y => marks A d x y z) (hl.2.1 x z d),
    fun x y => he (fun z => marks A d x y z) (hl.2.2 x y d)⟩

private theorem reverse_sum (F : Grid n) :
    (∑ z, ∑ y, ∑ x, F x y z) = ∑ x, ∑ y, ∑ z, F x y z := by
  calc
    _ = ∑ z, ∑ x, ∑ y, F x y z := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ z, ∑ y, F x y z := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- Contracting an original array against a projected one gives the rank-one
correction to the Gram matrix. -/
theorem projected_gram (hn : 0 < n) (h : Lines A l) (d e : Fin D) :
    (∑ z, ∑ y, ∑ x, marks A d x y z * projected A l e x y z) =
      (n : ℝ) ^ 2 * (gram A d e - (l d : ℝ) * (l e : ℝ) / n) := by
  have hl := Model.lines_real h
  have ht : (∑ z, ∑ y, ∑ x, marks A d x y z) = (n : ℝ) ^ 2 * (l d : ℝ) := by
    simp only [marks, hl.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [projected, mul_sub, sum_sub_distrib]
  simp_rw [← Finset.sum_mul]
  rw [ht, reverse_sum (fun x y z => marks A d x y z * marks A e x y z)]
  unfold gram marks
  field_simp

/-- The first coordinate contraction is precisely the centered block statistic. -/
theorem contract_marks (hn : 0 < n) (h : Lines A l)
    {X : Paint n i} {Y : Paint n j} {Z : Paint n k}
    (hx : Fits s X) (hy : Fits t Y) (hz : Fits u Z) (a : Block D i j k) :
    contract s t u a (marks A a.1.1) X Y Z = fluctuation A l s t u a X Y Z := by
  rw [fluctuation, ← Model.raw_blocks hn h hx hy hz]
  unfold contract twice project
  refine sum_congr rfl fun z _ => ?_
  simp only [observation, Sum.elim_inl, slice, marks]
  congr 1
  simp_rw [Finset.sum_mul]
  exact sum_comm

/-- On the fixed first profile, projection of the marks does not alter the statistic. -/
theorem contract_projected (hn : 0 < n) (h : Lines A l)
    {X : Paint n i} {Y : Paint n j} {Z : Paint n k}
    (hx : Fits s X) (hy : Fits t Y) (hz : Fits u Z) (a : Block D i j k) :
    contract s t u a (projected A l a.1.1) X Y Z = fluctuation A l s t u a X Y Z := by
  rw [← contract_marks hn h hx hy hz]
  unfold contract twice projected
  simp_rw [project_shift hn hx]

end
end BlockLaws.Exact
