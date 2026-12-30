module

public import PerfectCovers.Stability.Skeleton

@[expose] public section

/-! Normalizing to the best row costs a factor of at most four. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

theorem sq_add (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  have he := pow_le_pow_left₀ (norm_nonneg (a+b)) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem sq_triangle (a b c : ℂ) : ‖a-c‖^2 ≤ 2*(‖a-b‖^2+‖b-c‖^2) := by
  simpa only [sub_add_sub_cancel] using sq_add (a-b) (b-c)

theorem sq_unit_mul {a : ℂ} (ha : ‖a‖ = 1) (b c : ℂ) :
    ‖a*b - a*c‖^2 = ‖b-c‖^2 := by
  rw [← mul_sub, norm_mul, ha, one_mul]

def normalized (hL : IsLatin L) (t : Fin n) : NormalRows L where
  base := Equiv.ofBijective _ (hL.1 t)
  row x := (Equiv.ofBijective _ (hL.1 x)).trans (Equiv.ofBijective _ (hL.1 t)).symm
  eval x y := (Equiv.ofBijective _ (hL.1 t)).apply_symm_apply _
  latin y := (Equiv.ofBijective _ (hL.1 t)).symm.bijective.comp (hL.2 y)

variable {I : Type} [Fintype I] (P : Phases I n)

def scale (t x : Fin n) (i : I) := conj (P.f i t) * P.f i x

theorem scale_unit (t x : Fin n) (i : I) : ‖scale P t x i‖ = 1 := by
  rw [scale, norm_mul, Complex.norm_conj, P.f_unit, P.f_unit, one_mul]

theorem scale_cancel (t x : Fin n) (i : I) : P.f i t * scale P t x i = P.f i x := by
  rw [scale, ← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,P.f_unit]
  simp

def cost (R : Fin n → Equiv.Perm (Fin n)) (t x : Fin n) (i : I) (y : Fin n) :=
  ‖P.g i (R x y) - scale P t x i * P.g i y‖^2

def total (R : Fin n → Equiv.Perm (Fin n)) (t x : Fin n) := ∑ i, ∑ y, cost P R t x i y

theorem total_nonneg (R : Fin n → Equiv.Perm (Fin n)) (t x : Fin n) : 0 ≤ total P R t x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem unit_step (hL : IsLatin L) (t x : Fin n) (i : I) (y : Fin n) :
    cost P (normalized hL t).row t x i y ≤
      2*(‖P.h i (L t ((normalized hL t).row x y)) -
        P.f i t * P.g i ((normalized hL t).row x y)‖^2 +
        ‖P.h i (L x y) - P.f i x * P.g i y‖^2) := by
  let U := normalized hL t
  have he : L t (U.row x y) = L x y := U.eval x y
  unfold cost
  rw [← sq_unit_mul (P.f_unit i t), ← mul_assoc, scale_cancel, he, norm_sub_rev (P.h i (L x y))]
  exact sq_triangle _ _ _

theorem total_le (hL : IsLatin L) (t x : Fin n) :
    total P (normalized hL t).row t x ≤ 2*(rowLoss L P t + rowLoss L P x) := by
  let R := (normalized hL t).row
  let E := fun (z : Fin n) (i : I) (y : Fin n) => ‖P.h i (L z y)-P.f i z*P.g i y‖^2
  calc
    _ ≤ ∑ i, ∑ y, 2 * (E t i (R x y) + E x i y) :=
      sum_le_sum fun i _ => sum_le_sum fun y _ => unit_step P hL t x i y
    _ = _ := by
      have he (i : I) : ∑ y, E t i (R x y) = ∑ y, E t i y := Equiv.sum_comp (R x) (E t i)
      simp only [← mul_sum, sum_add_distrib, he]
      rfl

theorem best_base (hn : 0 < n) (hL : IsLatin L) (ha : Accurate L P κ) :
    ∃ t, ∑ x, total P (normalized hL t).row t x ≤ 480*κ*Fintype.card I*n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨t,_,ht⟩ := exists_min_image univ (rowLoss L P) univ_nonempty
  refine ⟨t,?_⟩
  calc
    _ ≤ ∑ x, 4*rowLoss L P x := sum_le_sum fun x hx =>
      (total_le P hL t x).trans (by linarith [ht x hx])
    _ ≤ _ := by rw [← mul_sum]; linarith [ha.loss]

end Stability

end

end PerfectCovers
