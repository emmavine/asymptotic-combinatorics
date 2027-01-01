module

public import BlockLaws.Support.Statement

/-!
# Reduction to finite support and counting
-/

@[expose] public section

namespace BlockLaws.Support
open Finset
noncomputable section

variable {n D i j k : ℕ} {A : Array3 n D} {l : Mark D}
  {s : Sizes i} {t : Sizes j} {u : Sizes k} {L R b : ℝ}

/-- Filter any finite support by the desired tail event and sum the
pointwise estimates over the remaining targets. -/
theorem tail_of_finite_support (S : Finset (Block D i j k → ℤ))
    (hs : ∀ X Y Z, free A X Y Z ∈ S)
    (hc : (S.card : ℝ) ≤ (2 * L * (n : ℝ) ^ 2 + 1) ^ Fintype.card (Block D i j k))
    (hd : ∀ T : Finset (Block D i j k → ℤ),
      draw n s t u (fun X Y Z => free A X Y Z ∈ T) = ∑ x ∈ T, point A s t u x)
    (hb : 0 ≤ b) : TailBound A l s t u L R b := by
  classical
  intro hx
  let T := S.filter fun x => R < radiusSq A l s t u x
  have he : (fun X Y Z => R < radiusSq A l s t u (free A X Y Z)) =
      (fun X Y Z => free A X Y Z ∈ T) := by
    funext X Y Z
    simp [T, hs X Y Z]
  rw [he, hd T]
  calc
    _ ≤ ∑ _x ∈ T, b := sum_le_sum fun x hxt => hx x (mem_filter.mp hxt).2
    _ = (T.card : ℝ) * b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have ht : (T.card : ℝ) ≤ S.card := by
        exact_mod_cast (Finset.card_filter_le S (fun x => R < radiusSq A l s t u x))
      exact mul_le_mul_of_nonneg_right (ht.trans hc) hb

end
end BlockLaws.Support
