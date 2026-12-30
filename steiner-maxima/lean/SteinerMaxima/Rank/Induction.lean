module

public import SteinerMaxima.Rank.Compare

@[expose] public section

/-! Uniform fixed-order estimate for every allowed deletion. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned FreeRows Mean

namespace Rank

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {τ T c e : ℝ} {H : Site n} {A j : ℕ}

open Series

lemma Profile.both (h : Profile u t τ c e) (hB : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (j : ℕ) (H : Site n) (hl : H.card+4*j ≤ A) :
    ‖Y u t j H ∅ - free u H * (coef c e j:ℂ)‖ ≤ (errors A T c e n j).1 ∧
    ‖prev u t j H ∅ - free u H * (before c e j:ℂ)‖ ≤ (errors A T c e n j).2 := by
  induction j generalizing H with
  | zero => simp [Y_zero,initial,coef_zero,prev,before,errors]
  | succ j ih =>
    have hL : H.card+4*j ≤ A := by omega
    refine ⟨?_,(ih H hL).1⟩
    have hM := amount_nonneg A hB.nonneg
    have hp := price_nonneg hM hB.nonneg j
    have ha := (FreeRows.step h.centered h.control h.four h.piled hB hT hl).trans
      (h.error hB.order hT (by omega) hM _)
    have hb := (h.diag.bound h.control h.height h.lower h.upper hB.order).trans
      (mul_le_mul_of_nonneg_left (tau_le h.control hB.order hT) (by norm_num : (0:ℝ) ≤ 246))
    have hc := (small h.centered h.control hB hT (L:=H.card) (j:=j) hL).plain H ∅
      (by simp)
    have hd := h.cube hB hT hl (errors_nonneg hB.nonneg h.lower A n j e).2
      (fun I hi => (ih I hi).2)
    exact combine c e h.lower j _ _ _ _ _ ha hb hc (ih H hL).1 hd

theorem Profile.approx (h : Profile u t τ c e) (hB : Budget n T)
    (hT : (A:ℝ)+n*τ ≤ T) (hl : H.card+4*j ≤ A) :
    ‖Y u t j H ∅ - free u H * (coef c e j:ℂ)‖ ≤ (errors A T c e n j).1 :=
  (h.both hB hT j H hl).1

end Rank

end

end SteinerMaxima
