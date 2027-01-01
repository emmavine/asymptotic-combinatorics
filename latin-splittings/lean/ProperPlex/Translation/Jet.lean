module

public import ProperPlex.Stein.Errors

@[expose] public section

namespace ProperPlex.Stein
open Finset

noncomputable section

open Complex
variable {Ω J : Type} [Fintype J] {L u v t : ℝ} {a b : J}
variable {B : Box Ω J}

variable {ε h : ℝ} {x x' dx y y' dy : ℂ} {α β p q K₁ K₂ : ℝ}

/-- First-order control of a single increment. -/
def Jet (ε : ℝ) (x dx x' : ℂ) (r : ℝ) : Prop :=
  ‖x' - x - ε * dx‖ ≤ ε*r

namespace Jet

theorem mono (j : Jet ε x dx x' α) (he : 0 ≤ ε) (hab : α ≤ β) : Jet ε x dx x' β :=
  le_trans j (mul_le_mul_of_nonneg_left hab he)

theorem real {x dx x' : ℝ} : Jet ε x dx x' α ↔ |x' - x - ε * dx| ≤ ε*α := by
  simp [Jet, ← Complex.ofReal_mul, ← Complex.ofReal_sub]

theorem delta (j : Jet ε x dx x' α) (he : 0 ≤ ε) (hd : ‖dx‖ ≤ p) :
    ‖x' - x‖ ≤ ε*(p+α) := by
  rw [add_comm p,mul_add]
  apply err_split j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hd he

theorem mul (jx : Jet ε x dx x' α) (jy : Jet ε y dy y' β) (he : 0 ≤ ε)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : ‖x‖ ≤ K₁) (hy : ‖y‖ ≤ K₂)
    (hdx : ‖dx‖ ≤ p) (hdy : ‖dy‖ ≤ q) :
    Jet ε (x*y) (dx*y+x*dy) (x'*y') (K₁*β+K₂*α+ε*(p+α)*(q+β)) := by
  unfold Jet
  have hp := (norm_nonneg _).trans hdx
  have hq := (norm_nonneg _).trans hdy
  rw [show x'*y'-x*y-ε*(dx*y+x*dy) =
      (x*(y'-y-ε*dy)+y*(x'-x-ε*dx))+(x'-x)*(y'-y) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul,norm_mul,norm_mul]
  apply (add_le_add (add_le_add (mul_le_mul hx jy (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hy jx (norm_nonneg _) ((norm_nonneg _).trans hy)))
    (mul_le_mul (jx.delta he hdx) (jy.delta he hdy) (norm_nonneg _) (by positivity))).trans_eq
  ring

end Jet

end

end ProperPlex.Stein
