module

public import ProperPlex.Taylor.Phase

@[expose] public section

namespace ProperPlex.Central
open Finset Complex

noncomputable section

open Stein
variable {m : ℕ} {p t : Fin m → ℝ} {a b c u v T : ℝ} {z : ℂ}

structure NearPhase (z w : ℂ) (u : ℝ) : Prop where
  unit : ‖w‖ = 1
  close : ‖z - (‖z‖ : ℂ) * w‖ ≤ ‖z‖ * u

namespace NearPhase

variable {x y w : ℂ} {ι : Type}

theorem one : NearPhase 1 1 0 := by constructor <;> simp

theorem exact_unit (hz : ‖z‖ = 1) : NearPhase z z 0 :=
  ⟨hz,by simp [hz]⟩

theorem mul (ha : NearPhase x y a) (hb : NearPhase z w b) :
    NearPhase (x*z) (y*w) (a+b) := by
  refine ⟨by rw [norm_mul,ha.unit,hb.unit,one_mul],?_⟩
  rw [norm_mul,Complex.ofReal_mul]
  rw [show x*z - (‖x‖ : ℂ)*(‖z‖ : ℂ)*(y*w) =
    (x - (‖x‖ : ℂ) * y)*z + (‖x‖ : ℂ)*y*(z - (‖z‖ : ℂ)*w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),ha.unit,mul_one]
  exact (add_le_add (mul_le_mul_of_nonneg_right ha.close (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb.close (norm_nonneg _))).trans_eq (by ring)

theorem prod (s : Finset ι) {x y : ι → ℂ} {e : ι → ℝ}
    (h : ∀ i ∈ s, NearPhase (x i) (y i) (e i)) :
    NearPhase (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,sum_empty] using one
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rephase (h : NearPhase x y a) (hz : ‖z‖ = 1) (he : ‖y-z‖ ≤ b) :
    NearPhase x z (a+b) := by
  refine ⟨hz,?_⟩
  rw [show x - (‖x‖ : ℂ)*z = (x - (‖x‖ : ℂ)*y) + (‖x‖ : ℂ)*(y-z) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_add ‖x‖ a b]
  exact add_le_add h.close (mul_le_mul_of_nonneg_left he (norm_nonneg _))

theorem phase_char (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, Box.char (f i)) = Box.char (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Box.char]
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,Box.char_add,ih]

theorem phase_shift (h : NearPhase x (Box.char a) u) (ht : |a-b| ≤ v) :
    NearPhase x (Box.char b) (u+v) :=
  h.rephase (Box.norm_char _) ((Box.char_lip _ _).trans ht)

end NearPhase

end

end ProperPlex.Central
