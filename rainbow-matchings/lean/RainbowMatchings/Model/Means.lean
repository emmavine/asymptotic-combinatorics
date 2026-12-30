module

public import RainbowMatchings.Model.Basic

@[expose] public section

/-! The colour mean with and without the diagonal symbol. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi

namespace Model

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

def alt (s : Fin n) (w : Plane n) : ℂ :=
  ((n:ℂ) / (n-1)) * (Laws.linear w - w s / (Real.sqrt n : ℂ))

theorem tr_v (χ : Coloring n) (x : Plane n) :
    tr χ x (Laws.center n) (Laws.center n) = Laws.linear x := by
  by_cases hn : n = 0
  · subst n
    simp [tr,Laws.linear]
  simp only [tr,Laws.center,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Laws.linear]
  have hr := Laws.root_sq n
  have ht := Laws.root_ne (Nat.pos_of_ne_zero hn)
  refine sum_congr rfl fun i _ => ?_
  rw [← hr]
  field_simp

theorem tr_w (h : Factorization s χ) (w : Plane n) :
    tr χ (Laws.center n) (Laws.center n) w = Laws.linear w := by
  have hr := Laws.root_sq n
  have ht := Laws.root_ne (Fin.pos s)
  unfold tr
  have eq (i : Fin n) :
      ∑ j, Laws.center n i * Laws.center n j * w (χ i j) / (Real.sqrt n : ℂ) =
        ∑ k, ((1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ))) * w k / (Real.sqrt n : ℂ) := by
    exact
      Equiv.sum_comp (Equiv.ofBijective _ (h.row i))
        (fun k => ((1 / (Real.sqrt n : ℂ)) * (1 / (Real.sqrt n : ℂ))) * w k / (Real.sqrt n : ℂ))
  simp_rw [eq]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum,Laws.linear]
  refine sum_congr rfl fun i _ => ?_
  rw [← hr]
  field_simp

theorem tr_e (h : Factorization s χ) (w : Plane n) :
    tr χ (Pi.single s 1) (Pi.single s 1) w = w s / (Real.sqrt n : ℂ) := by
  simp [tr,Pi.single_apply,ite_mul,mul_ite,ite_div,h.diag]

theorem single_norm (s : Fin n) :
    ‖writeVec (Pi.single s 1)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_write_sq]
  simp [energy,Pi.single_apply,apply_ite norm,ite_pow]

theorem alt_aux {r : ℝ} (hn : 2 ≤ n) (w : Plane n) (h₁ : ‖Laws.linear w‖ ≤ r)
    (h₂ : ‖w s / (Real.sqrt n : ℂ)‖ ≤ r) : ‖alt s w‖ ≤ 4*r := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : ‖(n:ℂ)/((n:ℂ)-1)‖ ≤ 2 := by
    rw [norm_div,Complex.norm_natCast,← Complex.ofReal_natCast n,← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [alt,norm_mul]
  have h := (norm_sub_le (Laws.linear w) (w s / (Real.sqrt n : ℂ))).trans (add_le_add h₁ h₂)
  exact (mul_le_mul hv h (norm_nonneg _) (by norm_num)).trans (by linarith)

theorem alt_bound (hn : 2 ≤ n) (h : Factorization s χ) (w : Plane n) :
    ‖alt s w‖ ≤ 4*‖writeVec w‖ := by
  refine alt_aux hn w (linear_bound (Fin.pos s) w) ?_
  rw [← tr_e h]
  simpa only [single_norm,one_mul] using tr_bound h (Pi.single s 1) (Pi.single s 1) w

theorem alt_delta (hn : 2 ≤ n) (w : Plane n) (s : Fin n) :
    ‖alt s w - Laws.linear w‖ ≤ 4 / Real.sqrt n * ‖writeVec w‖ := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have n₀ : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast show n ≠ 1 by omega)
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hr' := Laws.root_ne (Fin.pos s)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have h₁ : ‖w s‖ ≤ ‖writeVec w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_write_sq]
    exact single_le_sum (f:=fun i => ‖w i‖^2) (fun i _ => sq_nonneg _) (mem_univ s)
  have he : alt s w - Laws.linear w =
      (Laws.linear w - (Real.sqrt n:ℂ)*w s) / ((n:ℂ)-1) := by
    rw [alt]
    field_simp
    linear_combination (w s) * Laws.root_sq n
  rw [he,norm_div,← Complex.ofReal_natCast n,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by linarith : 0 ≤ (n:ℝ)-1)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (div_le_div_of_nonneg_right
    (add_le_add (linear_bound (Fin.pos s) w) (mul_le_mul_of_nonneg_left h₁ hr.le))
      (by linarith : 0 ≤ (n:ℝ)-1)).trans ?_
  rw [← one_add_mul, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_div_iff₀ (by linarith) hr]
  nlinarith [sq_nonneg (Real.sqrt n-1)]

end Model

end

end RainbowMatchings
