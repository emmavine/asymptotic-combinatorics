module

public import ArrayPermanents.Frames.Rays

@[expose] public section

/-! Tensor-product bound retaining the second moment in dimension three. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

variable {I : Type*} [Fintype I] {U : I → Bundle d n} {b t : ℝ}

theorem mixed_herm (u v : Bundle d n) :
    herm (Laws.lift u) (Laws.lift v) = ∏ i, herm (u i) (v i) := by
  simp only [herm,Laws.lift,map_prod,← prod_mul_distrib,Fintype.prod_sum]

def total (U : I → Bundle d n) : Vec (Cell d n) := fun x => ∑ a, Laws.lift (U a) x

theorem total_herm (U : I → Bundle d n) (y : Vec (Cell d n)) :
    herm y (total U) = ∑ a, herm y (Laws.lift (U a)) := by
  simp only [herm,total,mul_sum]
  exact sum_comm

theorem total_energy (U : I → Bundle d n) :
    (energy (total U):ℂ) = ∑ a, ∑ b, ∏ i, herm (U a i) (U b i) := by
  rw [← herm_self,total_herm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [herm_swap,total_herm,map_sum]
  simp_rw [← herm_swap, mixed_herm]

theorem total_limit (hu : ∀ a, unit (U a)) (hb : 0 ≤ b)
    (hs : ∀ a c, a ≠ c → ∀ i, corr (U a) (U c) i ≤ b) :
    energy (total U) ≤ (Fintype.card I:ℝ) + (Fintype.card I:ℝ)^2 * b^d := by
  have ha (a c : I) : ‖∏ i, herm (U a i) (U c i)‖ ≤ (if a = c then (1:ℝ) else 0) + b^d := by
    split_ifs with he
    · subst c
      simp only [herm_self,hu a _,Complex.ofReal_one,prod_const_one,norm_one]
      exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add,norm_prod]
      exact (prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _)
        (fun i _ => hs a c he i)).trans_eq (by simp)
  have he := norm_sum_le univ (fun a => ∑ c, ∏ i, herm (U a i) (U c i))
  rw [← total_energy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _)] at he
  refine (he.trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum
    fun c _ => ha a c))).trans_eq ?_
  simp [sum_add_distrib]
  ring

def tensor (w : Weights d n) : Vec (Cell d n) := Laws.coefficient (relative w)

theorem tensor_eval (w : Weights d n) (u : Bundle d n) :
    herm (tensor w) (Laws.lift u) = form w u := by
  simp [herm,tensor,Laws.lift,form,Laws.evaluate,Laws.coefficient]

theorem energy_three (hn : 0 < n) (w : Weights 3 n) :
    energy (tensor w) = density w * n := by
  have he (x : Cell 3 n) : ‖tensor w x‖^2 = (w x)^2/(n:ℝ)^2 * n := by
    rw [tensor,Laws.coefficient,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,div_pow,sq_abs,sq_abs,relative,← pow_mul,
      Nat.mul_comm 3 2,pow_mul,sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  simp only [energy,he,← sum_mul,← sum_div,density,Nat.reduceSub]

theorem three_rank {U : I → Bundle 3 n} {w : Weights 3 n}
    (hu : ∀ a, Peak w ε (U a)) (hn : 0 < n)
    (ht : t ≤ 1) (hx : ∀ a, 1-t ≤ ‖form w (U a)‖) (hb : 0 ≤ b)
    (hs : ∀ a c, a ≠ c → ∀ i, corr (U a) (U c) i ≤ b) :
    ((Fintype.card I:ℝ)*(1-t))^2 ≤
      density w * n * ((Fintype.card I:ℝ) + (Fintype.card I:ℝ)^2 * b^3) := by
  have ha : (Fintype.card I:ℝ)*(1-t) ≤ ‖herm (tensor w) (total U)‖ := by
    rw [total_herm]
    have he (a : I) : herm (tensor w) (Laws.lift (U a)) = (‖form w (U a)‖:ℂ) :=
      (tensor_eval _ _).trans (hu a).real
    simp only [he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun a _ => hx a)
  have hp := sub_nonneg.mpr ht
  have hh := (pow_le_pow_left₀ (by positivity) ha 2).trans (herm_bound _ _)
  have hl := total_limit (fun a => (hu a).on) hb hs
  simpa only [energy_three hn] using hh.trans (mul_le_mul_of_nonneg_left hl (energy_nonneg _))

end Bundles

end

end ArrayPermanents
