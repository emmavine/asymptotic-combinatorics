module

public import PositivePermanents.Gram.Tensor

@[expose] public section

/-! Subtracting the uniform array. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Real

namespace Below

variable {d n : ℕ} {w : Weights d n} {u : Point d n} {σ : ℝ}

def diff (w : Weights d n) : Weights d n := fun x => w x - 1/n

theorem variance (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) :
    second (diff w) = second w - 1 := by
  have he : ∑ x, diff w x ^ 2 = (∑ x, w x ^ 2) - (n:ℝ)^(d-1)*(1/n) := by
    have hh : (∑ _x : Cell d n, (1/(n:ℝ))^2) = (n:ℝ)^(d-1)*(1/n) := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Cell,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow]
      rw [show (n:ℝ)^d = (n:ℝ)^(d-1)*n by rw [← pow_succ,Nat.sub_add_cancel hd]]
      field_simp
    simp only [diff,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      hw.mass hd hn,hh]
    ring
  rw [second,second,density,density,he]
  field_simp

theorem remove_mean (hd : 0 < d) (w : Weights d n)
    (hu : ∀ i, ∑ t, u (i,t) = 0) : eval (diff w) u = eval w u := by
  have he : (∑ x : Cell d n, ∏ i, u (i,x i)) = 0 := by
    have hh := Fintype.prod_sum (fun i t => u (i,t))
    rw [← hh]
    exact prod_eq_zero (mem_univ (⟨0,hd⟩ : Fin d)) (hu _)
  simp only [eval,prob,diff,sub_div,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [← mul_sum,he,mul_zero,sub_zero]

end Below

end

end PositivePermanents
