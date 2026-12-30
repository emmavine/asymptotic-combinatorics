module

public import PerfectCovers.LocalLaw.Projection
public import PerfectCovers.LocalLaw.Skeleton

@[expose] public section

/-! An exact factorization keeping the product of the three scalars. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

theorem char_prod (L : Square n) (a : Coord n → G) (χ : AddChar G ℂ) (p : Cell n) :
    productAt L (frequency a χ) p = χ (defect L a p) :=
  Groups.product_character χ (fun i => a (vertex L p i)) univ

theorem char_total (a : Coord n → G) (χ : AddChar G ℂ) :
    ∏ w, frequency a χ w = χ (∑ w, a w) := Groups.product_character χ a univ

theorem mul_conj_eq {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj',hz,Complex.ofReal_one,one_pow]

theorem proj_cancel (h : Input L U v C t) (w : Coord n) :
    mean U v w.1 * (1+ratio U v w) = conj (U w)*v w := by
  rw [ratio,add_sub_cancel,mul_div_cancel₀ _ (h.mean_ne w.1)]

theorem full_product (h : Input L U v C t) :
    main U v t ^ n * ∏ w, (1+ratio U v w)  = (t:ℂ)^n * (∏ w, conj (U w)) * ∏ w, v w := by
  have he : (∏ i, mean U v i)^n = ∏ w : Coord n, mean U v w.1 := by
    rw [Fintype.prod_prod_type,← prod_pow]
    simp
  rw [main,mul_pow,he,mul_assoc,← prod_mul_distrib]
  simp only [proj_cancel h,prod_mul_distrib,mul_assoc]

theorem factorization : Factorization := by
  intro K m S H hH hF b ψ u h
  rw [full_product h,char_total]
  have he : ∏ w, conj (scaled u w) = Z u := by
    rw [← map_prod,Fintype.prod_prod_type]
    rfl
  rw [he,weight]
  conv_rhs => rw [← mul_assoc,mul_comm (conj _),mul_assoc,mul_comm (conj _),
    mul_conj_eq (ψ.norm_apply _),mul_one]

end Local

end

end PerfectCovers
