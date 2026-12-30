module

public import PerfectCovers.Multiplicities.Skeleton
public import PerfectCovers.LocalLaw.Norms

@[expose] public section

/-! Pairwise Latin marginals improve each nontrivial coefficient to an absolute bound. -/

namespace PerfectCovers.Labelling.Multiplicity

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half
open PerfectCovers.Rigidity (vertex badCells defect)
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {d M D ε : ℝ} {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {p : AddChar G ℂ → Point n} {χ : AddChar G ℂ}

open PerfectCovers.Local

theorem single_sum (hL : IsLatin L) (a : Coord n → G) (χ : AddChar G ℂ) (i : Fin 3) :
    ∑ e, conj (frequency a χ (vertex L e i)) = (n:ℂ)*conj (coeff a χ i) := by
  have hn : i ≠ i+1 := by fin_cases i <;> decide
  have he := sum_pair hL hn (fun x _ => conj (χ (a (i,x))))
  refine he.trans ?_
  simp only [coeff,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,map_sum]

theorem pair_sum (hL : IsLatin L) (a : Coord n → G) (χ : AddChar G ℂ)
    {i j : Fin 3} (hne : i ≠ j) :
    ∑ e, frequency a χ (vertex L e i)*frequency a χ (vertex L e j) =
      coeff a χ i * coeff a χ j := by
  have he := sum_pair hL hne (fun x y => χ (a (i,x))*χ (a (j,y)))
  refine he.trans ?_
  simp only [coeff,← mul_sum,← sum_mul]

theorem norm_diff (L : Square n) {v : Point n} (hv : flat v)
    (e : Cell n) (i : Fin 3) :
    ‖conj (v (vertex L e i)) - v (vertex L e (i+1))*v (vertex L e (i+2))‖ =
      ‖diff L v e‖ := by
  have he : productAt L v e = v (vertex L e i) *
      (v (vertex L e (i+1))*v (vertex L e (i+2))) := by
    rw [productAt,triple_prod i,mul_assoc]
  rw [← one_mul ‖_ - _‖,← hv (vertex L e i),← norm_mul,mul_sub,mul_conj_eq (hv _),
    norm_sub_rev,diff,he]

theorem coefficient_relation (hL : IsLatin L) (hb : ((badCells L a).card:ℝ) ≤ D*n)
    (χ : AddChar G ℂ) (i : Fin 3) :
    (n:ℝ)*‖coeff a χ i‖ ≤ ‖coeff a χ (i+1)‖*‖coeff a χ (i+2)‖ + 2*D*n := by
  have hn : i+1 ≠ i+2 := by fin_cases i <;> decide
  have he : ‖(n:ℂ)*conj (coeff a χ i) - coeff a χ (i+1)*coeff a χ (i+2)‖ ≤
      2*D*n := by
    rw [← single_sum hL,← pair_sum hL a χ hn,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_diff L (frequency_flat a χ)]
    refine (diff_l1 L a χ univ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have hu := norm_le_norm_sub_add ((n:ℂ)*conj (coeff a χ i))
    (coeff a χ (i+1)*coeff a χ (i+2))
  rw [norm_mul,Complex.norm_natCast,Complex.norm_conj,norm_mul] at hu
  linarith

theorem improvement : Improvement := by
  intro n G _ _ L a D hn hL hb χ hχ i
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ‖coeff a χ j‖) univ_nonempty
  have hh := coefficient_relation hL hb χ j
  have he := mul_le_mul (hχ (j+1)) (hj (j+2) (mem_univ _))
    (norm_nonneg _) (by positivity)
  refine (hj i (mem_univ _)).trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [hh,he]

end

end PerfectCovers.Labelling.Multiplicity
