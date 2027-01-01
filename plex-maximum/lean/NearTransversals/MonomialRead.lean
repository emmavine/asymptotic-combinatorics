module

public import NearTransversals.BlockIntegral
public import NearTransversals.ScaledStationary
public import NearTransversals.Retain

@[expose] public section

/-! Gaussian reading of a multiset of letters, with multiplicities. -/

namespace NearTransversals

open MeasureTheory Contour Finset Moments
open scoped ComplexConjugate Classical

noncomputable section

variable {n : ℕ}

def letter (z : Plane n) (x : Fin n) : ℂ := (Real.sqrt n:ℂ) * z x

def letters (t : Multiset (Fin n)) (z : Plane n) := (t.map (letter z)).prod

theorem letters_cons (x : Fin n) (t : Multiset (Fin n)) (z : Plane n) :
    letters (x ::ₘ t) z = letter z x * letters t z := by simp [letters]

theorem letters_poly (t : Multiset (Fin n)) : Contour.Poly (letters t) := by
  induction t using Multiset.induction_on with
  | empty =>
    rw [show letters (0 : Multiset (Fin n)) = fun _ => 1 by funext z; simp [letters]]
    exact Contour.Poly.const _
  | @cons x t ih =>
    rw [show letters (x ::ₘ t) = fun z => letter z x * letters t z from
      funext (letters_cons x t)]
    exact ((Contour.Poly.const _).mul (Contour.Poly.coord _)).mul ih

theorem letters_product (t : Multiset (Fin n)) (z : Plane n) :
    letters t z = ∏ x, (letter z x)^t.count x := by
  rw [letters,Finset.prod_multiset_map_count]
  exact prod_subset (subset_univ _) fun x _ hx => by
    rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hx),pow_zero]

theorem letters_original (t : Multiset (Fin n)) (z : Plane n) :
    original (letters t) blockTest z =
      ∏ x, ((Real.sqrt n:ℂ)^t.count x * (Real.sqrt n:ℂ)) * monomialKernel (t.count x) (z x) := by
  rw [original,letters_product,blockTest,map_prod,← sum_neg_distrib,Complex.exp_sum,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [letter,mul_pow,monomialKernel,map_mul,Complex.conj_ofReal]
  ring

theorem reading_letters (t : Multiset (Fin n)) (ht : Multiset.card t = n) :
    reading (letters t) = if t.Nodup then weight n n else 0 := by
  have he : (∫ z, original (letters t) blockTest z) =
      ∏ x, ((Real.sqrt n:ℂ)^t.count x * (Real.sqrt n:ℂ)) *
        (if t.count x = 1 then (Real.pi:ℂ) else 0) := by
    simp only [letters_original]
    rw [integral_fintype_prod_volume_eq_prod (fun x z =>
      ((Real.sqrt n:ℂ)^t.count x * (Real.sqrt n:ℂ)) * monomialKernel (t.count x) z)]
    simp only [integral_const_mul,kernel_integral]
  rw [reading,he]
  by_cases h : t.Nodup
  · have hc : t.toFinset = univ := eq_univ_of_card _
      (by rw [Multiset.toFinset_card_of_nodup h,ht,Fintype.card_fin])
    have hh (x : Fin n) : t.count x = 1 :=
      Multiset.count_eq_one_of_mem h (Multiset.mem_toFinset.mp (by rw [hc]; exact mem_univ x))
    simp only [hh,if_true,pow_one,← sq,sqrt_sq_complex,prod_const,card_univ,
      Fintype.card_fin,if_pos h,weight,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.choose_self,mul_one,mul_pow]
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · rw [if_neg h]
    rw [Multiset.nodup_iff_count_eq_one] at h
    push Not at h
    obtain ⟨x,_,hx⟩ := h
    rw [prod_eq_zero (mem_univ x) (by rw [if_neg hx,mul_zero]),zero_div]

end

end NearTransversals
