module

public import NearTransversals.Chord

@[expose] public section

/-! Finite Gram sums. The two identities use only interchange of finite sums. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {ι κ I : Type*} [Fintype ι] [Fintype κ] [Fintype I]

def gram (x : I → Vec ι) := ∑ a, ∑ b, ‖herm (x a) (x b)‖^2

def correlation (x : I → Vec ι) (y : I → Vec κ) :=
  ∑ i, ∑ j, ‖∑ a, conj (x a i)* y a j‖^2

theorem correlation_nonneg (x : I → Vec ι) (y : I → Vec κ) : 0 ≤ correlation x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem four_swap (f : I → I → ι → κ → ℂ) :
    ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  let g (p : I × I) (q : ι × κ) := f p.1 p.2 q.1 q.2
  have he : ∑ p, ∑ q, g p q = ∑ q, ∑ p, g p q := sum_comm
  simpa only [Fintype.sum_prod_type,g] using he

theorem gram_product (x : I → Vec ι) (y : I → Vec κ) :
    ∑ a, ∑ b, herm (x a) (x b) * conj (herm (y a) (y b)) = (correlation x y:ℂ) := by
  simp only [herm,correlation,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',map_sum,
    sum_mul_sum,map_mul,starRingEnd_self_apply]
  rw [four_swap]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_self (x : I → Vec ι) : gram x = correlation x x := by
  apply Complex.ofReal_injective
  simp only [gram,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',gram_product]

theorem gram_expand {δ : Type*} [Fintype δ] (x : I → Vec ι) (y : I → Vec κ) (z : I → Vec δ)
    (h : ∀ a b, herm (z a) (z b) = herm (x a) (x b) + herm (y a) (y b)) :
    gram z = gram x + correlation x y + correlation y x + gram y := by
  apply Complex.ofReal_injective
  rw [gram_self z,gram_self x,gram_self y]
  simp only [Complex.ofReal_add,← gram_product,h,map_add,add_mul,mul_add,sum_add_distrib]
  ring

theorem gram_mono {δ : Type*} [Fintype δ] (x : I → Vec ι) (y : I → Vec κ) (z : I → Vec δ)
    (h : ∀ a b, herm (z a) (z b) = herm (x a) (x b) + herm (y a) (y b)) :
    gram x ≤ gram z := by
  rw [gram_expand x y z h,gram_self y]
  linarith only [correlation_nonneg x y,correlation_nonneg y x,correlation_nonneg y y]

theorem gram_rank (x : I → Vec ι) (hx : ∀ a, energy (x a) = 1) :
    (Fintype.card I:ℝ)^2 ≤ (Fintype.card ι:ℝ) * gram x := by
  let d (i : ι) := ∑ a, ‖x a i‖^2
  have hd : ∑ i, d i = (Fintype.card I:ℝ) := by
    unfold d
    rw [sum_comm]
    change ∑ a, energy (x a) = _
    simp [hx]
  have hs : ∑ i, d i ^ 2 ≤ gram x := by
    rw [gram_self,correlation]
    refine sum_le_sum fun i _ => ?_
    have he : (∑ a, conj (x a i) * x a i) = (d i:ℂ) := by
      simp only [d,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']
    have hh := single_le_sum (f := fun j => ‖∑ a, conj (x a i) * x a j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rwa [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := d) (f := fun _ => 1)
    (g := fun i => d i^2) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun _ _ => by simp)
  rw [hd,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))

end

end NearTransversals.Geometry
