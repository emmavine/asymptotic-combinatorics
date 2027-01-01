module

public import ArrayPermanents.Law.Products

@[expose] public section

/-! Independent redistribution of the omitted letters in each part. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Deletion

variable {d n m : ℕ} {w : Weights d n}

def matchMass (f : Fin m ↪ Fin n) (x : Fin n) (y : Fin m) : ℝ :=
  if x = f y then 1 else 0

def kernel (f : Fin m ↪ Fin n) (x : Fin n) (y : Fin m) : ℝ :=
  matchMass f x y + (1 - ∑ z, matchMass f x z) / (m:ℝ)

theorem nonneg (f : Fin m ↪ Fin n) (x : Fin n) (y : Fin m) : 0 ≤ kernel f x y := by
  have ha : (∑ z, matchMass f x z) ≤ 1 := by
    by_cases h : ∃ t, x = f t
    · obtain ⟨t,rfl⟩ := h
      simp [matchMass,f.injective.eq_iff]
    · push Not at h
      simp [matchMass,h]
  exact add_nonneg (by unfold matchMass; split <;> norm_num)
    (div_nonneg (sub_nonneg.mpr ha) (by positivity))

@[simp] theorem retained (f : Fin m ↪ Fin n) (y : Fin m) : kernel f (f y) y = 1 := by
  simp [kernel,matchMass,f.injective.eq_iff]

theorem row (hm : 0 < m) (f : Fin m ↪ Fin n) (x : Fin n) :
    ∑ y, kernel f x y = 1 := by
  simp only [kernel,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem col (f : Fin m ↪ Fin n) (y : Fin m) :
    ∑ x, kernel f x y = (n:ℝ)/m := by
  have hm : 0 < m := y.pos
  have ha (t : Fin m) : ∑ x, matchMass f x t = 1 := by simp [matchMass]
  simp only [kernel,sum_add_distrib,ha,← sum_div,sum_sub_distrib]
  rw [sum_comm]
  simp only [ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

abbrev Choice (d m n : ℕ) := Fin d → (Fin m ↪ Fin n)

def transfer (f : Choice d m n) (w : Weights d n) : Weights d m := fun b =>
  (m:ℝ)^(d-1) * ∑ x, prob w x * ∏ i, kernel (f i) (x i) (b i)

theorem axial (hm : 0 < m) (f : Choice d m n) (x : Cell d n)
    (i : Fin d) (b : Cell d m) :
    (∑ t, ∏ j, kernel (f j) (x j) (Function.update b i t j)) =
      ∏ j ∈ univ.erase i, kernel (f j) (x j) (b j) := by
  have h (t : Fin m) : (∏ j, kernel (f j) (x j) (Function.update b i t j)) =
      kernel (f i) (x i) t * ∏ j ∈ univ.erase i, kernel (f j) (x j) (b j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [h]
  rw [← sum_mul, row hm, one_mul]

theorem law (hm : 0 < m) (hn : 0 < n) (h : Polystochastic w)
    (f : Choice d m n) : Polystochastic (transfer f w) where
  nonneg b := mul_nonneg (by positivity) (sum_nonneg fun x _ =>
    mul_nonneg (h.prob_nonneg x) (prod_nonneg fun i _ => nonneg _ _ _))
  line i b := by
    simp only [transfer, ← mul_sum]
    rw [sum_comm]
    simp_rw [← mul_sum, axial hm]
    rw [h.prod_real hn (show univ.erase i ≠ (univ : Finset (Fin d)) from
      fun he => notMem_erase i _ (he.symm ▸ mem_univ i)) (fun j t => kernel (f j) t (b j))]
    have hc (j : Fin d) : (∑ t, kernel (f j) t (b j))/(n:ℝ) = 1/(m:ℝ) := by
      rw [col]
      field_simp
    simp_rw [hc]
    rw [prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    rw [← mul_pow]
    simp [hm.ne']

def extend (f : Choice d m n) (b : Cell d m) : Cell d n := fun i => f i (b i)

theorem dominates (hm : 0 < m) (hn : 0 < n) (h : Polystochastic w)
    (f : Choice d m n) (b : Cell d m) :
    w (extend f b) ≤ ((n:ℝ)/m)^(d-1) * transfer f w b := by
  let g (x : Cell d n) := prob w x * ∏ i, kernel (f i) (x i) (b i)
  have he : g (extend f b) = prob w (extend f b) := by simp [g,extend]
  have hl := single_le_sum (f := g) (fun x _ => mul_nonneg (h.prob_nonneg x)
    (prod_nonneg fun _ _ => nonneg _ _ _)) (mem_univ (extend f b))
  rw [he] at hl
  unfold transfer
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by positivity)]
  simpa only [g,prob, mul_div_cancel₀ _ (by positivity : (n:ℝ)^(d-1) ≠ 0)] using
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)^(d-1))

end Deletion

end

end ArrayPermanents
