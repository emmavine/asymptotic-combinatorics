module

public import PositivePermanents.Blocks.Replacement

@[expose] public section

/-! Fourier bounds on the sum of all other labels, including conditional versions. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PerfectCovers.Groups (product_character)
open PerfectCovers.Rigidity (char_conj)

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n : ℕ} {a : Labels d n G} {w : Weights d n} {χ : AddChar G ℂ}
  {i : Fin d} {v : Coord d n} {D : ℝ}

def correctedPhase (a : Labels d n G) (χ : AddChar G ℂ) (i : Fin d) (x : Cell d n) : ℂ :=
  χ (a i (x i) - defect a x)

theorem corrected_product (a : Labels d n G) (χ : AddChar G ℂ) (i : Fin d) (x : Cell d n) :
    correctedPhase a χ i x = ∏ j ∈ univ.erase i, conj (χ (a j (x j))) := by
  rw [← map_prod,product_character,char_conj,correctedPhase,
    defect,← add_sum_erase _ (fun j => a j (x j)) (mem_univ i)]
  congr 1
  abel

theorem corrected_total (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (χ : AddChar G ℂ) (i : Fin d) :
    ∑ x, (toss w x:ℂ) * correctedPhase a χ i x =
      (n:ℂ) * ∏ j ∈ univ.erase i, conj (coeff a χ j) / (n:ℂ) := by
  have he : univ.erase i ≠ univ := by
    intro h
    exact notMem_erase i _ (h.symm ▸ (mem_univ i))
  have hs := hw.prod_complex hn he (fun j t => conj (χ (a j t)))
  simp only [corrected_product,toss,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,
    ← mul_sum,hs,coeff,map_sum]

theorem corrected_star (hn : 0 < n) (hw : Polystochastic w) (a : Labels d n G)
    (χ : AddChar G ℂ) (hv : v.1 ≠ i) :
    ∑ x ∈ star v, (toss w x:ℂ) * correctedPhase a χ i x =
      conj (χ (a v.1 v.2)) * ∏ j ∈ (univ.erase i).erase v.1, conj (coeff a χ j)/(n:ℂ) := by
  let R := univ.erase i
  let f (j : Fin d) (t : Fin n) :=
    if j = v.1 then (if t = v.2 then conj (χ (a v.1 v.2)) else 0) else conj (χ (a j t))
  have he : R ≠ univ := by
    intro h
    exact notMem_erase i _ (h.symm ▸ (mem_univ i))
  have hm : v.1 ∈ R := mem_erase.mpr ⟨hv,mem_univ _⟩
  have hp (x : Cell d n) : (if x v.1 = v.2 then (toss w x:ℂ) * correctedPhase a χ i x else 0) =
      (n:ℂ) * ((prob w x:ℂ) * ∏ j ∈ R, f j (x j)) := by
    have hu : ∏ j ∈ R.erase v.1, f j (x j) =
        ∏ j ∈ R.erase v.1, conj (χ (a j (x j))) := by
      exact prod_congr rfl fun j hj => by simp only [f,if_neg (mem_erase.mp hj).1]
    rw [← mul_prod_erase R (fun j => f j (x j)) hm,hu]
    by_cases h : x v.1 = v.2
    · rw [if_pos h,corrected_product,← mul_prod_erase R (fun j => conj (χ (a j (x j)))) hm]
      simp only [toss,Complex.ofReal_mul,Complex.ofReal_natCast,f,h,if_true,mul_assoc]
    simp [f,h]
  rw [Extrema.star,sum_filter]
  simp only [hp,← mul_sum,hw.prod_complex hn he f]
  rw [← mul_prod_erase R (fun j => (∑ t, f j t)/(n:ℂ)) hm]
  have hu : ∏ j ∈ R.erase v.1, (∑ t, f j t)/(n:ℂ) =
      ∏ j ∈ R.erase v.1, conj (coeff a χ j)/(n:ℂ) := by
    refine prod_congr rfl fun j hj => ?_
    simp only [f,if_neg (mem_erase.mp hj).1,coeff,map_sum]
  rw [hu,← mul_assoc,show (∑ t, f v.1 t) = conj (χ (a v.1 v.2)) from by simp [f],
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

theorem product_bound (hn : 0 < n) (hD : 0 ≤ D) (hDn : D ≤ n)
    (hc : ∀ i, ‖coeff a χ i‖ ≤ D) {R : Finset (Fin d)} {r : ℕ} (hr : r ≤ R.card) :
    ‖∏ j ∈ R, conj (coeff a χ j)/(n:ℂ)‖ ≤ (D/(n:ℝ))^r := by
  have hb : D/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hDn
  have he (j : Fin d) : ‖conj (coeff a χ j)/(n:ℂ)‖ ≤ D/(n:ℝ) := by
    rw [norm_div,Complex.norm_conj,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hc j) (by positivity)
  rw [norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => he j)).trans ?_
  rw [prod_const]
  exact pow_le_pow_of_le_one (by positivity) hb hr

theorem corrected_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hD : 0 ≤ D) (hDn : D ≤ n) (hc : ∀ j, ‖coeff a χ j‖ ≤ D) (i : Fin d) :
    ‖∑ x, (toss w x:ℂ) * correctedPhase a χ i x‖ ≤ D^2 / (n:ℝ) := by
  have hr : 2 ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  rw [corrected_total hn hw,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (product_bound hn hD hDn hc hr)
    (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

theorem corrected_star_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hD : 0 ≤ D) (hDn : D ≤ n) (hc : ∀ j, ‖coeff a χ j‖ ≤ D) (hv : v.1 ≠ i) :
    ‖∑ x ∈ star v, (toss w x:ℂ) * correctedPhase a χ i x‖ ≤ D / (n:ℝ) := by
  have hr : 1 ≤ ((univ.erase i).erase v.1).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hv,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  rw [corrected_star hn hw _ _ hv,norm_mul,Complex.norm_conj,χ.norm_apply,one_mul]
  simpa only [pow_one] using product_bound hn hD hDn hc hr

end

end PositivePermanents.Blocks
