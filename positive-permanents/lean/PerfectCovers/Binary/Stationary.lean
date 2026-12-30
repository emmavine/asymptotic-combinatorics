module

public import PerfectCovers.Binary.Skeleton
public import PerfectCovers.Groups.Stationary

@[expose] public section

/-! Fixed conditional phase averages give an exact stationary direction. -/

namespace PerfectCovers.Binary

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n : ℕ} {w : Array3 n} {v : Point n} {lam : ℝ}

theorem contraction_mean (hw : Polystochastic w) (hv : ∀ p, ‖v p‖ = 1)
    (i : Fin 3) (x : Fin n) (g : Fin n → ℂ)
    (hg : ∀ y z, wheel w i x y z ≠ 0 → boxProd v (put i x y z) = g y)
    (hm : ∑ y, g y = n * (lam:ℂ)) :
    contract w v i x = n * (lam:ℂ) * conj (v (i,x)) := by
  have he (y z : Fin n) :
      v (i,x) * ((wheel w i x y z:ℂ) * v (i+1,y) * v (i+2,z)) =
        (wheel w i x y z:ℂ) * g y := by
    by_cases h : wheel w i x y z = 0
    · simp [h]
    rw [← hg y z h,boxProd_put]
    ring
  have ht : v (i,x) * contract w v i x = n * (lam:ℂ) := by
    rw [← hm]
    simp only [contract,mul_sum,he,← sum_mul,← Complex.ofReal_sum,(hw.wheel i).symbol,
      Complex.ofReal_one,one_mul]
  have hc : conj (v (i,x)) * v (i,x) = 1 := by
    rw [mul_comm,Complex.mul_conj',hv]
    norm_num
  rw [← ht,mul_comm _ (conj _),← mul_assoc,hc,one_mul]

theorem stationary_of_means (hn : 0 < n) (hw : Polystochastic w) (hv : ∀ p, ‖v p‖ = 1)
    (hl : 0 < lam) (hu : lam ≤ 1) (g : Fin 3 → Fin n → Fin n → ℂ)
    (hg : ∀ i x y z, wheel w i x y z ≠ 0 → boxProd v (put i x y z) = g i x y)
    (hm : ∀ i x, ∑ y, g i x y = n * (lam:ℂ)) :
    Stationary w (Groups.direction v) lam := by
  refine ⟨Groups.unit_direction hn hv,hl,hu,?_⟩
  intro i x
  have he : contract w (scaled (Groups.direction v)) i x =
      n * (lam:ℂ) * conj (scaled (Groups.direction v) (i,x)) := by
    rw [Groups.scale_direction hn]
    exact contraction_mean hw hv i x (g i x) (hg i x) (hm i x)
  rw [contract_scale,scaled,map_mul,Complex.conj_ofReal,← mul_assoc] at he
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [form_coord,div_eq_iff (sqrt_complex_ne hn)]
  exact mul_left_cancel₀ hn' (he.trans (by ring))

theorem stationary_value (hn : 0 < n) (hu : Stationary w v lam) :
    ‖form w v‖ = lam := by
  rw [form_scaled hn,(hu.frame hn).cubic_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.2.1]

end

end PerfectCovers.Binary
