module

public import PerfectCovers.Groups.Skeleton

@[expose] public section

/-! A phase with unit product on the support gives a peak of value one. -/

namespace PerfectCovers.Groups

open NearTransversals Finset
open scoped Classical

noncomputable section

open Geometry
open scoped ComplexConjugate

variable {n : ℕ} {w : Array3 n} {v : Point n}

/-- Convert unit-modulus entries to coordinates on the Euclidean spheres. -/
def direction (v : Point n) : Point n := fun p => v p / (Real.sqrt n : ℂ)

theorem scale_direction (hn : 0 < n) (v : Point n) : scaled (direction v) = v := by
  funext p
  exact mul_div_cancel₀ _ (sqrt_complex_ne hn)

theorem unit_direction (hn : 0 < n) (hv : ∀ p, ‖v p‖ = 1) :
    UnitBlocks (direction v) := by
  intro i
  simp only [direction,norm_div,hv,div_pow,one_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem contract_on_support (hw : Polystochastic w) (hv : ∀ p, ‖v p‖ = 1)
    (hg : ∀ t, raw w t ≠ 0 → boxProd v t = 1) (i : Fin 3) (x : Fin n) :
    contract w v i x = n * conj (v (i,x)) := by
  have ht (y z : Fin n) :
      (wheel w i x y z : ℂ) * v (i+1,y) * v (i+2,z) =
        (wheel w i x y z : ℂ) * conj (v (i,x)) := by
    by_cases h : wheel w i x y z = 0
    · simp [h]
    have hb := hg (put i x y z) h
    rw [boxProd_put] at hb
    have hc : conj (v (i,x)) * v (i,x) = 1 := by
      rw [mul_comm,Complex.mul_conj',hv]
      norm_num
    have he : v (i+1,y) * v (i+2,z) = conj (v (i,x)) := by
      calc
        _ = (conj (v (i,x)) * v (i,x)) * (v (i+1,y) * v (i+2,z)) := by rw [hc,one_mul]
        _ = conj (v (i,x)) * (v (i,x) * v (i+1,y) * v (i+2,z)) := by ring
        _ = _ := by rw [hb,mul_one]
    rw [mul_assoc,he]
  simp only [contract,ht,← sum_mul,← Complex.ofReal_sum,(hw.wheel i).symbol]
  simp

/-- The rescaling argument is the reverse of the one defining stationary frames. -/
theorem stationary_direction (hn : 0 < n) (hw : Polystochastic w)
    (hv : ∀ p, ‖v p‖ = 1) (hg : ∀ t, raw w t ≠ 0 → boxProd v t = 1) :
    Stationary w (direction v) 1 := by
  refine ⟨unit_direction hn hv,one_pos,le_rfl,?_⟩
  intro i x
  have he : contract w (scaled (direction v)) i x =
      n * conj (scaled (direction v) (i,x)) := by
    rw [scale_direction hn]
    exact contract_on_support hw hv hg i x
  rw [contract_scale,scaled,map_mul,Complex.conj_ofReal,← mul_assoc] at he
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [form_coord,Complex.ofReal_one,div_eq_iff (sqrt_complex_ne hn)]
  exact mul_left_cancel₀ hn' (he.trans (by ring))

theorem value_one {u : Point n} (hn : 0 < n) (hu : Stationary w u 1) :
    ‖form w u‖ = 1 := by
  rw [form_scaled hn,(hu.frame hn).cubic_eq,Complex.ofReal_one,norm_one]

end

end PerfectCovers.Groups
