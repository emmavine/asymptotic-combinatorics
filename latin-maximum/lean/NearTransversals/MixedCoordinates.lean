module

public import NearTransversals.RowRead

@[expose] public section

/-! The one-place and two-place contractions in the expansion of the cubic. -/

namespace NearTransversals

open Contour Finset Prox
open scoped BigOperators ComplexConjugate

noncomputable section

variable {n : ℕ} {a r u : Point n} {lam : ℝ} {w : Array3 n}

def Perpendicular (a r : Point n) := ∀ i : Fin 3, ∑ x, conj (a (i,x)) * r (i,x) = 0

theorem UnitBlocks.remainder_perp (hu : UnitBlocks u) (z : Point n) :
    Perpendicular (scaled u) (remainder u z) := by
  intro i
  have he : energy (block u i) = 1 := hu i
  have hh : herm (block u i) (perp u z i) = 0 := by
    rw [perp,herm_sub,parallel_eq,herm_right,herm_self,he,Complex.ofReal_one,mul_one]
    exact sub_self _
  change herm ((Real.sqrt n:ℂ) • block u i) ((Real.sqrt n:ℂ) • perp u z i) = 0
  rw [herm_scale,hh,mul_zero]

theorem scaled_split (u z : Point n) (i : Fin 3) (x : Fin n) :
    scaled z (i,x) = scaled u (i,x) * overlap u z i + remainder u z (i,x) := by
  simp only [scaled,remainder,perp,Pi.sub_apply,parallelPart,block]
  ring

def onePlace (a r : Point n) (i : Fin 3) (v : Box n) :=
  r (i,v i) * a (i+1,v (i+1)) * a (i+2,v (i+2))

def twoPlaces (a r : Point n) (i : Fin 3) (v : Box n) :=
  a (i,v i) * r (i+1,v (i+1)) * r (i+2,v (i+2))

theorem Frame.onePlace_zero (hf : Frame w a lam) (hr : Perpendicular a r) (i : Fin 3) :
    ∑ v, (probability w v:ℂ) * onePlace a r i v = 0 := by
  have he : ∑ v, (probability w v:ℂ) * onePlace a r i v =
      (∑ x, contract w a i x * r (i,x)) / (n:ℂ)^2 := by
    rw [box_sum i]
    simp only [onePlace,put_first,put_second,put_third,contract,wheel,probability,sum_mul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,sum_div]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  simp only [hf.coord,mul_assoc,← mul_sum,hr i,mul_zero,zero_div]

theorem pairAxis_zero (hr : Perpendicular a r) (i : Fin 3) :
    ∑ y, ∑ z, pairAxis a i (y,z) * r (i+1,y) * r (i+2,z) = 0 := by
  have hh := congrArg (· * (∑ z, conj (a (i+2,z)) * r (i+2,z))) (hr (i+1))
  rw [zero_mul] at hh
  refine Eq.trans ?_ hh
  rw [sum_mul]
  simp only [mul_sum,pairAxis]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem twoPlaces_eq (w : Array3 n) (lam : ℝ) (hr : Perpendicular a r) (i : Fin 3) :
    ∑ v, (probability w v:ℂ) * twoPlaces a r i v =
      (∑ y, ∑ z, pairRem w a lam i (y,z) * r (i+1,y) * r (i+2,z)) / (n:ℂ)^2 := by
  have he : (∑ y, ∑ z, pairRem w a lam i (y,z) * r (i+1,y) * r (i+2,z)) =
      ∑ y, ∑ z, fiber w a i (y,z) * r (i+1,y) * r (i+2,z) := by
    simp only [pairRem,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
      mul_assoc,← mul_sum]
    have hh := pairAxis_zero hr i
    simp only [mul_assoc] at hh
    rw [hh,mul_zero,sub_zero]
  rw [he,box_sum_last i]
  simp only [twoPlaces,put_first,put_second,put_third,fiber,wheel,probability,sum_mul,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

end NearTransversals
