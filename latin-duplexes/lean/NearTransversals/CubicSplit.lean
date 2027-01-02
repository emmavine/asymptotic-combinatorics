module

public import NearTransversals.EvaluateRows

@[expose] public section

/-! Expansion of the cubic at a stationary point. -/

namespace NearTransversals

open Finset
open scoped BigOperators

noncomputable section

variable {n : ℕ} {a r u : Point n} {lam : ℝ} {w : Array3 n}

theorem split_terms (f g c : Fin 3 → ℂ) :
    (∏ i, (f i * c i + g i)) =
      (∏ i, f i) * (∏ i, c i) + (∏ i, g i) +
      (∑ i, f i * g (i+1) * g (i+2) * c i) +
      (∑ i, g i * f (i+1) * f (i+2) * (c (i+1)*c (i+2))) := by
  simp only [Fin.prod_univ_three,Fin.sum_univ_three,
    show (0:Fin 3)+1 = 1 by rfl,show (1:Fin 3)+1 = 2 by rfl,show (2:Fin 3)+1 = 0 by rfl,
    show (0:Fin 3)+2 = 2 by rfl,show (1:Fin 3)+2 = 0 by rfl,show (2:Fin 3)+2 = 1 by rfl]
  ring

theorem boxProd_split (u z : Point n) (v : Box n) :
    boxProd (scaled z) v =
      boxProd (scaled u) v * (∏ i, overlap u z i) + boxProd (remainder u z) v +
      (∑ i, twoPlaces (scaled u) (remainder u z) i v * overlap u z i) +
      (∑ i, onePlace (scaled u) (remainder u z) i v * (overlap u z (i+1)*overlap u z (i+2))) := by
  unfold boxProd
  conv_lhs => arg 2; ext i; rw [scaled_split u]
  exact split_terms (fun i => scaled u (i,v i)) (fun i => remainder u z (i,v i)) (overlap u z)

theorem form_split (hn : 0 < n) (w : Array3 n) (u z : Point n) :
    form w z =
      cubic w (scaled u) * (∏ i, overlap u z i) + cubic w (remainder u z) +
      (∑ i, (∑ v, (probability w v:ℂ) * twoPlaces (scaled u) (remainder u z) i v) * overlap u z i) +
      (∑ i, (∑ v, (probability w v:ℂ) * onePlace (scaled u) (remainder u z) i v) *
        (overlap u z (i+1)*overlap u z (i+2))) := by
  rw [form_scaled hn]
  unfold cubic
  simp only [boxProd_split u z,mul_add,mul_sum,← mul_assoc,sum_add_distrib,sum_mul]
  congr 1
  · congr 1
    rw [sum_comm]
  · rw [sum_comm]

theorem Stationary.split (hf : Stationary w u lam) (hn : 0 < n) (z : Point n) :
    form w z = (∑ t, oriented w (scaled u) lam (remainder u z) (overlap u z) t) +
      (lam:ℂ) * ∏ i, overlap u z i := by
  have hh := hf.frame hn
  have hp := hf.1.remainder_perp z
  rw [form_split hn w u, hh.cubic_eq,oriented_sum hn w lam hp]
  simp only [hh.onePlace_zero hp, zero_mul,sum_const_zero,add_zero]
  ring

end

end NearTransversals
