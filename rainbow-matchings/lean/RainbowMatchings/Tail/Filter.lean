module

public import RainbowMatchings.Normalize.Finite
public import NearTransversals.RootFilter

@[expose] public section

/-! An enlarged circle gives an estimate for every coefficient. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals Normalize Filter

namespace Tail

variable {n j m : ℕ} {s : Fin n} {χ : Coloring n} {d : ℕ}

theorem one_term {a : ℕ → ℝ} {M : ℝ} (hj : j ≤ m)
    (h : ∀ z : ℂ, ‖z‖ ≤ 5/4 → ‖∑ i ∈ range (m+1), z^i * (a i:ℂ)‖ ≤ M) :
    (5/4:ℝ)^j * |a j| ≤ M := by
  let c : ℂ := ((5/4:ℝ):ℂ)
  have hc : ‖c‖ = 5/4 := by unfold c; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  let v (i : ℕ) := c^i * (a i:ℂ)
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖∑ i ∈ range (m+1), z^i * v i‖ ≤ M := by
    have H := h (z*c) (by rw [norm_mul,hz,hc,one_mul])
    simpa only [v,mul_pow,mul_assoc] using H
  have hm : j < m+1 := by omega
  have H := coefficient_bound (range (m+1)) (fun i => i) v
    (fun _ hi => mem_range.mp hi) hm hb
  have he : ((range (m+1)).filter fun i => i = j) = {j} := by
    ext i
    simp [hm]
  rw [he,sum_singleton] at H
  simpa only [v,norm_mul,norm_pow,hc,Complex.norm_real,Real.norm_eq_abs] using H

theorem uniform {r : ℝ} (hr : 1 < r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n = 2*m → ∀ (s : Fin n) (χ : Coloring n),
      Factorization s χ → ∀ j ≤ m, (5/4:ℝ)^j * |D n j * b s χ j| ≤ 2*r^m := by
  obtain ⟨N,hN⟩ := Circle.on_circle hr
  refine ⟨N+2,?_⟩
  intro n hn m hm s χ h j hj
  apply one_term (a := fun i => D n i * b s χ i) hj
  intro z hz
  change ‖series s χ m z‖ ≤ _
  rw [← Normalize.identity hm (by omega) h z,norm_mul]
  exact mul_le_mul (scale_norm (by omega) m) (hN n (by omega) m hm s χ h z hz)
    (norm_nonneg _) (by norm_num)

end Tail

end

end RainbowMatchings
