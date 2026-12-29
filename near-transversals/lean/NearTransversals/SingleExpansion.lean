module

public import NearTransversals.SingleDiagonal

@[expose] public section

/-! Exact identification of the contribution of a nonconstant uniform axis. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n k j : ℕ} {u : Point n} {lam : ℝ} {w : Array3 n} {E : System n}

def profilePower (w : Array3 n) (u : Point n) (lam : ℝ) (k j : ℕ) (z : Plane n) :=
  ∑ r : Fin j → Choice3, rowPoly w u lam (singleProfile (n-3*k) r) z

theorem profile_poly (w : Array3 n) (u : Point n) (lam : ℝ) (k j : ℕ) :
    Contour.Poly (profilePower w u lam k j) := by
  unfold profilePower
  apply Contour.Poly.sum
  exact fun _ _ => row_poly _ _ _ _

theorem profile_eval (h : Uniform u) (hz : ZeroMeans u) (hn : 0 < n) (w : Array3 n) (lam : ℝ)
    (hj : j ≤ k) (hk : 3*k ≤ n) (z : Plane n) :
    profilePower w u lam k j z =
      (∑ t, oriented w (scaled u) lam (remainder u (repeatPoint z))
        (overlap u (repeatPoint z)) t)^j *
        (∏ i, overlap u (repeatPoint z) i)^(k-j) * linear z ^ (n-3*k) := by
  rw [profilePower,Fintype.sum_pow,sum_mul,sum_mul]
  exact sum_congr rfl fun r _ => profile_product h hz hn w lam r hj hk z

theorem mixed_expansion (hf : Stationary w u lam) (h : Uniform u) (hz : ZeroMeans u)
    (hn : 0 < n) (hk : 3*k ≤ n) :
    partialPower w k = fun z => ∑ j ∈ range (k+1), ((k.choose j:ℂ) * (lam:ℂ)^(k-j)) *
      profilePower w u lam k j z := by
  funext z
  rw [partialPower,cubicForm,hf.split hn,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [profile_eval h hz hn w lam (Nat.le_of_lt_succ (mem_range.mp hj)) hk,mul_pow]
  ring

theorem mixed_eq (hE : IsSteiner E) (hf : Stationary (incidence E) u lam) (h : Uniform u)
    (hz : ZeroMeans u) (hk : k < n/3) (p : Parameters) :
    contribution (incidence E) k p.α u = series (incidence E) (scaled u) lam k ⌊p.α*n⌋₊ := by
  have hn : 0 < n := by omega
  rw [contribution,mixed_expansion hf h hz hn (by omega),
    pair_sum _ (profilePower (incidence E) u lam k) _ (fun j _ => profile_poly _ _ _ _ j)
      (projected_poly _ _),series]
  refine sum_congr rfl fun j _ => ?_
  unfold profilePower
  have he := pair_sum (univ : Finset (Fin j → Choice3))
    (fun r => rowPoly (incidence E) u lam (singleProfile (n-3*k) r)) (fun _ => 1)
    (fun r _ => row_poly _ _ _ _) (projected_poly p.α u)
  simp only [one_mul] at he
  rw [he,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sector_row hE hn hf.1 h _ _ _ (param_cut _ _),item,mul_ite,mul_zero]

end

end NearTransversals.OneBlock
