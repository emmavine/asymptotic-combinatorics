module

public import PerfectCovers.Rounding.Skeleton

@[expose] public section

/-! Phase rounding on the retained representatives, including zero coordinates. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

open PerfectCovers.Stability NearTransversals.Words

theorem projection_error (z : ℂ) : ‖z-unit z‖^2 ≤ |‖z‖^2-1| := by
  rw [norm_sub_rev,adjust _ _ (norm_unit z) (recover z),sq_abs]
  rcases le_total ‖z‖ 1 with h | h
  · have hh := mul_le_mul_of_nonneg_left h (norm_nonneg z)
    linarith [neg_le_abs (‖z‖^2-1)]
  linarith [le_abs_self (‖z‖^2-1)]

theorem spin_near (hn : 0 < n) (hL : IsLatin L) (hk : K ≤ n/4)
    (hu : Peak (graph L) (K/n) u) : Rays (8*K) (scaled u) (spin u) := by
  intro i
  refine ⟨1,norm_one,?_⟩
  have hh := (hu.2.frame hn).defect_sum (graph_polystochastic hL) (level hn hk hu) i
  simp only [one_mul,spin]
  refine (sum_le_sum (s := univ) (fun x _ => projection_error (scaled u (i,x)))).trans ?_
  exact hh.trans (by linarith [peak_scale hn hu])

theorem triple_spin (x y z : ℂ) :
    ‖unit x*unit y*unit z - 1‖ = ‖conj (unit z) - unit x * unit y‖ := by
  symm
  rw [← mul_one ‖_ - _‖,← norm_unit z,← norm_mul,sub_mul,Complex.conj_mul',norm_unit,
    Complex.ofReal_one,one_pow,norm_sub_rev]

theorem spin_good (hn : 0 < n) (hL : IsLatin L) (hk : K ≤ n/4)
    (hu : Peak (graph L) (K/n) u) : faithful L (120*K) (spin u) := by
  refine ⟨spin_flat u,?_⟩
  rw [slack,Fintype.sum_prod_type]
  simp only [productAt,Fin.prod_univ_three,spin,triple_spin]
  exact graph_loss hn hL hk hu

end

end PerfectCovers.Half.Round
