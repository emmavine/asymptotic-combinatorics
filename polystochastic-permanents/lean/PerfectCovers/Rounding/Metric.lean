module

public import PerfectCovers.Rounding.Skeleton

@[expose] public section

/-! Conversion between squared ray distance and the normalized projective chord. -/

namespace PerfectCovers.Half.Round

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

open NearTransversals.Contour NearTransversals.Prox

theorem scale_chord (u v : Point n) (i : Fin 3) (c : ℂ) :
    ∑ x, ‖scaled u (i,x)-c*scaled v (i,x)‖^2 =
      (n:ℝ)*‖writeVec (block u i) - writeVec (c • block v i)‖^2 := by
  rw [← map_sub,norm_write_sq,energy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change ‖(Real.sqrt n:ℂ)*u (i,x) - c*((Real.sqrt n:ℂ)*v (i,x))‖^2 =
    (n:ℝ)*‖u (i,x)-c*v (i,x)‖^2
  rw [mul_left_comm c,← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

theorem rays_iff (hu : UnitBlocks u) (hv : UnitBlocks v) :
    Rays M (scaled u) (scaled v) ↔ ∀ i, (n:ℝ)*distance u v i ^ 2 ≤ M := by
  constructor
  · intro h i
    obtain ⟨c,hc,he⟩ := h i
    rw [scale_chord] at he
    have hh := chord_le (x := block u i) (y := block v i) (hu i) (hv i) hc
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gap_nonneg _) hh 2)
      (Nat.cast_nonneg n)).trans he
  intro h i
  obtain ⟨c,hc,he⟩ := chord_eq (x := block u i) (y := block v i) (hu i) (hv i)
  refine ⟨c,hc,?_⟩
  rw [scale_chord,he]
  exact h i

theorem separate (ha : Representatives (graph L) ε AllBlocks A)
    (hs : SeparationFacts (graph L) ε AllBlocks) (he : ε ≤ 1/10000)
    (hu : u ∈ A) (hv : v ∈ A) (hm : M < n) (h : Rays M (scaled u) (scaled v)) :
    u = v := by
  by_contra hn
  have hp := (ha.good _ hu).1
  have hq := (ha.good _ hv).1
  have hd := hs.2.2.1 u hp trivial v hq trivial (fun e => hn (ha.distinct _ hu _ hv e))
  have hr := (rays_iff hp.1.1 hq.1.1).mp h 0
  rw [distance_sq hp.1.1 hq.1.1] at hr
  have hh : 1 ≤ 2-2*‖overlap u v 0‖ := by linarith [hd 0]
  exact hm.not_ge ((le_mul_of_one_le_right (Nat.cast_nonneg n) hh).trans hr)

theorem distance_of_equivalent (hu : UnitBlocks u) (hv : UnitBlocks v)
    (h : Equivalent u v) (i : Fin 3) : distance u v i = 0 := by
  rw [distance,h.overlap_norm hu,gap]
  norm_num

end

end PerfectCovers.Half.Round
