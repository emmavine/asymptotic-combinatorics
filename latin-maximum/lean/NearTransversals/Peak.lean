module

public import NearTransversals.ChordTransfer

@[expose] public section

/-! Orthogonal decomposition above every stationary triple in the weighted space. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {u z : Point n} {w : Array3 n} {ε lam : ℝ}

def Peak (w : Array3 n) (ε : ℝ) (u : Point n) :=
  High w ε u ∧ Stationary w u ‖form w u‖

theorem peak_of_stationary (hn : 0 < n) (hs : Stationary w u lam) (hl : 1-ε ≤ lam) :
    Peak w ε u := by
  have he : ‖form w u‖ = lam := by
    rw [form_scaled hn,(hs.frame hn).cubic_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.2.1]
  exact ⟨⟨hs.1,he.symm ▸ hl⟩,by rw [he]; exact hs⟩

def projection (w : Array3 n) (i : Fin 3) (u : Point n) :=
  (‖form w u‖:ℂ) • singleLift w i u

def deviation (w : Array3 n) (i : Fin 3) (u : Point n) :=
  doubleLift w i u - projection w i u

theorem recombine (w : Array3 n) (i : Fin 3) (u : Point n) :
    projection w i u + deviation w i u = doubleLift w i u := add_sub_cancel _ _

theorem Peak.orth (hz : Peak w ε z) (hw : Polystochastic w) (hn : 0 < n) (i : Fin 3)
    (u : Point n) : herm (projection w i u) (deviation w i z) = 0 := by
  have hh : herm (singleLift w i u) (deviation w i z) = 0 := by
    rw [deviation,herm_sub,lift_stationary hw hz.2,projection,herm_right,single_inner hw hn,sub_self]
  rw [projection,← one_smul ℂ (deviation w i z),herm_scale,hh,mul_zero]

theorem projected_inner (hw : Polystochastic w) (hn : 0 < n) (i : Fin 3) (u z : Point n) :
    herm (projection w i u) (projection w i z) =
      (‖form w u‖:ℂ) * (‖form w z‖:ℂ) * conj (overlap u z i) := by
  rw [projection,projection,herm_scale,Complex.conj_ofReal,single_inner hw hn]

theorem projected_norm (hw : Polystochastic w) (hn : 0 < n) (i : Fin 3) (u z : Point n) :
    ‖herm (projection w i u) (projection w i z)‖ =
      ‖form w u‖ * ‖form w z‖ * ‖overlap u z i‖ := by
  rw [projected_inner hw hn,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]

theorem Peak.dev_energy (hu : Peak w ε u) (hw : Polystochastic w) (hn : 0 < n) (i : Fin 3) :
    energy (deviation w i u) ≤ 2*ε := by
  have he := energy_orth (hu.orth hw hn i u)
  rw [recombine,double_unit hw hu.1.1,projection,energy_smul,single_unit hw hn hu.1.1,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  linarith only [he,hu.1.2,sq_nonneg (1-‖form w u‖)]

theorem herm_left {ι : Type*} [Fintype ι] (x y z : Vec ι) :
    herm (x+y) z = herm x z + herm y z := by
  simp only [herm,Pi.add_apply,map_add,add_mul,sum_add_distrib]

theorem split_inner (hu : Peak w ε u) (hz : Peak w ε z) (hw : Polystochastic w) (hn : 0 < n)
    (i : Fin 3) : herm (doubleLift w i u) (doubleLift w i z) =
      herm (projection w i u) (projection w i z) + herm (deviation w i u) (deviation w i z) := by
  have he := herm_swap (deviation w i u) (projection w i z)
  rw [hu.orth hw hn,map_zero] at he
  rw [← recombine w i u,← recombine w i z,herm_left,herm_add,herm_add,hz.orth hw hn,he,
    add_zero,zero_add]

theorem Peak.compare (hu : Peak w ε u) (hz : Peak w ε z) (hw : Polystochastic w)
    (hn : 0 < n) (he : 0 ≤ ε) (i : Fin 3) :
    ‖overlap u z i‖ ≤ ‖overlap u z (i+1)‖ * ‖overlap u z (i+2)‖ + 6*ε := by
  have hd : ‖herm (deviation w i u) (deviation w i z)‖ ≤ 2*ε := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact (herm_bound _ _).trans ((mul_le_mul (hu.dev_energy hw hn i)
      (hz.dev_energy hw hn i) (energy_nonneg _) (by positivity)).trans_eq (sq _).symm)
  have hh := norm_sub_le (herm (doubleLift w i u) (doubleLift w i z))
    (herm (deviation w i u) (deviation w i z))
  rw [split_inner hu hz hw hn,add_sub_cancel_right,projected_norm hw hn,
    ← split_inner hu hz hw hn,double_inner hw,norm_mul] at hh
  have hc : 1-2*ε ≤ ‖form w u‖ * ‖form w z‖ := by
    nlinarith only [hu.1.2,hz.1.2,mul_nonneg (sub_nonneg.mpr hu.2.2.2.1)
      (sub_nonneg.mpr hz.2.2.2.1)]
  linarith only [hh,hd,he,mul_le_mul_of_nonneg_right hc (norm_nonneg (overlap u z i)),
    mul_le_mul_of_nonneg_left (overlap_bound hu.1.1 hz.1.1 i) he]

end

end NearTransversals.Geometry
