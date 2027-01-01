module

public import SteinerMatchings.Directions.Maximum
public import SteinerMatchings.Directions.Derivative

@[expose] public section

/-! An interior maximum is stationary in every complex direction. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}
variable {w : Table d n}

open Filter Topology

theorem Maximum.scaled (hm : Maximum w z v) (hx : 0 < energy u)
    (hu : √(energy u)/2 ≤ ‖herm z u‖) :
    (value w u)^2 ≤ (value w v)^2 * (energy u)^d := by
  let c := √(energy u)
  have hc : 0 < c := sqrt_pos_of_pos hx
  have hc2 : c^2 = energy u := sq_sqrt hx.le
  have hnorm : ‖(c:ℂ)⁻¹‖ = c⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have hcap : (c:ℂ)⁻¹ • u ∈ cap z := by
    constructor
    · rw [energy_smul,hnorm,inv_pow,hc2,inv_mul_cancel₀ hx.ne']
    · rw [herm_right,norm_mul,hnorm,le_inv_mul_iff₀ hc]
      change c/2 ≤ _ at hu
      linarith
  have hb := hm _ hcap
  rw [homogeneous,norm_mul,norm_pow,hnorm,inv_pow,inv_mul_le_iff₀ (by positivity)] at hb
  have hv := (Complex.abs_re_le_norm (Laws.form w u)).trans hb
  change |value w u| ≤ _ at hv
  have hh := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm d 2,pow_mul,hc2,mul_comm] at hh
  exact hh

theorem Maximum.critical (hm : Maximum w z v) (hv : energy v = 1)
    (hi : 1/2 < ‖herm z v‖) (u : Vec (Fin n)) :
    IsLocalMax (fun t : ℝ => (value w (v+(t:ℂ) • u))^2 -
      (value w v)^2 * (energy (v+(t:ℂ) • u))^d) 0 := by
  have hc : Continuous (fun t : ℝ => energy (v+(t:ℂ) • u)) := by unfold energy; fun_prop
  have h₁ := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds
    (show (0:ℝ) < energy (v + ((0:ℝ):ℂ) • u) by simp [hv]))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0,
      √(energy (v+(t:ℂ) • u))/2 < ‖herm z (v+(t:ℂ) • u)‖ := by
    apply ContinuousAt.eventually_lt
    · exact (hc.sqrt.div_const _).continuousAt
    · unfold herm
      fun_prop
    · simpa [hv] using hi
  show ∀ᶠ t : ℝ in 𝓝 0, _ ≤ _
  filter_upwards [h₁,h₂] with t ht hu
  simp only [Complex.ofReal_zero,zero_smul,add_zero,hv,one_pow,mul_one,sub_self]
  exact sub_nonpos.mpr (hm.scaled ht hu.le)

theorem Maximum.real_equation (hm : Maximum w z v) (hw : Laws.Symmetric w) (hv : energy v = 1)
    (hi : 1/2 < ‖herm z v‖) (hp : 0 < value w v) (i : Fin d) (u : Vec (Fin n)) :
    (atPlace w i u v).re = value w v * (herm v u).re := by
  have hh := (hm.critical hv hi u).hasDerivAt_eq_zero
    (((real_deriv hw i u v).pow 2).sub (((energy_deriv u v).pow d).const_mul ((value w v)^2)))
  simp only [Complex.ofReal_zero,zero_smul,add_zero,hv,one_pow,mul_one,Nat.cast_ofNat,
    show (2:ℕ)-1 = 1 by decide,pow_one] at hh
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  apply (mul_left_cancel₀ (show (2:ℝ)*value w v*d ≠ 0 by positivity))
  linarith

theorem Maximum.stationary (hm : Maximum w z v) (hw : Laws.Symmetric w) (hv : energy v = 1)
    (hi : 1/2 < ‖herm z v‖) (hp : 0 < value w v) (i : Fin d) (u : Vec (Fin n)) :
    atPlace w i u v = (value w v:ℂ) * herm v u := by
  apply Complex.ext
  · simpa [Complex.mul_re] using hm.real_equation hw hv hi hp i u
  · have hh := hm.real_equation hw hv hi hp i (Complex.I • u)
    simp only [atPlace_mul,herm_right,Complex.I_mul_re,mul_neg,neg_inj] at hh
    simpa [Complex.mul_im]

theorem capture (h : Laws.Balanced w) (hs : Laws.Symmetric w) (hn : 0 < n) (hd : 3 ≤ d)
    (hz : energy z = 1) (he : 1-ε ≤ ‖Laws.form w z‖)
    (he' : ε < 1) (hb : 4*√(2*ε) ≤ b) (hb' : b < 1/2) :
    ∃ v, Peak w ε v ∧ 1-b ≤ ‖herm z v‖ := by
  obtain ⟨v,hv,hr,hm,hl⟩ := attained w (by omega) hz
  have hh := he.trans hl
  have hc := (split_overlap h hn hd hz hv.1 he (hh.trans (Complex.re_le_norm _)) hb).2 hv.2
  have hi : 1/2 < ‖herm z v‖ := by linarith
  exact ⟨v,⟨hv.1,hh,hr,hm.stationary hs hv.1 hi (by linarith)⟩,hc⟩

end Directions

end

end SteinerMatchings
