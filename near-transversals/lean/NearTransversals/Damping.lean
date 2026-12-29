module

public import NearTransversals.LocalData
public import NearTransversals.Normalization

@[expose] public section

/-! Payment of the polynomial factors from the Gaussian exponent. -/

namespace NearTransversals.Prox

open Contour Real

noncomputable section

def extraCost (ρ η : ℝ) := 1 + 2 / (ρ * η^2)

def ready (ρ η : ℝ) (m : ℕ) := 2 / (ρ * η^20) ≤ (m : ℝ)

variable {m e : ℕ} {A C δ ρ η : ℝ}

theorem Gaps.cost (g : Gaps δ ρ η) : 0 < extraCost ρ η := by
  have := g.rpos
  unfold extraCost
  have := g.small
  positivity

theorem Gaps.absorb_extra (g : Gaps δ ρ η) (he : e ≤ 1) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 2*u) :
    u^e * v^e * exp (-(ρ*η^2*u^2)) ≤ extraCost ρ η := by
  have hp := g.rpos
  have hη := g.small
  have hs : 0 < ρ*η^2 := by positivity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · rw [pow_zero, pow_zero, one_mul, one_mul]
    exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [pow_one, pow_one, exp_neg, ← div_eq_mul_inv, extraCost]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_div_iff₀ (exp_pos _) hs]
    have hb : ρ * η^2 * u^2 ≤ exp (ρ * η^2 * u^2) := by
      linarith [add_one_le_exp (ρ * η^2 * u^2)]
    calc
      _ ≤ u * (2*u) * (ρ * η^2) := by gcongr
      _ = 2 * (ρ*η^2*u^2) := by ring
      _ ≤ _ := by gcongr

theorem Gaps.trace_loss (g : Gaps δ ρ η) (hm : 0 < m) (hr : ready ρ η m) :
    6 * strength η (radius m) / (η^2)^2 ≤ ρ * η^2 := by
  have hp := g.rpos
  have hη := g.small
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [ready, div_le_iff₀ (by positivity)] at hr
  rw [strength, radius_sq]
  field_simp
  nlinarith only [hr]

theorem Gaps.exponent (g : Gaps δ ρ η) (hm : 0 < m) (hr : ready ρ η m) (X Y : ℝ) :
    exp (-(η^2 - 6 * strength η (radius m) / (η^2)^2) * Y^2) * exp (-X^2) ≤
      exp (-X^2-ρ*η^2*Y^2) * exp (-(ρ*η^2*Y^2)) * exp (-((1-3*ρ)*η^2)*Y^2) := by
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (g.trace_loss hm hr) (sq_nonneg Y)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tensor ι} {H P : Vec ι → ℂ}

theorem Located.pair (h : Located T δ A C m e H P) (g : Gaps δ ρ η)
    (hm : 0 < m) (z : Space ι) :
    let w := endPoint T η (radius m) z
    let p := displacement (field T η (radius m)) z
    ‖H (readVec z)‖^m * ‖P (readVec w)‖ * exp (-‖p‖^2-ρ*η^2*‖z‖^2) ≤
      C * (lowerMass A m * (1-δ/2)^m) * ‖w‖^e := by
  have hh := h.base g (radius_pos hm) z
  have hc := h.nonneg
  let p := displacement (field T η (radius m)) z
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [mul_right_comm, mul_assoc C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (g.power hm A ‖p‖ ‖z‖) hc) (by positivity)

theorem Located.factor (h : Located T δ A C m e H P) (g : Gaps δ ρ η)
    (hm : 0 < m) (he : e ≤ 1) {L : Vec ι → ℂ}
    (hL : ∀ z, ‖L z‖ ≤ ‖writeVec z‖^e) (z : Space ι) :
    let w := endPoint T η (radius m) z
    let p := displacement (field T η (radius m)) z
    ‖H (readVec z) ^ m * L (readVec z)‖ * ‖P (readVec w)‖ *
      (exp (-‖p‖^2-ρ*η^2*‖z‖^2) * exp (-(ρ*η^2*‖z‖^2))) ≤
      C * (lowerMass A m * (1-δ/2)^m) * extraCost ρ η := by
  have hw := (g.distances (radius_pos hm) T z).2.2.2
  have hl := hL (readVec z)
  rw [write_read] at hl
  have hc := h.nonneg
  have hn := g.drop
  have hb := lowerMass_nonneg A m
  let w := endPoint T η (radius m) z
  let p := displacement (field T η (radius m)) z
  dsimp only
  rw [norm_mul, norm_pow]
  calc
    _ = (‖H (readVec z)‖^m * ‖P (readVec w)‖ * exp (-‖p‖^2-ρ*η^2*‖z‖^2)) *
        (‖L (readVec z)‖ * exp (-(ρ*η^2*‖z‖^2))) := by ring
    _ ≤ C * (lowerMass A m * (1-δ/2)^m) * ‖w‖^e *
        (‖z‖^e * exp (-(ρ*η^2*‖z‖^2))) :=
      mul_le_mul (h.pair g hm z) (mul_le_mul_of_nonneg_right hl (exp_pos _).le)
        (by positivity) (by positivity)
    _ = C * (lowerMass A m * (1-δ/2)^m) * (‖z‖^e * ‖w‖^e * exp (-(ρ*η^2*‖z‖^2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (g.absorb_extra he (norm_nonneg _) hw) (by positivity)

end

end NearTransversals.Prox
