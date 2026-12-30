module

public import SteinerMatchings.Localization.Data

@[expose] public section

/-! Transport of a bounded-degree factor and the radial loss. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Localization

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
  {Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β}
  {δ ρ η α a K C : ℝ} {d m e : ℕ} {F G P : Vec ι → ℂ}

theorem moved (h : Control Q) (g : Scale δ ρ η α a K d m)
    (he : 1 ≤ e) (he' : e ≤ d) (hF : Transport Q K e F)
    (z : Space ι) :
    let p := displacement (cubic Q a) z
    let w := deform (cubic Q a) (α^2) z
    let D := √(m:ℝ) + ‖p‖ + α*‖z‖
    ‖F (readVec z) - F (readVec w)‖ ≤ (η*D)^e := by
  intro p w D
  have ha := g.α_pos
  have hk : 0 ≤ K := by linarith [g.K_le]
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : √(m:ℝ) ≤ D := by
    unfold D
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hz : α*‖z‖ ≤ D := le_add_of_nonneg_left (by positivity)
  have hp : ‖p‖ ≤ ‖z‖ := ((h.toPositiveSquare.positive g.a_pos.le).bounds z).2
  have hp' : ‖p‖ ≤ D := (le_add_of_nonneg_left (sqrt_nonneg (m:ℝ))).trans
    (le_add_of_nonneg_right (by positivity))
  have hw : ‖w‖ ≤ ‖p‖ + α*(α*‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq,mul_assoc,add_comm]
  have hw' : ‖w‖ ≤ D := hw.trans (add_le_add (le_add_of_nonneg_left (sqrt_nonneg _))
    (mul_le_of_le_one_left (by positivity) g.α_unit))
  have heq : D*D^(e-1) = D^e := by rw [← pow_succ',Nat.sub_add_cancel he]
  have h₁ : ‖F (readVec z) - F (readVec p)‖ ≤ K*α*D^e := by
    have hx : ‖Q (z-p) (z-p)‖ ≤ (α^d*α*D)^2 := by
      change ‖Q (z-(z-_)) (z-(z-_))‖ ≤ _
      rw [sub_sub_cancel]
      exact h.resolved g z hd hz
    refine (hF z p ‖z‖ _ le_rfl hp (by positivity) (.inr hx)).trans ?_
    have hpow : α^d*‖z‖^(e-1) ≤ D^(e-1) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hz (e-1))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le g.α_unit (by omega))
        (by positivity)
    calc
      _ = K*α*D * (α^d*‖z‖^(e-1)) := by ring
      _ ≤ K*α*D * D^(e-1) := by gcongr
      _ = _ := by rw [mul_assoc (K*α),heq]
  have h₂ : ‖F (readVec p) - F (readVec w)‖ ≤ K*α*D^e := by
    have hdw : ‖p-w‖ ≤ α*D := by
      rw [norm_sub_rev]
      change ‖α^2 • z + p - p‖ ≤ _
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left hz ha.le
    refine (hF p w D (α*D) hp' hw' (by positivity) (.inl hdw)).trans_eq ?_
    rw [← mul_assoc,mul_assoc (K*α),heq]
  rw [← sub_add_sub_cancel _ (F (readVec p))]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [mul_pow]
  have hs : 2*K*α ≤ η^e := g.small_cost.trans (pow_le_pow_of_le_one g.small.le g.unit he')
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hD e)]

theorem square_loss (g : Scale δ ρ η α a K d m)
    {r t D : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hD : r ≤ D) (hw : t ≤ D)
    (hu : t ≤ r + α * D) :
    ((1-δ)*t + η*D)*t ≤ (1-δ)*r^2 + 3*η*D^2 := by
  have hp := g.small
  have hd := hr.trans hD
  have ht' : t^2-r^2 ≤ 2*η*D^2 := by
    rw [sq_sub_sq]
    by_cases h : t ≤ r
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
        (by positivity)
    calc
      _ ≤ (2*D)*(η*D) := by
        exact mul_le_mul (by linarith) (by linarith [mul_le_mul_of_nonneg_right g.α_le hd])
          (by linarith) (by positivity)
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr g.le)
  nlinarith only [hh,mul_le_mul_of_nonneg_left hw (mul_nonneg hp.le hd),
    mul_nonneg g.pos.le (show 0 ≤ η*D^2 by positivity)]

end Localization

end

end SteinerMatchings
