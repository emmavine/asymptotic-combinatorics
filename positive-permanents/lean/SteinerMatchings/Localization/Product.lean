module

public import SteinerMatchings.Localization.Transport

@[expose] public section

/-! The cap loss pays for the product one degree at a time. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Localization

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
  {Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β}
  {δ ρ η α a K C : ℝ} {d m e : ℕ} {F G P : Vec ι → ℂ}
variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {f : σ → Vec ι → ℂ}

theorem superadditive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 1 ≤ e) :
    x^e + y^e ≤ (x+y)^e := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  gcongr <;> linarith

theorem single {b u v X Y : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : 1 ≤ e) (hY : b^e*Y ≤ u^e) (hX : X-Y ≤ v^e) :
    b^e*X ≤ (u+v)^e := by
  have hh := mul_le_mul_of_nonneg_left hX (pow_nonneg hb e)
  have he' := mul_le_of_le_one_left (pow_nonneg hv e) (pow_le_one₀ hb hb' (n := e))
  refine le_trans ?_ (superadditive hu hv he)
  linarith

theorem Factors.pair (hf : Factors Q d m δ K C G P deg f)
    (h : Control Q) (g : Scale δ ρ η α a K d m) (hc : 0 ≤ C) (z : Space ι) :
    let p := displacement (cubic Q a) z
    let w := deform (cubic Q a) (α^2) z
    ‖G (readVec z)‖ * ‖P (readVec w)‖ * exp (-‖p‖^2-ρ*α^2*‖z‖^2) ≤
      C * ((m.factorial : ℝ) * (1-δ/2)^m) := by
  intro p w
  let D := √(m:ℝ) + ‖p‖ + α*‖z‖
  have ha := g.α_pos
  have hh := g.small
  have hD : 0 ≤ D := by unfold D; positivity
  have hd := sub_nonneg.mpr g.le
  obtain ⟨b,hb,hb',hy,hP⟩ := hf.cap w
  have hu : b^m * ‖G (readVec z)‖ ≤ ((1-δ)*‖w‖ + η*D)^m := by
    rw [hf.prod,norm_prod,← hf.sum_deg,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) ?_
    intro i _
    exact single hb hb' (by positivity) (by positivity) (hf.deg_pos i) (hy i)
      ((norm_sub_norm_le _ _).trans (moved h g (hf.deg_pos i) (hf.deg_le i) (hf.move i) z))
  have hp : ‖p‖ ≤ D := (le_add_of_nonneg_left (sqrt_nonneg (m:ℝ))).trans
    (le_add_of_nonneg_right (by positivity))
  have hz : α*‖z‖ ≤ D := le_add_of_nonneg_left (by positivity)
  have hw : ‖w‖ ≤ ‖p‖ + α*(α*‖z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq,mul_assoc,add_comm]
  have hw' : ‖w‖ ≤ D := hw.trans (add_le_add (le_add_of_nonneg_left (sqrt_nonneg _))
    (mul_le_of_le_one_left (by positivity) g.α_unit))
  have hl := square_loss g (norm_nonneg p) (norm_nonneg w) hp hw'
    (hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz ha.le)))
  have ht : ‖G (readVec z)‖ * ‖P (readVec w)‖ ≤
      C * ((1-δ)*‖p‖^2 + 3*η*D^2)^m := by
    calc
      _ ≤ ‖G (readVec z)‖ * (C * (b*‖w‖)^m) := by gcongr
      _ = C * ((b^m * ‖G (readVec z)‖) * ‖w‖^m) := by rw [mul_pow]; ring
      _ ≤ C * (((1-δ)*‖w‖ + η*D)^m * ‖w‖^m) := by gcongr
      _ ≤ _ := by rw [← mul_pow]; gcongr
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (power g.toGaps g.size ‖p‖ ‖z‖) hc

end Localization

end

end SteinerMatchings
