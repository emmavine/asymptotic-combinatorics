module

public import SteinerMatchings.Localization.Radial

@[expose] public section

/-! A fixed strength and a degree threshold independent of the ambient space. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Localization

/-- A trace-controlled quadratic square. -/
structure Control {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β) : Prop extends PositiveSquare Q where
  trace : ∀ {a : ℝ}, 0 ≤ a → ∀ x, realTraceAt (cubic Q a) x ≤ 6*a*‖x‖^2

/-- The factor can be transported either by a short displacement or by
a displacement on which the quadratic map is small. -/
def Transport {ι β : Type*} [Fintype ι] [Fintype β]
    (Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β) (K : ℝ)
    (e : ℕ) (F : Vec ι → ℂ) : Prop :=
  ∀ (x y : Space ι) (R u : ℝ), ‖x‖ ≤ R → ‖y‖ ≤ R → 0 ≤ u →
    (‖x-y‖ ≤ u ∨ ‖Q (x-y) (x-y)‖ ≤ u^2) →
    ‖F (readVec x) - F (readVec y)‖ ≤ K * u * R^(e-1)

/-- The factors are allowed to have different degrees, including one. -/
structure Factors {ι β σ : Type*} [Fintype ι] [Fintype β] [Fintype σ]
    (Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β) (d m : ℕ) (δ K C : ℝ)
    (G P : Vec ι → ℂ) (deg : σ → ℕ) (f : σ → Vec ι → ℂ) : Prop where
  deg_pos : ∀ i, 1 ≤ deg i
  deg_le : ∀ i, deg i ≤ d
  sum_deg : ∑ i, deg i = m
  prod : ∀ z, G z = ∏ i, f i z
  move : ∀ i, Transport Q K (deg i) (f i)
  cap : ∀ y : Space ι, ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
    (∀ i, b^(deg i) * ‖f i (readVec y)‖ ≤ ((1-δ)*‖y‖)^(deg i)) ∧
    ‖P (readVec y)‖ ≤ C * (b*‖y‖)^m

structure Scale (δ ρ η α a K : ℝ) (d m : ℕ) : Prop extends Gaps δ ρ η where
  size : 0 < m
  K_le : 1 ≤ K
  α_pos : 0 < α
  α_le : α ≤ η
  small_cost : 2*K*α ≤ η^d
  a_pos : 0 < a
  curvature : 6*a = ρ * α^6
  enough : 1 ≤ a * (α^d*α)^4 * α^2 * m

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
  {Q : Space ι →L[ℝ] Space ι →L[ℝ] Space β}
  {δ ρ η α a K C : ℝ} {d m e : ℕ} {F G P : Vec ι → ℂ}

theorem choose_scale (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 1 ≤ d) (hk : 1 ≤ K) :
    ∃ (M : ℕ), ∀ m ≥ M, ∃ ρ η α a, Scale δ ρ η α a K d m := by
  obtain ⟨ρ,η,g⟩ := choose_gaps hδ hδ'
  have hr := g.rpos
  have he := g.small
  have hp : 0 < K := by linarith
  let α := η^d/(2*K)
  let a := ρ*α^6/6
  have hα : 0 < α := by unfold α; positivity
  have ha : 0 < a := by unfold a; positivity
  have heq : 2*K*α = η^d := mul_div_cancel₀ _ (by positivity)
  have ht : η^d ≤ η := pow_le_of_le_one he.le g.unit (by omega)
  have hu : α ≤ η := by nlinarith
  let w := a*(α^d*α)^4*α^2
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / w)
  refine ⟨N+1, fun m hm => ⟨ρ,η,α,a,g,by omega,hk,hα,hu,heq.le,ha,by unfold a; ring,?_⟩⟩
  rw [mul_comm _ (m:ℝ)]
  apply (div_le_iff₀ hw).mp
  exact hN.le.trans (Nat.cast_le.mpr (by omega))

theorem Scale.α_unit (g : Scale δ ρ η α a K d m) : α ≤ 1 := g.α_le.trans g.unit

theorem Control.resolved (h : Control Q) (g : Scale δ ρ η α a K d m)
    (z : Space ι) {D : ℝ} (hd : √(m:ℝ) ≤ D) (hz : α*‖z‖ ≤ D) :
    let x := resolve (cubic Q a) z
    ‖Q x x‖ ≤ (α^d*α*D)^2 := by
  have ha := g.a_pos
  have hα := g.α_pos
  have hD : 0 ≤ D := (sqrt_nonneg _).trans hd
  have hm : (m:ℝ) ≤ D^2 := (sq_sqrt (Nat.cast_nonneg _)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) hd 2)
  have he := h.toPositiveSquare.small ha.le z
  dsimp only
  rw [← sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)]
  apply (mul_le_mul_iff_right₀ ha).mp
  refine he.trans ?_
  calc
    ‖z‖^2 ≤ (a * (α^d*α)^4 * α^2 * m)*‖z‖^2 :=
      le_mul_of_one_le_left (sq_nonneg _) g.enough
    _ = a * (α^d*α)^4 * (m:ℝ) * (α*‖z‖)^2 := by ring
    _ ≤ a * (α^d*α)^4 * D^2 * D^2 := by gcongr
    _ = _ := by ring

end Localization

end

end SteinerMatchings
