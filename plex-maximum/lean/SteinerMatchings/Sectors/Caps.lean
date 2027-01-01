module

public import SteinerMatchings.Sectors.Residual

@[expose] public section

/-! The form and the free factor are simultaneously small away from the axes. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open Directions (Net axes Accuracy)

variable {w : Laws.Table d n} {S : Finset (Vec (Fin n))} {ε b ξ δ : ℝ}

structure Loss (d : ℕ) (α ε b δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  form : 1-ε ≤ (1-δ)^d
  linear : δ ≤ 4*b
  near : exp (-(α/2)) ≤ 1-δ

theorem choose_loss (hd : 3 ≤ d) (g : Accuracy ε b ξ) (hα : 0 < α) (hα' : α ≤ 1/100) :
    ∃ δ, Loss d α ε b δ := by
  have he := g.positive
  have hb : 0 < b := lt_of_lt_of_le (by positivity) g.split
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  let δ := min (ε/d) (min b (α/4))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hd',hb',ha'⟩ : δ ≤ ε/d ∧ δ ≤ b ∧ δ ≤ α/4 := by
    have hh : δ ≤ min (ε/d) (min b (α/4)) := le_rfl
    simpa only [le_min_iff] using hh
  refine ⟨δ,hδ,by linarith,?_,by linarith,?_⟩
  · have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -δ by linarith) d
    rw [sub_eq_add_neg 1 δ]
    linarith [(le_div_iff₀ hp).mp hd']
  · rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (α/2))
      (show 0 ≤ 1-δ by linarith)]

theorem decay (g : Loss d α ε b δ) (D : Finset (Fin n)) :
    exp (-(α*n/2)) ≤ (1-δ)^(n-D.card) := by
  have hh : exp (-(α*n/2)) = (exp (-(α/2)))^n := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [hh]
  exact (pow_le_pow_left₀ (exp_pos _).le g.near n).trans
    (pow_le_pow_of_le_one (sub_nonneg.mpr g.le) (by linarith [g.pos]) (Nat.sub_le _ _))

theorem damping (hS : Directions.Cover w ε b S) (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 3 ≤ d) (g : Accuracy ε b ξ) (hz : energy z = 1)
    (hα : 0 ≤ α) (hα' : α ≤ 1/100) (hb : b ≤ α/256) (hD : 2*D.card ≤ n)
    (hl : Loss d α ε b δ) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c^d*‖Laws.form w z‖ ≤ (1-δ)^d ∧
      c*‖Laws.linear z‖ ≤ 1-δ ∧
      ‖residual D ⌊α*n⌋₊ (axes S) z‖ ≤ cost D * c^(n-D.card) := by
  by_cases ha : ∃ v ∈ axes S, 1-4*b ≤ ‖herm v z‖
  · obtain ⟨v,hv,ht⟩ := ha
    have hh := sub_nonneg.mpr hl.le
    refine ⟨1-δ,hh,by linarith [hl.pos],?_,?_,?_⟩
    · apply mul_le_of_le_one_right (by positivity)
      simpa only [Directions.unit_norm hz,one_pow] using h.form_bound hn hd z
    · rw [← Directions.center_herm]
      exact mul_le_of_le_one_right hh (Directions.unit_inner (Laws.center_energy hn) hz)
    · exact (near_axis hS.toNet h hs hn hd g hz hv ht hα hα' hb hD).trans
        (mul_le_mul_of_nonneg_left (decay hl D) (cost_pos D).le)
  refine ⟨1,zero_le_one,le_rfl,?_,?_,?_⟩
  · rw [one_pow,one_mul]
    exact (le_of_not_ge (fun he => ha (hS.locate z hz he))).trans hl.form
  · rw [one_mul,← Directions.center_herm]
    exact (le_of_not_ge (fun he => ha ⟨_,mem_insert_self _ _,he⟩)).trans
      (sub_le_sub_left hl.linear 1)
  · rw [one_pow,mul_one]
    exact global_bound hS.toNet h hs hn hd g hz _

end Sectors

end

end SteinerMatchings
