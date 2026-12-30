module

public import SteinerMatchings.Sectors.Caps
public import NearTransversals.SingleScale

@[expose] public section

/-! An arbitrarily small residual uniformly in the size and the forbidden set. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open Directions (Net axes Accuracy)
open Filter

variable {w : Laws.Table d n} {S : Finset (Vec (Fin n))} {ε b ξ δ : ℝ}

theorem cut (hS : Directions.Cover w ε b S) (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 3 ≤ d) (g : Accuracy ε b ξ)
    (hα : 0 ≤ α) (hα' : α ≤ 1/100) (hb : b ≤ α/256) (hD : 2*D.card ≤ n)
    (hl : Loss d α ε b δ) :
    Laws.Cut w (n-D.card) δ (cost D) (residual D ⌊α*n⌋₊ (axes S)) := by
  intro y
  obtain ⟨z,hz,he⟩ := OneBlock.normalize_vector hn y
  obtain ⟨c,hc,hc',hf,h₁,h₂⟩ := damping hS h hs hn hd g hz hα hα' hb hD hl
  refine ⟨c,hc,hc',?_,?_,?_⟩
  · rw [he,Directions.homogeneous,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),mul_pow,mul_left_comm,mul_comm ((1-δ)^d)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  · rw [he,← Directions.center_herm,herm_right,Directions.center_herm,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_left_comm,mul_comm (1-δ)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  · rw [he,residual_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),mul_pow,mul_comm (c^_),mul_left_comm (cost D)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem cost_bound (hD : 2*D.card ≤ n) (hn : 0 < n) {R : ℕ} (hr : D.card ≤ R) :
    cost D ≤ (32 * exp (R/2)) * ((n-D.card : ℕ):ℝ)^2 := by
  let m := ((n-D.card : ℕ):ℝ)
  have he : (n:ℝ) ≤ 2*m := by unfold m; exact_mod_cast (show n ≤ 2*(n-D.card) by omega)
  have hp : (1:ℝ) ≤ m := by unfold m; exact_mod_cast (show 1 ≤ n-D.card by omega)
  have hm : 0 < m := by linarith
  have hh : extra D ≤ exp (R/2) := by unfold extra; gcongr
  unfold cost
  have := extra_pos D
  calc
    _ ≤ 8*m * (4*m * exp (R/2)) := by gcongr <;> linarith
    _ = _ := by unfold m; ring

theorem localized (hd : 3 ≤ d) (g : Accuracy ε b ξ) (hα : 0 < α) (hα' : α ≤ 1/100)
    (hb : b ≤ α/256) (R : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w : Laws.Table d n, Laws.Balanced w → Laws.Symmetric w →
    ∀ S, Directions.Cover w ε b S → ∀ D : Finset (Fin n), D.card ≤ R →
    ∀ k h : ℕ, d*k+h+D.card = n →
    ‖Localization.bracket (n-D.card) (Laws.power w k h)
      (residual D ⌊α*n⌋₊ (axes S))‖ ≤ u := by
  obtain ⟨δ,hl⟩ := choose_loss hd g hα hα'
  obtain ⟨M,hM⟩ := Laws.localized hd hl.pos hl.le
  have hp : (0:ℝ) ≤ 1-δ/4 := by linarith [hl.le]
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 hp (by linarith [hl.pos])
  have he := ht.const_mul (32 * exp ((R:ℝ)/2))
  rw [mul_zero] at he
  obtain ⟨L,hL⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hu))
  refine ⟨1 + 2*R + L + M,?_⟩
  intro n hn w hw hs S hS D hD k h hk
  have hz : 0 < n := by omega
  have hh : 2*D.card ≤ n := by omega
  refine (hM (n-D.card) (by omega) n k h hz (by omega) (by omega) w hw hs _
    (cost_pos D).le _ (residual_poly _ _ _) (cut hS hw hs hz hd g hα.le hα' hb hh hl)).trans ?_
  refine (mul_le_mul_of_nonneg_right (cost_bound hh hz hD) (by positivity)).trans ?_
  rw [mul_assoc]
  exact (hL (n-D.card) (by omega)).le

end Sectors

end

end SteinerMatchings
