module

public import SteinerMatchings.Sectors.Projection

@[expose] public section

/-! Smallness on the chosen cap and a uniform bound everywhere. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Sectors

variable {n d : ℕ} {u v x y z : Vec (Fin n)} {D : Finset (Fin n)} {α : ℝ}
open NearTransversals.OneBlock (repeatPoint unit_repeat)
open Directions (Net axes Accuracy)

variable {w : Laws.Table d n} {S : Finset (Vec (Fin n))} {ε b ξ : ℝ}

theorem separate (hS : Net w ε S) (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 3 ≤ d) (g : Accuracy ε b ξ)
    (hu : u ∈ axes S) (hv : v ∈ axes S) (hne : v ≠ u) : ‖herm u v‖ ≤ b := by
  have hp := hS.axis h hs hn hd g.positive.le hu
  have hq := hS.axis h hs hn hd g.positive.le hv
  apply (Directions.split_overlap h hn hd hp.unit hq.unit hp.high_abs hq.high_abs g.split).1
  rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
  · exact False.elim (hne rfl)
  · exact hS.away _ hv'
  · rw [herm_swap,Complex.norm_conj]
    exact hS.away _ hu'
  · exact hS.apart _ hu' _ hv' (Ne.symm hne)

theorem axis_count (hS : Net w ε S) (h : Laws.Balanced w) (hn : 0 < n)
    (hd : 3 ≤ d) (g : Accuracy ε b ξ) : (axes S).card ≤ 2*n+1 := by
  rw [axes,card_insert_of_notMem (hS.center_out hn)]
  exact Nat.succ_le_succ (hS.size_nat h hn hd g)

def cost (D : Finset (Fin n)) : ℝ :=
  (2*(n:ℝ)+2) * ((n+1)*extra D)

theorem cost_pos (D : Finset (Fin n)) : 0 < cost D := by
  have := extra_pos D
  unfold cost
  positivity

theorem cost_sum {A : Finset (Vec (Fin n))} (ha : A.card ≤ 2*n+1)
    {t : ℝ} (ht : 0 ≤ t) {q : ℂ} {f : Vec (Fin n) → ℂ}
    (hq : ‖q‖ ≤ (n+1:ℝ)*(extra D*t))
    (hf : ∀ v ∈ A, ‖f v‖ ≤ (n+1:ℝ)*(extra D*t)) :
    ‖q - ∑ v ∈ A, f v‖ ≤ cost D * t := by
  have hh := extra_pos D
  have hs := (norm_sum_le _ _).trans (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul] at hs
  have he : (A.card:ℝ) ≤ 2*n+1 := by exact_mod_cast ha
  have hu := hs.trans (mul_le_mul_of_nonneg_right he (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add hq hu).trans_eq (by unfold cost; ring))

theorem global_bound (hS : Net w ε S) (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 3 ≤ d) (g : Accuracy ε b ξ) (hz : energy z = 1) (l : ℕ) :
    ‖residual D l (axes S) z‖ ≤ cost D := by
  rw [← mul_one (cost D)]
  unfold residual
  apply cost_sum (axis_count hS h hn hd g) zero_le_one
  · rw [mul_one]
    exact (unit_bound hz).trans (le_mul_of_one_le_left (extra_pos D).le (by simp))
  intro v hv
  have hp := unit_repeat (hS.axis h hs hn hd g.positive.le hv).unit
  rw [mul_one]
  exact kept_bound (hp.orth (repeatPoint z) 0) (hp.split (unit_repeat hz) 0) l

theorem near_axis (hS : Net w ε S) (h : Laws.Balanced w) (hs : Laws.Symmetric w)
    (hn : 0 < n) (hd : 3 ≤ d) (g : Accuracy ε b ξ) (hz : energy z = 1)
    (hu : u ∈ axes S) (hm : 1-4*b ≤ ‖herm u z‖)
    (hα : 0 ≤ α) (hα' : α ≤ 1/100) (hb : b ≤ α/256) (hD : 2*D.card ≤ n) :
    ‖residual D ⌊α*n⌋₊ (axes S) z‖ ≤ cost D * exp (-(α*n/2)) := by
  have ha := unit_repeat (hS.axis h hs hn hd g.positive.le hu).unit
  have ht := unit_repeat hz
  have he : 1 - ‖herm u z‖^2 ≤ 8*b := by nlinarith [sq_nonneg (1-‖herm u z‖)]
  have he' : 1-‖overlap (repeatPoint u) (repeatPoint z) 0‖^2 ≤ 8*b := he
  rw [residual,← add_sum_erase _ _ hu,← sub_sub]
  apply cost_sum ((card_erase_le).trans (axis_count hS h hn hd g)) (exp_pos _).le
  · have hh := high (D := D) (ha.orth (repeatPoint z) 0) (ha.split ht 0)
      (α := α) (by rw [ha.perp_mass ht]; linarith)
    rw [perp_add] at hh
    exact hh
  intro v hv
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  have hv' := unit_repeat (hS.axis h hs hn hd g.positive.le hv).unit
  refine low_far (hv'.orth (repeatPoint z) 0) (hv'.split ht 0) hα hα' ?_ hD
  rw [onAxis,hv'.parallel_mass]
  refine (other_axis ha hv' ht 0).trans ?_
  have hsep : ‖overlap (repeatPoint v) (repeatPoint u) 0‖ ≤ b :=
    separate hS h hs hn hd g hv hu hne.symm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsep 2
  have h0 := (norm_nonneg _).trans hsep
  have h1 : b^2 ≤ b := by nlinarith [g.thin]
  linarith

end Sectors

end

end SteinerMatchings
