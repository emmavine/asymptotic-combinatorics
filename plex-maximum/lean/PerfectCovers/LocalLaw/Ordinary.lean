module

public import PerfectCovers.LocalLaw.Scale
public import PerfectCovers.LocalLaw.Packets

@[expose] public section

/-! Uniform estimates for the ordinary factors in both products. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

open Real

variable {B : ℕ} {η : ℝ} {E : Finset (Coord n)} {r : ℂ} {z : Point n}

theorem scalar_packet (s : Scale n B C η) (h : Estimates L (frequency a χ) a r z C) :
    Packet (r^n) ((n:ℂ)*(r-1)) (C*amp C) η := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast s.hn
  have ht := (le_div_iff₀ hn).mp h.bound
  have he : ∑ _ : Fin n, ‖r-1‖ ≤ C*amp C := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    exact ht.trans s.amp_bound
  have hz := Packet.of_increments univ (fun _ : Fin n => r-1) he s.hp.le s.hs
    (fun _ _ => s.scalar_small h)
  simpa only [add_sub_cancel,prod_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hz

theorem outside_packet (s : Scale n B C η) (hL : IsLatin L)
    (hb : ((badCells L a).card:ℝ) ≤ C*n) (h : Estimates L (frequency a χ) a r z C)
    (hl : ∀ w ∉ E, ((badStar L a w).card:ℝ) ≤ η/4*n) :
    Packet (r^n * ∏ w ∈ Eᶜ, (1+z w)) ((n:ℂ)*(r-1) + ∑ w ∈ Eᶜ, z w) (budget C) η := by
  have hg : ∑ w ∈ Eᶜ, ‖z w‖ ≤ 15*C*amp C :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans
      (total_l1 s.hn s.hc h hb)
  have he (w) (hw : w ∈ Eᶜ) : ‖z w‖ ≤ η :=
    (outside s.hn hL h hl (mem_compl.mp hw)).trans (by linarith [s.step,s.hp])
  have ht := (scalar_packet s h).combine (Packet.of_increments Eᶜ z hg s.hp.le s.hs he)
  exact ht.relax (by unfold budget; linarith [s.cell_cost,s.hc]) s.hp.le

theorem ordinary_packet (s : Scale n B C η) (χ : AddChar G ℂ) (E : Finset (Coord n))
    (hb : ((badCells L a).card:ℝ) ≤ C*n) :
    Packet (∏ p ∈ ordinary L E, cellFactor L a χ p)
      (∑ p ∈ ordinary L E, diff L (frequency a χ) p / (n:ℂ)) (budget C) η := by
  have hn := s.hn
  have hh (p : Cell n) : ‖diff L (frequency a χ) p/(n:ℂ)‖ ≤ η := by
    rw [norm_div,Complex.norm_natCast]
    have he := diff_bound L (frequency_flat a χ) p
    have hg : ‖diff L (frequency a χ) p‖ ≤ 2*amp C := by linarith [amp_ge s.hc]
    exact (div_le_div₀ (by have := amp_pos s.hc; positivity) hg
      (by positivity) (inv_order hn).2).trans (s.step.trans (by linarith [s.hp]))
  have hl := (cell_l1 hn χ hb (ordinary L E)).trans (show 2*C ≤ budget C by
    unfold budget
    linarith [s.cell_cost,s.hc])
  have hx := Packet.of_increments (ordinary L E) (fun p => diff L (frequency a χ) p / (n:ℂ))
    hl s.hp.le s.hs (fun p _ => hh p)
  simpa only [cellFactor,diff,char_prod] using hx

end Local

end

end PerfectCovers
