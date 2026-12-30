module

public import SteinerMaxima.Assembly.Skeleton

@[expose] public section

/-! Choose all tolerances before the order, then one cover before the deleted set. -/

namespace SteinerMaxima.Assembly

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Directions SteinerMatchings.Sectors
open SteinerMatchings.Localization (bracket)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {S : Finset (Vec (Fin n))} {H : Finset (Fin n)} {w : Laws.Table d n}
  {α ε b ξ B : ℝ} {E : System n}

theorem sufficient (extend : Extension) (readCount : Readout) (combine : Aggregate)
    (h : SectorLaw) : MainSum := by
  obtain ⟨a,t,C,ha,ha',ht,_,hs⟩ := h
  intro x hx hx'
  let r := min (a/256) (x/8)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨e,he,hg⟩ := Accuracy.exists_small hx hx' hr (min_le_right _ _)
    (show (0:ℝ) < min t (1/100) by positivity)
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he
  obtain ⟨N,hN⟩ := hs (x/4) (by positivity)
  obtain ⟨M,hM⟩ := common_tail hg ha ha' (min_le_left _ _)
  obtain ⟨L,hL⟩ := exists_nat_gt ((1+C)*2/x)
  refine ⟨e,hg.positive,he₂,4+L+N+M,?_⟩
  intro m hm j hj hj' F hF seed hseed
  have hn : 0 < m := by omega
  have hd : j ≤ m := by omega
  have hb : 1+C ≤ x*(m:ℝ)/2 := by
    have hl : (L:ℝ) ≤ m := by exact_mod_cast (show L ≤ m by omega)
    have hh := (div_lt_iff₀ hx).mp (hL.trans_le hl)
    linarith
  let W := Laws.completion j F
  have hw : Laws.Balanced W := Design.completion_balanced hd hF
  have hw' : Laws.Symmetric W := Design.completion_symmetric j F
  obtain ⟨A,hsub,hA⟩ := extend hw hw' hn hj hg seed hseed
  refine ⟨A,hsub,hA.toNet,hA.toNet.size hw hn hj hg,?_⟩
  intro D hD l hl
  obtain ⟨hc,hu⟩ := hN m (by omega) j hj hj' F hF e hg.positive he₁ D hD l hl
  have hr' := hM j hj hj' m (by omega) W hw hw' A hA D hD l hl
  have hc' := hc _ (center_peak hw hw' hn (by omega) hg.positive.le) rfl
  have hh := readCount (α := a) hj hd hF hl (hA.toNet.center_out hn)
  refine combine A (B := C) hx hb (hA.toNet.size_nat hw hn hj hg) hh hr' hc' ?_
  intro v hv
  have hp := hA.good v hv
  exact hu v hp (hp.zero_mean hw hn hj (by linarith [hg.small]) (hA.away v hv))

end

end SteinerMaxima.Assembly
