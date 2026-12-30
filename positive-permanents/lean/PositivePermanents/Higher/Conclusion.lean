module

public import PositivePermanents.Higher.Series
public import PositivePermanents.Sectors.Cover
public import ArrayPermanents.Assembly.Endpoint

@[expose] public section

/-! An expansion on the same family at all fixed error tolerances. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles ArrayPermanents.Caps ArrayPermanents.Multi

namespace Higher

variable {d n : ℕ} {w : Weights d n} {α ε t H a : ℝ}

theorem central (hd : 4 ≤ d) (hn : 0 < n) (hw : Polystochastic w) {C : ℝ} (hc : 0 < C)
    (h : ‖sector w n ⌊α*n⌋₊ (origin d n) - 1 - (correction w n:ℂ)‖ ≤ C/(n:ℝ)^(d-2)) :
    ‖sector w n ⌊α*n⌋₊ (origin d n) - 1‖ ≤ (C+1)/(n:ℝ) := by
  have hh := Assembly.correction_bound hd hn hw (le_refl n)
  rw [add_div]
  refine (norm_le_norm_sub_add _ (correction w n:ℂ)).trans
    (add_le_add (h.trans ?_) ?_)
  · simpa only [pow_one] using Assembly.power_compare hn (show 1 ≤ d-2 by omega) hc.le
  rw [Complex.norm_real,Real.norm_eq_abs]
  refine hh.trans ?_
  simpa only [pow_one] using Assembly.power_compare hn (show 1 ≤ d-3 by omega) zero_le_one

theorem at_width (hd : 4 ≤ d) (g : Width α ε) (b : Tails.Setting d H a t)
    (ha : α ≤ a) (he : ε ≤ t) (hx : Extraction d) (hcen : Central d α) :
    Sectors.Uniform d := by
  have hd' : 3 ≤ d := by omega
  obtain ⟨M,hM,hl⟩ := Radial.localization hd' g 1
  obtain ⟨C,hC,K,_,hc⟩ := hcen
  let R := max (C+1) (2 * constant d H)
  have hc' : C+1 ≤ R := le_max_left _ _
  have hr : 1 ≤ R := by linarith
  refine ⟨Sectors.constant ε,R,Sectors.one_le_constant _,hr,?_⟩
  intro δ hδ
  obtain ⟨L,ho⟩ := b.long g.positive ha hδ
  obtain ⟨P,hP⟩ := exists_nat_gt ((C+1)/δ)
  refine ⟨M+K+L+P,by omega,?_⟩
  intro n hn w hw
  have hn' : 0 < n := by omega
  obtain ⟨A,hA⟩ := Bundles.cover hw hn' hd' g.tiny
  have hm : multiplier w = 1 := if_neg (by omega : d ≠ 3)
  have hh := central hd hn' hw hC (hc n (by omega) w hw n le_rfl)
  apply Sectors.of_cover hd' hn' hw g.pos g.tiny hA (sector w n ⌊α*n⌋₊)
  · rw [← hx n hn' w n le_rfl,decompose]
    have ht := hl n (by omega) w hw A hA n le_rfl
    rw [pow_one] at ht
    exact ht.trans (div_le_div_of_nonneg_right hr (by positivity))
  · rw [hm,Complex.ofReal_one]
    exact hh.trans (div_le_div_of_nonneg_right hc' (by positivity))
  · intro u hu
    rw [hm,Complex.ofReal_one,one_mul]
    by_cases hz : u = origin d n
    · rw [hz,Assembly.origin_weight (by omega) hn' hw]
      refine hh.trans ?_
      rw [div_le_iff₀ (by positivity),mul_comm δ]
      exact (div_le_iff₀ hδ).mp (hP.le.trans (Nat.cast_le.mpr (by omega)))
    obtain ⟨hv,ht⟩ := Assembly.data hd hn' hw g hA hu hz
    exact ho n (by omega) w u hv (ht.trans he)
  · intro u hu hz
    obtain ⟨hv,ht⟩ := Assembly.data hd hn' hw g hA hu hz
    exact (series b g.positive ha hv (ht.trans he)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Envelope.rate_pos _ _).le)

theorem uniform (hd : 4 ≤ d) : Sectors.Uniform d := by
  obtain ⟨hx,a,ha,hc⟩ := Coefficients.identities hd
  obtain ⟨H,b,t,hs⟩ := Tails.choose_setting hd
  have hb := hs.apos
  have ht := hs.tpos
  let α := min a (min b (1/100))
  let ε := min t (α/1000000)
  have hp : 0 < α := by unfold α; positivity
  have hg : Width α ε := ⟨hp,(min_le_right _ _).trans (min_le_right _ _),
    by unfold ε; positivity,min_le_right _ _⟩
  exact at_width hd hg hs ((min_le_right _ _).trans (min_le_left _ _))
    (min_le_left _ _) hx (hc α hp (min_le_left _ _))

end Higher

end

end PositivePermanents
