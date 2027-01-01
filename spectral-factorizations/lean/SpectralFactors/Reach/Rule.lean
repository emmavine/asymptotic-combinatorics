module

public import SpectralFactors.Reach.Tiny

@[expose] public section

/-! The expansion guarantee for a single restriction. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows Budget Scale Bits

namespace Reach

variable {V I : Type} [Fintype V] [Fintype I] {A S T : Finset V} {R d k j : ℕ}
variable {x y : V} {P : FinProd} {G H : Edges V} {p : V → ℝ} {a : ℝ}

lemma gain (z : Large R d) (j : ℕ) :
    64 * gap R d (j+4) ≤ floorRate R ^ 2 * gap R d j := by
  have hr := z.pos
  have hd := z.dpos
  unfold gap tiny floorRate Scale.unit
  rw [pow_add]
  field_simp
  nlinarith only [z.step (i:=2) (c:=4096) (by decide) (by norm_num)]

lemma gain_one (z : Large R d) (j : ℕ) :
    64 * gap R d (j+4) ≤ floorRate R * gap R d j := by
  have hp := floor_pos z
  have hl : floorRate R ≤ 1 := by unfold floorRate; linarith [z.unit_le]
  exact (gain z j).trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one hp.le hl (by decide))
    (gap_pos z j).le)

lemma relative (z : Large R d) (hj : j ≤ 6) :
    (d:ℝ)/(R:ℝ)^481 ≤ gap R d (j+4) := by
  rw [gap,tiny,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left z.dpos.le (pow_pos z.pos _) (z.monotone (by omega))

theorem restrict (z : Large R d) (hj : j ≤ 6)
    (hg : Simple G) (hu : Carried G S) (hd : ∀ x, deg G x ≤ d)
    (hx : Expands G S (gap R d j))
    (T : Sample P V) (hb : ∀ c, (T.bag S c).card ≤ 2*tile R)
    (hp : ∀ x ∈ S, floorRate R ≤ T.density x) :
    Guard P d 2 (fun ω => Expands (induced G (T.sel S ω)) (T.sel S ω) (gap R d (j+4))) := by
  by_cases hs : S.card ≤ 1
  · exact Spread.pure_guard d (by norm_num) (fun ω =>
      empty_or_one ((card_le_card (T.sel_sub S ω)).trans hs) _ _)
  have he : Restrict.Input G S T d (gap R d j) (2*tile R) (floorRate R) 1 :=
    ⟨hg,hu,fun x => Nat.cast_le.mpr (hd x),fun x hx' => singleton (by omega) hx' hx,
      hx,fun c => by exact_mod_cast hb c,fun x hx' => ⟨hp x hx',prob_upper P _⟩⟩
  have hL : 1000 ≤ (R:ℝ)^481 := z.step (by decide) (by norm_num)
  have hD : ((R:ℝ)^481)^30 ≤ d := by rw [← pow_mul]; exact z.degree (by decide)
  have ht : time d ≤ (R:ℝ)^481 := z.clock.trans (le_self_pow₀ z.one (by decide))
  have hB : 2*(tile R : ℝ) ≤ (R:ℝ)^481 := by
    rw [tile_cast]
    exact z.scale (by norm_num) (by decide)
  exact Guard.expansion z.large hL hD le_rfl ht hB (by positivity)
    (floor_pos z) (gap_pos z j) (gap_large z hj) (relative z hj) (gain_one z j)
    (gap_small z) (by rw [mul_one]; exact gain z j) he

end Reach

end

end SpectralFactors
