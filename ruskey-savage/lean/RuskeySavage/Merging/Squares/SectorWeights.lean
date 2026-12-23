module

public import RuskeySavage.Statements.CircuitsAndSquares
public import RuskeySavage.Merging.LiftedWeights

@[expose] public section

/-!
# Weights restricted to a sector

`ToolRemoval` is stated for a weight on a whole type, with all degrees one. A sector is a set `S` of
places; `subW W S` is the weight on the subtype. `hasGap_subW` says that its gap is the gap of `restrictTo W S`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Skel

open Finset SimpleGraph RuskeySavage Combined

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The weight on the subtype. -/
def subW (W : Sym2 β → ℝ) (S : Finset β) (e : Sym2 {p // p ∈ S}) : ℝ := W (e.map Subtype.val)

lemma subW_mk (W : Sym2 β → ℝ) (S : Finset β) (p q : {p // p ∈ S}) :
    subW W S s(p, q) = W s(p.1, q.1) := rfl

/-- Sums over the subtype. -/
lemma sum_sub (S : Finset β) (f : β → ℝ) (hf : ∀ q, q ∉ S → f q = 0) :
    ∑ q : {p // p ∈ S}, f q.1 = ∑ q, f q := by
  rw [sum_coe_sort S f]
  exact sum_subset (subset_univ S) fun q _ hq => hf q hq

lemma wdeg_subW (W : Sym2 β → ℝ) (S : Finset β) (p : {p // p ∈ S}) :
    wdeg (subW W S) p = wdeg (restrictTo W S) p.1 := by
  unfold wdeg
  rw [← sum_sub S (fun q => restrictTo W S s(p.1, q)) fun q hq => by
    rw [restrictTo_mk, if_neg fun h => hq h.2]]
  exact sum_congr rfl fun q _ => by rw [subW_mk, restrictTo_mk, if_pos ⟨p.2, q.2⟩]

lemma wdeg_restrict_off (W : Sym2 β → ℝ) (S : Finset β) {p : β} (hp : p ∉ S) :
    wdeg (restrictTo W S) p = 0 :=
  sum_eq_zero fun q _ => by rw [restrictTo_mk, if_neg fun h => hp h.1]

lemma energy_subW (W : Sym2 β → ℝ) (S : Finset β) (g : β → ℝ) :
    energy (subW W S) (fun p => g p.1) = energy (restrictTo W S) g := by
  have h1 := two_mul_energy (subW W S) (fun p => g p.1)
  have h2 := two_mul_energy (restrictTo W S) g
  have h3 : ∑ p : {p // p ∈ S}, ∑ q : {p // p ∈ S}, subW W S s(p, q) * (g p.1 - g q.1) ^ 2 =
      ∑ p, ∑ q, restrictTo W S s(p, q) * (g p - g q) ^ 2 := by
    rw [← sum_sub S (fun p => ∑ q, restrictTo W S s(p, q) * (g p - g q) ^ 2) fun p hp =>
      sum_eq_zero fun q _ => by rw [restrictTo_mk, if_neg fun h => hp h.1, zero_mul]]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub S (fun q => restrictTo W S s(p.1, q) * (g p.1 - g q) ^ 2) fun q hq => by
      rw [restrictTo_mk, if_neg fun h => hq h.2, zero_mul]]
    exact sum_congr rfl fun q _ => by rw [subW_mk, restrictTo_mk, if_pos ⟨p.2, q.2⟩]
  linarith

/-- **The gap of the restriction is the gap on the subtype.** -/
theorem hasGap_subW (W : Sym2 β → ℝ) (S : Finset β) (c : ℝ) :
    HasGap (subW W S) c ↔ HasGap (restrictTo W S) c := by
  classical
  have hdeg : ∀ (g : β → ℝ) (a : ℝ), ∑ p : {p // p ∈ S}, wdeg (subW W S) p * (g p.1 - a) ^ 2 =
      ∑ p, wdeg (restrictTo W S) p * (g p - a) ^ 2 := by
    intro g a
    rw [← sum_sub S (fun p => wdeg (restrictTo W S) p * (g p - a) ^ 2) fun p hp => by
      rw [wdeg_restrict_off W S hp, zero_mul]]
    exact sum_congr rfl fun p _ => by rw [wdeg_subW]
  constructor
  · intro h g
    obtain ⟨a, ha⟩ := h fun p => g p.1
    exact ⟨a, by rwa [hdeg, energy_subW] at ha⟩
  · intro h g
    let g' : β → ℝ := fun p => if hp : p ∈ S then g ⟨p, hp⟩ else 0
    have hg : g = fun p : {p // p ∈ S} => g' p.1 := by
      funext p; simp only [g', dif_pos p.2]
    obtain ⟨a, ha⟩ := h g'
    refine ⟨a, ?_⟩
    rw [hg, hdeg, energy_subW]; exact ha

end Combined.Skel
