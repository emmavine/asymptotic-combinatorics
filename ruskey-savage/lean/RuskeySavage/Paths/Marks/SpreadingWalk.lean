module

public import RuskeySavage.Paths.Marks.Correction
public import RuskeySavage.Statements.FlowAndPaths

@[expose] public section

/-!
# The marking proposition, the walk that spreads the change of the demands

The change of the demand at `u` is spread over the horizontal neighbours of `u` in proportion to the weight.
If `u` is interior to a path, the two ends of this path are excluded (`excl`). `spr u v` is the share of `v`.
`addW` is the weight added in this way.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- `u` is interior to a path of `M ∪ F` and `v` is an end of this path. -/
def excl (M F : Finset (Sym2 (V n))) (u v : V n) : Prop :=
  deg (M ∪ F) u = 2 ∧ deg (M ∪ F) v ≤ 1 ∧ Reach (M ∪ F) u v

open Classical in
/-- Row of `u`, before normalization. -/
noncomputable def okW (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (u v : V n) :
    ℝ := if regBit o v = regBit o u ∧ ¬ excl M F u v then Y s(u, v) else 0

/-- Mass of the row of `u`. -/
noncomputable def rowS (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (u : V n) :
    ℝ := ∑ v, okW o M F Y u v

/-- Share of `v` in the change at `u`. -/
noncomputable def spr (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (u v : V n) :
    ℝ := okW o M F Y u v / rowS o M F Y u

/-- Quantity received by `v`. -/
noncomputable def recv (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ)
    (Δ : V n → ℝ) (v : V n) : ℝ := ∑ u, Δ u * spr o M F Y u v

/-- The added weight `Δ_u A_{uv} + Δ_v A_{vu}`. -/
noncomputable def addW (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ)
    (Δ : V n → ℝ) : Sym2 (V n) → ℝ :=
  Sym2.lift ⟨fun u v => Δ u * spr o M F Y u v + Δ v * spr o M F Y v u, fun _ _ => add_comm _ _⟩

lemma addW_mk (o : Option (Fin n)) (M F : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (Δ : V n → ℝ)
    (u v : V n) : addW o M F Y Δ s(u, v) = Δ u * spr o M F Y u v + Δ v * spr o M F Y v u := rfl

section Facts

variable {M F : Finset (Sym2 (V n))} {o : Option (Fin n)} {Y : Sym2 (V n) → ℝ} {a : ℝ}
  (hH : IsLinearForest (M ∪ F)) (hY : IsWeight (freeE M) Y) (hpos : ∀ v, 0 < wdeg Y v)
  (hd2 : ∀ v, wdeg Y v ≤ 2) (hq : QuotLe Y ((n : ℝ) ^ (-a))) (hsm : 12 * (n : ℝ) ^ (-a) ≤ 1)

include hY

lemma okW_nonneg (u v : V n) : 0 ≤ okW o M F Y u v := by
  unfold okW; split_ifs <;> [exact hY.nonneg _; exact le_rfl]

lemma okW_le (u v : V n) : okW o M F Y u v ≤ Y s(u, v) := by
  unfold okW; split_ifs <;> [exact le_rfl; exact hY.nonneg _]

include hH in
omit hY in
/-- At most two vertices are excluded in a row. -/
lemma card_excl_le (u : V n) [DecidablePred fun v => excl M F u v] :
    (univ.filter fun v => excl M F u v).card ≤ 2 := by
  classical
  have h1 := comp_rr_le hH.1 hH.2.1 u
  refine le_trans ?_ h1
  rw [card_eq_sum_ones]
  calc ∑ _v ∈ univ.filter (fun v => excl M F u v), 1
      ≤ ∑ v ∈ univ.filter (fun v => excl M F u v), ForestPieces.rr (M ∪ F) v := sum_le_sum fun v hv => by
        have := (mem_filter.1 hv).2.2.1
        unfold ForestPieces.rr; omega
    _ ≤ _ := sum_le_sum_of_subset fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.2.2⟩

include hH hpos hd2 hq hsm

/-- The row keeps at least half of the mass. -/
lemma rowS_low (u : V n) : wdeg Y u / 2 ≤ rowS o M F Y u := by
  classical
  set X := univ.filter fun v : V n => Y s(u, v) ≠ 0 ∧ regBit o v ≠ regBit o u with hX
  set Z := univ.filter fun v => excl M F u v with hZ
  have hXc : X.card ≤ 1 := card_le_one.2 fun x hx y hy => by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    obtain ⟨h3, h4⟩ := (mem_filter.1 hy).2
    obtain ⟨s, hs, rfl⟩ := cross_nbr (o := o) hY h1 h2
    obtain ⟨s', hs', rfl⟩ := cross_nbr (o := o) hY h3 h4
    rw [hs] at hs'; rw [Option.some.inj hs']
  have hZc : Z.card ≤ 2 := card_excl_le hH u
  have h1 : wdeg Y u ≤ rowS o M F Y u + ∑ v ∈ X ∪ Z, Y s(u, v) := by
    unfold wdeg rowS
    rw [← univ_inter (X ∪ Z), ← sum_ite_mem, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h0 := hY.nonneg s(u, v)
    unfold okW
    by_cases hv : regBit o v = regBit o u ∧ ¬ excl M F u v
    · rw [if_pos hv]; split_ifs <;> linarith
    · rw [if_neg hv]
      by_cases hv0 : Y s(u, v) = 0
      · rw [hv0]; split_ifs <;> simp
      · rw [if_pos, zero_add]
        rw [not_and_or, not_not] at hv
        rcases hv with hv | hv
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hv0, hv⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hv⟩)
  have h2 : ∑ v ∈ X ∪ Z, Y s(u, v) ≤ 3 * (2 * (n : ℝ) ^ (-a) * wdeg Y u) := by
    have h3 : ((X ∪ Z).card : ℝ) ≤ 3 := by
      have := card_union_le X Z
      exact_mod_cast (by omega : (X ∪ Z).card ≤ 3)
    calc _ ≤ ∑ _v ∈ X ∪ Z, 2 * (n : ℝ) ^ (-a) * wdeg Y u :=
          sum_le_sum fun v _ => quot_two hY hd2 hq u v
      _ = (X ∪ Z).card * (2 * (n : ℝ) ^ (-a) * wdeg Y u) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by have := hpos u; positivity)
  have h4 := mul_le_mul_of_nonneg_right hsm (hpos u).le
  linarith

lemma rowS_pos (u : V n) : 0 < rowS o M F Y u := by
  have := rowS_low (o := o) hH hY hpos hd2 hq hsm u
  linarith [hpos u]

lemma spr_nonneg (u v : V n) : 0 ≤ spr o M F Y u v :=
  div_nonneg (okW_nonneg hY u v) (rowS_pos hH hY hpos hd2 hq hsm u).le

lemma sum_spr (u : V n) : ∑ v, spr o M F Y u v = 1 := by
  unfold spr; rw [← sum_div]
  exact div_self (rowS_pos hH hY hpos hd2 hq hsm u).ne'

lemma spr_le (u v : V n) : spr o M F Y u v ≤ 2 * Y s(u, v) / wdeg Y u := by
  have h1 := rowS_low (o := o) hH hY hpos hd2 hq hsm u
  have h2 := rowS_pos (o := o) hH hY hpos hd2 hq hsm u
  have h3 := okW_le (o := o) (F := F) hY u v
  have h4 := hY.nonneg s(u, v)
  unfold spr
  rw [div_le_div_iff₀ h2 (hpos u)]
  calc okW o M F Y u v * wdeg Y u ≤ Y s(u, v) * wdeg Y u :=
        mul_le_mul_of_nonneg_right h3 (hpos u).le
    _ = 2 * Y s(u, v) * (wdeg Y u / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

lemma spr_le' (u v : V n) : spr o M F Y u v ≤ 2 * (n : ℝ) ^ (-a) * wdeg Y v := by
  refine (spr_le hH hY hpos hd2 hq hsm u v).trans ?_
  rw [div_le_iff₀ (hpos u)]
  linarith [hq u v]

omit hH hpos hd2 hq hsm in
lemma spr_ne {u v : V n} (h : spr o M F Y u v ≠ 0) :
    Y s(u, v) ≠ 0 ∧ regBit o v = regBit o u ∧ ¬ excl M F u v := by
  unfold spr okW at h
  split_ifs at h with h1
  · exact ⟨fun h0 => h (by rw [h0, zero_div]), h1⟩
  · exact absurd (zero_div _) h

omit hH hpos hd2 hq hsm in
lemma addW_off (Δ : V n → ℝ) : ∀ e ∉ freeE M, addW o M F Y Δ e = 0 := fun e he => by
  induction e using Sym2.ind with
  | h u v =>
    have h1 : spr o M F Y u v = 0 := by
      by_contra hne; exact (spr_ne hY hne).1 (hY.off _ he)
    have h2 : spr o M F Y v u = 0 := by
      by_contra hne; exact (spr_ne hY hne).1 (hY.off _ (by rwa [Sym2.eq_swap]))
    rw [addW_mk, h1, h2]; ring

lemma wdeg_addW (Δ : V n → ℝ) (v : V n) :
    wdeg (addW o M F Y Δ) v = Δ v + recv o M F Y Δ v := by
  unfold wdeg recv
  simp only [addW_mk]
  rw [sum_add_distrib, ← mul_sum, sum_spr hH hY hpos hd2 hq hsm, mul_one]

/-- Balance of the quantities received in a region, or on the whole cube. -/
lemma sum_recv (Δ : V n → ℝ) (U : Finset (V n))
    (hU : ∀ u v, regBit o u = regBit o v → (u ∈ U ↔ v ∈ U)) :
    ∑ v ∈ U, sgn v * recv o M F Y Δ v = -∑ v ∈ U, sgn v * Δ v := by
  have hσE : ∀ u v, s(u, v) ∈ freeE M → sgn u = -sgn v := fun u v he => sgn_adj (freeE_adj he)
  have h1 := sum_signed_inner (addW_off (o := o) (F := F) hY Δ) hσE U
  have h2 : ∀ v ∈ U, sgn v * ∑ u ∈ U, addW o M F Y Δ s(v, u) =
      sgn v * Δ v + sgn v * recv o M F Y Δ v := fun v hv => by
    have h3 : ∑ u ∈ U, addW o M F Y Δ s(v, u) = wdeg (addW o M F Y Δ) v := by
      refine sum_subset (subset_univ _) fun u _ hu => ?_
      have h1 : spr o M F Y v u = 0 := by
        by_contra hne; exact hu ((hU _ _ (spr_ne hY hne).2.1).2 hv)
      have h2 : spr o M F Y u v = 0 := by
        by_contra hne; exact hu ((hU _ _ (spr_ne hY hne).2.1).1 hv)
      rw [addW_mk, h1, h2]; ring
    rw [h3, wdeg_addW hH hY hpos hd2 hq hsm]; ring
  rw [sum_congr rfl h2, sum_add_distrib] at h1
  linarith

end Facts

end Combined.Proofs.Mk
