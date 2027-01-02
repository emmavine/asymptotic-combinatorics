module

public import Duplex.Lattice.Norm
public import Duplex.Dense.Carry

@[expose] public section

/-!
# A linear section of the quotient by the additive functions

A `Frame` contains a dense domain `D` with its letters `act`, a larger domain `C` with the supplementary letters `sup`, and a
probability `μ v` on the cells `own v` of each supplementary letter `v`, those whose two other letters are in `act`.
The linear map `sect` projects on `D`, subtracts the same potentials on `C`, then subtracts at each supplementary letter the
remaining mean. It vanishes on the additive functions, and its norms are controlled.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense

noncomputable section

variable {n : ℕ}

structure Frame (n : ℕ) where
  L : Square n
  act : Finset (Letter n)
  sup : Finset (Letter n)
  D : Finset (Cell n)
  C : Finset (Cell n)
  μ : Letter n → Cell n → ℝ

namespace Frame

/-- The cells of the supplementary letter `v` whose two other letters are in `act`. -/
def own (F : Frame n) (v : Letter n) : Finset (Cell n) :=
  {e ∈ F.C | v ∈ latin F.L e ∧ ∀ w ∈ latin F.L e, w ≠ v → w ∈ F.act}

theorem mem_own {F : Frame n} {v : Letter n} {e : Cell n} :
    e ∈ F.own v ↔ e ∈ F.C ∧ v ∈ latin F.L e ∧ ∀ w ∈ latin F.L e, w ≠ v → w ∈ F.act := mem_filter

/-- The hypotheses: a dense domain, and atoms at most `κ / n` for the probabilities. -/
structure Valid (F : Frame n) (ρ : Cell n → ℝ) (g κ : ℝ) : Prop where
  dense : Duplex.Dense F.L F.act F.D ρ g
  disj : Disjoint F.act F.sup
  sub : F.D ⊆ F.C
  letters : ∀ e ∈ F.C, latin F.L e ⊆ F.act ∪ F.sup
  nonneg : ∀ v ∈ F.sup, ∀ e ∈ F.own v, 0 ≤ F.μ v e
  mass : ∀ v ∈ F.sup, ∑ e ∈ F.own v, F.μ v e = 1
  atom : ∀ v ∈ F.sup, ∀ e ∈ F.own v, F.μ v e ≤ κ / n

variable (F : Frame n)

/-- The means at the supplementary letters. -/
def mean : (Cell n → ℝ) →ₗ[ℝ] (Letter n → ℝ) where
  toFun z v := if v ∈ F.sup then ∑ e ∈ F.own v, F.μ v e * z e else 0
  map_add' z w := by
    ext v
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    split_ifs <;> simp
  map_smul' c z := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp

/-- What remains after the subtraction of the potentials of the dense domain. -/
def rest : (Cell n → ℝ) →ₗ[ℝ] (Cell n → ℝ) := LinearMap.id - add F.L ∘ₗ pot F.L F.act F.D

/-- All the potentials. -/
def spot : (Cell n → ℝ) →ₗ[ℝ] (Letter n → ℝ) := pot F.L F.act F.D + F.mean ∘ₗ F.rest

/-- The section. -/
def sect : (Cell n → ℝ) →ₗ[ℝ] (Cell n → ℝ) where
  toFun z e := if e ∈ F.C then z e - add F.L (F.spot z) e else 0
  map_add' z w := by
    ext e
    simp only [map_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c z := by
    ext e
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

variable {F}
variable {ρ : Cell n → ℝ} {g κ : ℝ} {z w : Cell n → ℝ} {v : Letter n} {e : Cell n}

theorem rest_apply (z : Cell n → ℝ) (e : Cell n) : F.rest z e = z e - add F.L (pot F.L F.act F.D z) e := rfl

theorem spot_apply (z : Cell n → ℝ) (v : Letter n) :
    F.spot z v = pot F.L F.act F.D z v + if v ∈ F.sup then ∑ e ∈ F.own v, F.μ v e * F.rest z e else 0 := rfl

theorem sect_of_mem (he : e ∈ F.C) (z : Cell n → ℝ) : F.sect z e = z e - add F.L (F.spot z) e := if_pos he

theorem sect_of_notMem (he : e ∉ F.C) (z : Cell n → ℝ) : F.sect z e = 0 := if_neg he

/-- The difference of a function and its section is additive on the domain. -/
theorem eq_sect_add (he : e ∈ F.C) (z : Cell n → ℝ) : z e = F.sect z e + add F.L (F.spot z) e := by
  rw [sect_of_mem he, sub_add_cancel]

/-- The section does not change the class. -/
theorem qnorm_sect (z : Cell n → ℝ) : qnorm F.L F.C (F.sect z) = qnorm F.L F.C z :=
  (qnorm_congr fun _ he => eq_sect_add he z).symm

namespace Valid

variable (h : F.Valid ρ g κ)
include h

theorem notMem_act (hv : v ∈ F.sup) : v ∉ F.act := fun ha => disjoint_left.mp h.disj ha hv

theorem spot_act (hv : v ∈ F.act) (z : Cell n → ℝ) : F.spot z v = pot F.L F.act F.D z v := by
  rw [spot_apply, if_neg (disjoint_left.mp h.disj hv), add_zero]

theorem spot_sup (hv : v ∈ F.sup) (z : Cell n → ℝ) : F.spot z v = ∑ e ∈ F.own v, F.μ v e * F.rest z e := by
  rw [spot_apply, if_pos hv, h.dense.pot_off z (h.notMem_act hv), zero_add]

theorem spot_off (hv : v ∉ F.act ∪ F.sup) (z : Cell n → ℝ) : F.spot z v = 0 := by
  rw [mem_union, not_or] at hv
  rw [spot_apply, if_neg hv.2, add_zero, h.dense.pot_off z hv.1]

theorem own_nonempty (hv : v ∈ F.sup) : (F.own v).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h0
  have := h.mass v hv
  rw [h0, sum_empty] at this
  exact zero_ne_one this

/-- The larger domain satisfies the hypotheses on supplementary letters. -/
theorem reach : Extends F.L F.act F.D (F.act ∪ F.sup) F.C :=
  h.dense.extend h.sub subset_union_left h.letters fun v hv hn => by
    obtain ⟨e, he⟩ := h.own_nonempty ((mem_union.mp hv).resolve_left hn)
    obtain ⟨h1, h2, h3⟩ := mem_own.mp he
    exact ⟨e, h1, h2, h3⟩

/-- On the dense domain the section is the projection. -/
theorem sect_eq_proj (he : e ∈ F.D) (z : Cell n → ℝ) : F.sect z e = proj F.L F.act F.D z e := by
  rw [sect_of_mem (h.sub he), proj_of_mem he]
  congr 1
  exact sum_congr rfl fun v hv => h.spot_act (h.dense.inside e he hv) z

/-- The section depends only on the values on the domain. -/
theorem sect_congr (hz : ∀ e ∈ F.C, z e = w e) : F.sect z = F.sect w := by
  have h1 : pot F.L F.act F.D z = pot F.L F.act F.D w := h.dense.pot_congr fun e he => hz e (h.sub he)
  have h2 : F.spot z = F.spot w := by
    ext v
    rw [spot_apply, spot_apply, h1]
    congr 1
    refine if_congr Iff.rfl (sum_congr rfl fun e he => ?_) rfl
    rw [rest_apply, rest_apply, h1, hz e (mem_own.mp he).1]
  ext e
  by_cases he : e ∈ F.C
  · rw [sect_of_mem he, sect_of_mem he, h2, hz e he]
  · rw [sect_of_notMem he, sect_of_notMem he]

/-- **The section vanishes on the additive functions.** -/
theorem sect_cell (b : Letter n → ℝ) : F.sect (add F.L b) = 0 := by
  have h0 := h.dense.proj_cell b
  obtain ⟨γ, h1, h2⟩ := h.dense.kernel (b := b - pot F.L F.act F.D (add F.L b)) fun e he => by
    have h3 := congrFun h0 e
    rw [proj_of_mem he] at h3
    rw [cell_sub]
    exact h3
  let c (v : Letter n) : ℝ := (b - pot F.L F.act F.D (add F.L b)) v - γ v.1
  have h4 : ∀ e, F.rest (add F.L b) e = cellSum (latin F.L) c e := fun e => by
    rw [cell_sub_gauge h1, cell_sub]
    rfl
  have h5 : ∀ v ∈ F.act, c v = 0 := fun v hv => by simp only [c]; rw [h2 v hv, sub_self]
  have h6 : ∀ v ∈ F.sup, F.spot (add F.L b) v = c v := fun v hv => by
    rw [h.spot_sup hv, sum_congr rfl fun e he => ?_, ← sum_mul, h.mass v hv, one_mul]
    obtain ⟨-, h7, h8⟩ := mem_own.mp he
    rw [h4, cellSum, sum_eq_single v (fun w hw hne => h5 w (h8 w hw hne)) fun hn => (hn h7).elim]
  ext e
  by_cases he : e ∈ F.C
  swap
  · rw [sect_of_notMem he, Pi.zero_apply]
  have h7 : cellSum (latin F.L) (F.spot (add F.L b) - pot F.L F.act F.D (add F.L b)) e = cellSum (latin F.L) c e := by
    refine sum_congr rfl fun v hv => ?_
    rw [Pi.sub_apply]
    rcases mem_union.mp (h.letters e he hv) with h8 | h8
    · rw [h.spot_act h8, sub_self, h5 v h8]
    · rw [h6 v h8, h.dense.pot_off _ (h.notMem_act h8), sub_zero]
  rw [cell_sub, ← h4, rest_apply, add_apply (pot F.L F.act F.D (add F.L b))] at h7
  rw [sect_of_mem he, Pi.zero_apply, add_apply (F.spot _)]
  linarith

theorem sect_of_additive {b : Letter n → ℝ} (hz : ∀ e ∈ F.C, z e = add F.L b e) : F.sect z = 0 := by
  rw [h.sect_congr hz, h.sect_cell]

/-- Functions in the same class have the same section. -/
theorem sect_eq_of_add {b : Letter n → ℝ} (hz : ∀ e ∈ F.C, z e = w e + add F.L b e) : F.sect z = F.sect w := by
  rw [h.sect_congr (w := w + add F.L b) hz, map_add, h.sect_cell, add_zero]

theorem sect_sect (z : Cell n → ℝ) : F.sect (F.sect z) = F.sect z :=
  (h.sect_eq_of_add fun _ he => eq_sect_add he z).symm

/-- The section is zero exactly for the functions of norm zero. -/
theorem sect_eq_zero : F.sect z = 0 ↔ qnorm F.L F.C z = 0 := by
  refine ⟨fun h0 => by rw [← qnorm_sect, h0, map_zero], fun h0 => ?_⟩
  obtain ⟨b, hb⟩ := qnorm_eq_zero.mp h0
  exact h.sect_of_additive hb

theorem spot_own (hv : v ∈ F.sup) (he : e ∈ F.own v) (z : Cell n → ℝ) :
    add F.L (F.spot z) e = add F.L (pot F.L F.act F.D z) e + F.spot z v := by
  obtain ⟨-, h1, h2⟩ := mem_own.mp he
  rw [add_apply, add_apply, cell_split _ h1, cell_split (pot F.L F.act F.D z) h1,
    h.dense.pot_off z (h.notMem_act hv), zero_add, add_comm]
  congr 1
  exact sum_congr rfl fun w hw => h.spot_act (h2 w (mem_of_mem_erase hw) (ne_of_mem_erase hw)) z

/-- The section has mean zero at each supplementary letter. -/
theorem sect_mean (hv : v ∈ F.sup) (z : Cell n → ℝ) : ∑ e ∈ F.own v, F.μ v e * F.sect z e = 0 := by
  have h1 : ∀ e ∈ F.own v, F.μ v e * F.sect z e = F.μ v e * F.rest z e - F.μ v e * F.spot z v := fun e he => by
    rw [sect_of_mem (mem_own.mp he).1, h.spot_own hv he, rest_apply]
    ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← sum_mul, h.mass v hv, one_mul, h.spot_sup hv, sub_self]

/-! ## Bounds -/

theorem rest_sup {M : ℝ} (hM : 0 ≤ M) (hz : ∀ e ∈ F.C, |z e| ≤ M) (he : e ∈ F.C) : |F.rest z e| ≤ boundP g * M := by
  rw [rest_apply, add_apply, boundP]
  have h1 := abs_cell_le (L := F.L) (h.dense.pot_sup hM fun e he => hz e (h.sub he)) e
  linarith [hz e he, abs_sub (z e) (cellSum (latin F.L) (pot F.L F.act F.D z) e)]

/-- The potentials are at most a constant times the maximum. -/
theorem spot_le {M : ℝ} (hM : 0 ≤ M) (hz : ∀ e ∈ F.C, |z e| ≤ M) (v : Letter n) : |F.spot z v| ≤ boundP g * M := by
  have h0 := h.dense.boundP_pos
  by_cases h1 : v ∈ F.sup
  · rw [h.spot_sup h1]
    calc _ ≤ ∑ e ∈ F.own v, F.μ v e * (boundP g * M) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => by
          rw [abs_mul, abs_of_nonneg (h.nonneg v h1 e he)]
          exact mul_le_mul_of_nonneg_left (h.rest_sup hM hz (mem_own.mp he).1) (h.nonneg v h1 e he))
      _ = _ := by rw [← sum_mul, h.mass v h1, one_mul]
  by_cases h2 : v ∈ F.act
  · rw [h.spot_act h2]
    refine (h.dense.pot_sup hM (fun e he => hz e (h.sub he)) v).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [boundP]
    linarith [h.dense.bound_pos]
  · rw [h.spot_off (by simp [h1, h2]), abs_zero]
    positivity

/-- **The section in maximum norm.** -/
theorem sect_sup {M : ℝ} (hM : 0 ≤ M) (hz : ∀ e ∈ F.C, |z e| ≤ M) (e : Cell n) : |F.sect z e| ≤ 4 * boundP g * M := by
  by_cases he : e ∈ F.C
  · have h1 := abs_cell_le (L := F.L) (b := F.spot z - pot F.L F.act F.D z) (M := boundP g * M) (fun v => by
      rw [Pi.sub_apply]
      by_cases hv : v ∈ F.sup
      · rw [h.dense.pot_off z (h.notMem_act hv), sub_zero]
        exact h.spot_le hM hz v
      · have := h.dense.boundP_pos
        rw [spot_apply, if_neg hv, add_zero, sub_self, abs_zero]
        positivity) e
    have h2 : F.sect z e = F.rest z e - cellSum (latin F.L) (F.spot z - pot F.L F.act F.D z) e := by
      rw [cell_sub, sect_of_mem he, rest_apply, add_apply, add_apply]
      ring
    rw [h2]
    linarith [abs_sub (F.rest z e) (cellSum (latin F.L) (F.spot z - pot F.L F.act F.D z) e), h.rest_sup hM hz he]
  · have := h.dense.boundP_pos
    rw [sect_of_notMem he, abs_zero]
    positivity

theorem norm₁_rest (z : Cell n → ℝ) : norm₁ F.C (F.rest z) ≤ boundP g * norm₁ F.C z := by
  have hn := h.dense.npos
  have h1 : norm₁ F.C (add F.L (pot F.L F.act F.D z)) ≤ 3 * bound g * norm₁ F.C z := by
    refine (sum_cell_le h.dense.square F.C _).trans ?_
    calc _ ≤ n * (3 * bound g / n * norm₁ F.C z) := by
          refine mul_le_mul_of_nonneg_left ((h.dense.pot_one z).trans ?_) hn.le
          have := h.dense.bound_pos
          exact mul_le_mul_of_nonneg_left (norm₁_mono h.sub z) (by positivity)
      _ = _ := by field_simp
  have h2 := norm₁_add F.C z (-add F.L (pot F.L F.act F.D z))
  have h3 : norm₁ F.C (-add F.L (pot F.L F.act F.D z)) = norm₁ F.C (add F.L (pot F.L F.act F.D z)) := by simp [norm₁]
  rw [h3, ← sub_eq_add_neg] at h2
  rw [boundP, add_mul, one_mul]
  exact h2.trans (by linarith)

/-- A cell belongs to one supplementary letter at most. -/
theorem own_unique {v' : Letter n} (hv : v ∈ F.sup) (hv' : v' ∈ F.sup) (he : e ∈ F.own v) (he' : e ∈ F.own v') : v = v' := by
  by_contra hne
  exact h.notMem_act hv ((mem_own.mp he').2.2 v (mem_own.mp he).2.1 hne)

/-- The total of the means. -/
theorem sum_mean (hκ : 0 ≤ κ) (z : Cell n → ℝ) : ∑ v ∈ F.sup, |F.spot z v| ≤ κ / n * (boundP g * norm₁ F.C z) := by
  have hκ' : 0 ≤ κ / n := div_nonneg hκ (Nat.cast_nonneg _)
  calc _ ≤ ∑ v ∈ F.sup, ∑ e ∈ F.own v, κ / n * |F.rest z e| := sum_le_sum fun v hv => by
        rw [h.spot_sup hv]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
        rw [abs_mul, abs_of_nonneg (h.nonneg v hv e he)]
        exact mul_le_mul_of_nonneg_right (h.atom v hv e he) (abs_nonneg _)
    _ = κ / n * ∑ e ∈ F.sup.biUnion F.own, |F.rest z e| := by
        rw [sum_biUnion fun v hv v' hv' hne => disjoint_left.mpr fun e he he' => hne (h.own_unique hv hv' he he'), mul_sum]
        exact sum_congr rfl fun v _ => by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
        (biUnion_subset.mpr fun v _ e he => (mem_own.mp he).1) fun _ _ _ => abs_nonneg _).trans (h.norm₁_rest z)) hκ'

/-- **The section in norm one**, against the distance to the additive functions. -/
theorem sect_one (hκ : 0 ≤ κ) (z : Cell n → ℝ) : norm₁ F.C (F.sect z) ≤ boundP g * (1 + κ) * qnorm F.L F.C z := by
  have hn := h.dense.npos
  have key (z : Cell n → ℝ) : norm₁ F.C (F.sect z) ≤ boundP g * (1 + κ) * norm₁ F.C z := by
    let m : Letter n → ℝ := F.spot z - pot F.L F.act F.D z
    have h1 : ∑ v, |m v| = ∑ v ∈ F.sup, |F.spot z v| := by
      rw [← sum_subset (subset_univ F.sup) fun v _ hv => by simp [m, spot_apply, hv]]
      exact sum_congr rfl fun v hv => by simp only [m]; rw [Pi.sub_apply, h.dense.pot_off z (h.notMem_act hv), sub_zero]
    have h2 := sum_cell_le h.dense.square F.C m
    have h3 : norm₁ F.C (F.sect z) ≤ norm₁ F.C (F.rest z) + ∑ e ∈ F.C, |cellSum (latin F.L) m e| := by
      rw [norm₁, norm₁, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have h4 : F.sect z e = F.rest z e - cellSum (latin F.L) m e := by
        rw [cell_sub, sect_of_mem he, rest_apply, add_apply, add_apply]
        ring
      rw [h4]
      exact abs_sub _ _
    have h5 : n * ∑ v, |m v| ≤ κ * (boundP g * norm₁ F.C z) := by
      rw [h1]
      refine (mul_le_mul_of_nonneg_left (h.sum_mean hκ z) hn.le).trans_eq ?_
      field_simp
    linarith [h.norm₁_rest z]
  have h6 := key (z - add F.L (opt F.L F.C z))
  rwa [map_sub, h.sect_cell, sub_zero, ← qnorm_eq] at h6

end Valid

end Frame

end

end Duplex.Lattice
