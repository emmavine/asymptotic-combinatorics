module

public import Duplex.Lattice.Section
public import Duplex.Dense.Bridges

@[expose] public section

/-!
# Lifts of phases on the larger domain

A phase corrected by the potentials of a lift has the section of this lift as a new lift. Small lifts whose sections are
different belong to phases far from each other, hence a lift has norm zero or norm at least a fixed bound, and the number of
integer combinations with small lifts is controlled, together with the group of exact phases.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense

noncomputable section

variable {n : ℕ}

/-- `z` has the values of `θ` on the cells of `C`, modulo one. -/
def IsLift (L : Square n) (C : Finset (Cell n)) (θ : Phase n) (z : Cell n → ℝ) : Prop :=
  ∀ e ∈ C, (z e : UnitAddCircle) = cellSum (latin L) θ e

namespace IsLift

variable {L : Square n} {C C' : Finset (Cell n)} {θ ψ : Phase n} {z w : Cell n → ℝ}

theorem mono (h : IsLift L C θ z) (hC : C' ⊆ C) : IsLift L C' θ z := fun e he => h e (hC he)

theorem zero : IsLift L C 0 0 := fun e _ => by simp [cellSum]

theorem add (h : IsLift L C θ z) (h' : IsLift L C ψ w) : IsLift L C (θ + ψ) (z + w) := fun e he => by
  rw [Pi.add_apply, AddCircle.coe_add, h e he, h' e he, cell_add]

theorem sub (h : IsLift L C θ z) (h' : IsLift L C ψ w) : IsLift L C (θ - ψ) (z - w) := fun e he => by
  rw [Pi.sub_apply, AddCircle.coe_sub, h e he, h' e he, cell_sub]

theorem zsmul (h : IsLift L C θ z) (k : ℤ) : IsLift L C (k • θ) ((k : ℝ) • z) := fun e he => by
  have h1 : ((k : ℝ) * z e : ℝ) = k • z e := (zsmul_eq_mul _ _).symm
  rw [Pi.smul_apply, smul_eq_mul, h1, AddCircle.coe_zsmul, h e he]
  simp only [cellSum, Pi.smul_apply, smul_sum]

theorem sum {ι : Type} (s : Finset ι) {θ : ι → Phase n} {z : ι → Cell n → ℝ} (h : ∀ i ∈ s, IsLift L C (θ i) (z i)) :
    IsLift L C (∑ i ∈ s, θ i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem comb {ι : Type} (s : Finset ι) {θ : ι → Phase n} {z : ι → Cell n → ℝ} (h : ∀ i ∈ s, IsLift L C (θ i) (z i))
    (a : ι → ℤ) : IsLift L C (∑ i ∈ s, a i • θ i) (∑ i ∈ s, (a i : ℝ) • z i) :=
  sum s fun i hi => (h i hi).zsmul (a i)

/-- Real potentials change the phase and the lift. -/
theorem shift (h : IsLift L C θ z) (b : Letter n → ℝ) :
    IsLift L C (fun v => θ v - (b v : UnitAddCircle)) (z - Lattice.add L b) := fun e he => by
  rw [Pi.sub_apply, AddCircle.coe_sub, h e he, add_apply, coe_cell]
  exact (cell_sub θ (fun v => (b v : UnitAddCircle)) e).symm

theorem small (h : IsLift L C θ z) {r : ℝ} (hr : ∀ e ∈ C, |z e| ≤ r) : Lift L C r θ z := ⟨h, hr⟩

theorem of_lift {r : ℝ} (h : Lift L C r θ z) : IsLift L C θ z := h.eq

theorem cost_le (h : IsLift L C θ z) : cost L C θ ≤ norm₁ C z :=
  sum_le_sum fun e he => by rw [← h e he]; exact norm_coe_le _

end IsLift

namespace Frame

variable {F : Frame n} {ρ : Cell n → ℝ} {g κ δ : ℝ} {θ ψ : Phase n} {z w : Cell n → ℝ} {v : Letter n}

/-- The phase corrected by the potentials of a lift, zero at the letters without cells. -/
def corr (F : Frame n) (θ : Phase n) (z : Cell n → ℝ) : Phase n :=
  fun v => if v ∈ F.act ∪ F.sup then θ v - (F.spot z v : UnitAddCircle) else 0

theorem corr_off (hv : v ∉ F.act ∪ F.sup) (θ : Phase n) (z : Cell n → ℝ) : F.corr θ z v = 0 := if_neg hv

theorem corr_sub (θ ψ : Phase n) (z w : Cell n → ℝ) : F.corr (θ - ψ) (z - w) = F.corr θ z - F.corr ψ w := by
  ext v
  simp only [corr, Pi.sub_apply, map_sub, AddCircle.coe_sub]
  split_ifs
  · abel
  · simp

theorem corr_zsmul (k : ℤ) (θ : Phase n) (z : Cell n → ℝ) : F.corr (k • θ) ((k : ℝ) • z) = k • F.corr θ z := by
  ext v
  have h1 : ((k : ℝ) * F.spot z v : ℝ) = k • F.spot z v := (zsmul_eq_mul _ _).symm
  simp only [corr, Pi.smul_apply, map_smul, smul_eq_mul]
  split_ifs
  · rw [h1, AddCircle.coe_zsmul, smul_sub]
  · simp

theorem corr_sum {ι : Type} (s : Finset ι) (θ : ι → Phase n) (z : ι → Cell n → ℝ) :
    F.corr (∑ i ∈ s, θ i) (∑ i ∈ s, z i) = ∑ i ∈ s, F.corr (θ i) (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v
    simp [corr]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, ← ih]
    ext v
    simp only [corr, Pi.add_apply, map_add, AddCircle.coe_add]
    split_ifs
    · abel
    · simp

/-- The correction is linear for integer combinations. -/
theorem corr_comb {ι : Type} (s : Finset ι) (θ : ι → Phase n) (z : ι → Cell n → ℝ) (a : ι → ℤ) :
    F.corr (∑ i ∈ s, a i • θ i) (∑ i ∈ s, (a i : ℝ) • z i) = ∑ i ∈ s, a i • F.corr (θ i) (z i) := by
  rw [corr_sum]
  exact sum_congr rfl fun i _ => corr_zsmul _ _ _

namespace Valid

variable (h : F.Valid ρ g κ)
include h

/-- **The corrected phase has the section as a lift.** -/
theorem corr_lift (hz : IsLift F.L F.C θ z) : IsLift F.L F.C (F.corr θ z) (F.sect z) := fun e he => by
  have h1 := hz.shift (F.spot z) e he
  rw [sect_of_mem he]
  refine h1.trans (sum_congr rfl fun v hv => ?_)
  rw [corr, if_pos (h.letters e he hv)]

/-- The correction is small. -/
theorem corr_near {r : ℝ} (hr : 0 ≤ r) (hz : ∀ e ∈ F.C, |z e| ≤ r) (hv : v ∈ F.act ∪ F.sup) (θ : Phase n) :
    ‖F.corr θ z v - θ v‖ ≤ boundP g * r := by
  rw [corr, if_pos hv, sub_sub_cancel_left, norm_neg]
  exact (norm_coe_le _).trans (h.spot_le hr hz v)

/-- If the section is zero, the corrected phase is exact. -/
theorem corr_exact (hz : IsLift F.L F.C θ z) (h0 : F.sect z = 0) : ∀ e ∈ F.C, cellSum (latin F.L) (F.corr θ z) e = 0 :=
  fun e he => by rw [← h.corr_lift hz e he, h0]; simp

/-- If the section of a lift is an integer combination of sections, then the corrected phase is the same combination of the
corrected phases, up to an exact phase. -/
theorem corr_comb_exact {ι : Type} (s : Finset ι) {θ' : ι → Phase n} {z' : ι → Cell n → ℝ} (hz : IsLift F.L F.C θ z)
    (hz' : ∀ i ∈ s, IsLift F.L F.C (θ' i) (z' i)) (a : ι → ℤ) (h0 : F.sect z = ∑ i ∈ s, (a i : ℝ) • F.sect (z' i)) :
    ∀ e ∈ F.C, cellSum (latin F.L) (F.corr θ z - ∑ i ∈ s, a i • F.corr (θ' i) (z' i)) e = 0 := by
  rw [← corr_comb, ← corr_sub]
  refine h.corr_exact (hz.sub (IsLift.comb s hz' a)) ?_
  rw [map_sub, map_sum, h0, sub_eq_zero]
  exact sum_congr rfl fun i _ => (map_smul _ _ _).symm

/-- **Small lifts with different sections belong to phases far from each other.** -/
theorem far_of_sect_ne (hz : Lift F.L F.C (1 / 100) θ z) (hw : Lift F.L F.C (1 / 100) ψ w) (h0 : F.sect z ≠ F.sect w) :
    ¬ Near (θ - ψ) := fun hn => h0 (by
  obtain ⟨b, -, -, -, -, h1⟩ := h.reach.no_carry hz hw hn
  exact h.sect_eq_of_add (b := b) fun e he => by rw [add_apply, ← h1 e he]; ring)

theorem far_zero (hz : Lift F.L F.C (1 / 100) θ z) (h0 : F.sect z ≠ 0) : ¬ Near θ := by
  have h1 := h.far_of_sect_ne hz (ψ := 0) (w := 0) ((IsLift.zero).small fun e _ => by simp) (by rwa [map_zero])
  rwa [sub_zero] at h1

/-- **Lower bound for the norms of lifts.** A lift of norm at most `r` has norm zero. -/
theorem norm_min {hot : Finset (Letter n)} (hh : Hot F.L hot F.C δ) {J : ℕ} (hJ : 0 < J)
    (hδ : (10 ^ 13 * J * δ) ^ J * n ≤ 1) {r : ℝ} {K : ℕ} (hK : 8 * 12 ^ J * (n : ℝ) ≤ K) (h1 : K * r ≤ 1 / 100)
    (h2 : K * r ≤ δ * n ^ 2) (hz : IsLift F.L F.C θ z) (hr : qnorm F.L F.C z ≤ r) : qnorm F.L F.C z = 0 := by
  by_contra h0
  have hr0 : 0 ≤ r := (apply_nonneg _ _).trans hr
  let y := z - add F.L (opt F.L F.C z)
  have hy : norm₁ F.C y ≤ r := hr
  let ψ : Phase n := fun v => θ v - (opt F.L F.C z v : UnitAddCircle)
  have hl (k : Fin (K + 1)) : IsLift F.L F.C ((k : ℤ) • ψ) (((k : ℤ) : ℝ) • y) := (hz.shift _).zsmul k
  have hk (k : Fin (K + 1)) : norm₁ F.C (((k : ℤ) : ℝ) • y) ≤ K * r := by
    rw [norm₁_smul]
    refine mul_le_mul ?_ hy (norm₁_nonneg _ _) (Nat.cast_nonneg _)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.lt_succ_iff.mp k.2
  have hs (k : Fin (K + 1)) : Lift F.L F.C (1 / 100) ((k : ℤ) • ψ) (((k : ℤ) : ℝ) • y) :=
    (hl k).small fun e he => (abs_le_norm₁ he).trans ((hk k).trans h1)
  have h3 := hh.card_le_family (fun k : Fin (K + 1) => (k : ℤ) • ψ)
    (fun k => (hl k).cost_le.trans ((hk k).trans h2)) (fun a b hab => h.far_of_sect_ne (hs a) (hs b) fun he => h0 ?_) hJ hδ
  · rw [Fintype.card_fin] at h3
    push_cast at h3
    linarith
  · have h4 : F.sect y = F.sect z := by rw [map_sub, h.sect_cell, sub_zero]
    rw [map_smul, map_smul, h4, ← sub_eq_zero, ← sub_smul] at he
    rcases smul_eq_zero.mp he with h5 | h5
    · rw [sub_eq_zero] at h5
      exact (hab (Fin.ext (by exact_mod_cast h5))).elim
    · exact h.sect_eq_zero.mp h5

/-- **Number of integer combinations with small lifts**, times the number of exact phases. -/
theorem box_count {hot : Finset (Letter n)} (hh : Hot F.L hot F.C δ) {J : ℕ} (hJ : 0 < J)
    (hδ : (10 ^ 13 * J * δ) ^ J * n ≤ 1) {p q : Letter n} (hp : p ∈ F.act ∪ F.sup) (hq : q ∈ F.act ∪ F.sup) (hpq : p.1 ≠ q.1)
    {ι : Type} [Fintype ι] {θ : ι → Phase n} {z : ι → Cell n → ℝ} (hz : ∀ i, IsLift F.L F.C (θ i) (z i))
    (hli : LinearIndependent ℝ fun i => F.sect (z i)) {M : ι → ℝ} (hM : ∀ i, ∀ e ∈ F.C, |z i e| ≤ M i) (N : ι → ℕ)
    (h1 : ∑ i, N i * M i ≤ 1 / 100) (h2 : ∑ i, N i * M i ≤ δ) (hM0 : ∀ i, 0 ≤ M i) :
    (Nat.card (exactGroup F.L (F.act ∪ F.sup) F.C p q) : ℝ) * ∏ i, (N i : ℝ) ≤ 8 * 12 ^ J * n := by
  classical
  obtain ⟨hfin, -⟩ := exactGroup_card h.dense h.reach hh hp hq hpq hJ hδ
  have := Fintype.ofFinite (exactGroup F.L (F.act ∪ F.sup) F.C p q)
  let I := exactGroup F.L (F.act ∪ F.sup) F.C p q × ∀ i, Fin (N i)
  let Z (a : I) : Cell n → ℝ := ∑ i, (((a.2 i : ℕ) : ℤ) : ℝ) • z i
  let Θ (a : I) : Phase n := a.1.1 + ∑ i, ((a.2 i : ℕ) : ℤ) • θ i
  have hl (a : I) : IsLift F.L F.C (Θ a) (Z a) := by
    have h3 : IsLift F.L F.C a.1.1 0 := fun e he => by
      rw [a.1.2.2.2.2 e he]
      simp
    have h4 := h3.add (IsLift.comb univ (fun i _ => hz i) fun i => ((a.2 i : ℕ) : ℤ))
    rwa [zero_add] at h4
  have hb (a : I) : ∀ e ∈ F.C, |Z a e| ≤ ∑ i, N i * M i := fun e he => by
    have h3 : Z a e = ∑ i, (((a.2 i : ℕ) : ℤ) : ℝ) * z i e := by simp only [Z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h3]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul ?_ (hM i e he) (abs_nonneg _) (Nat.cast_nonneg _)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (a.2 i).2.le
  have h0 : 0 ≤ ∑ i, N i * M i := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hM0 i)
  have h3 := hh.card_le_family Θ (fun a => (hl a).cost_le.trans ((norm₁_le_card h0 (hb a)).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)))) (fun a b hab hn => hab ?_) hJ hδ
  · rw [Fintype.card_prod, Fintype.card_pi] at h3
    simp only [Fintype.card_fin] at h3
    push_cast at h3
    rwa [Nat.card_eq_fintype_card]
  have h4 : F.sect (Z a) = F.sect (Z b) := by
    by_contra hne
    exact h.far_of_sect_ne ((hl a).small fun e he => (hb a e he).trans h1) ((hl b).small fun e he => (hb b e he).trans h1)
      hne hn
  have h5 : a.2 = b.2 := by
    have h6 : ∑ i, ((((a.2 i : ℕ) : ℤ) : ℝ) - (((b.2 i : ℕ) : ℤ) : ℝ)) • F.sect (z i) = 0 := by
      simp only [Z, map_sum, map_smul] at h4
      simp only [sub_smul, sum_sub_distrib, h4, sub_self]
    funext i
    have h7 := Fintype.linearIndependent_iff.mp hli _ h6 i
    exact Fin.ext (by exact_mod_cast sub_eq_zero.mp h7)
  have h6 : Θ a - Θ b = a.1.1 - b.1.1 := by
    simp only [Θ, h5]
    abel
  rw [h6] at hn
  exact Prod.ext (Subtype.ext (exactGroup_near h.dense h.reach hp hq hpq a.1.2 b.1.2 hn)) h5

end Valid

end Frame

end

end Duplex.Lattice
