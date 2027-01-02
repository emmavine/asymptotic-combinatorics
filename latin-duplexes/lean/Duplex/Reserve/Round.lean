module

public import Duplex.Lattice.Lifts
public import Duplex.Dense.Bridges

@[expose] public section

/-!
# Rounding a phase to a phase of finite order

A phase `φ` has on a domain `D₁` a small lift `u` whose projection is not zero, and `u` has a small sum on a smaller domain `D`.
Some multiple `j • φ` is close to a gauge. Subtract from `φ` a root of this gauge and the `j`-th part of the error. The result
`χ` satisfies `j • χ = 0`. It has on `D₁` a small lift with the same projection, and it vanishes at almost all cells of `D`.
-/

namespace Duplex.Reserve
open Finset ProperPlex Duplex.Dense Duplex.Lattice

noncomputable section

variable {n : ℕ} {L : Square n} {act hot : Finset (Letter n)} {D D₁ : Finset (Cell n)} {ρ : Cell n → ℝ} {g ε M : ℝ}
  {φ : Phase n} {u : Cell n → ℝ}

theorem smul_coe_div {j : ℕ} (hj : 0 < j) (x : ℝ) : j • ((x / j : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast hj.ne'

/-- A gauge has an exact root of each order. -/
theorem exists_root {j : ℕ} (hj : 0 < j) {γ : Fin 3 → UnitAddCircle} (h : ∑ i, γ i = 0) :
    ∃ β : Fin 3 → UnitAddCircle, ∑ i, β i = 0 ∧ ∀ i, j • β i = γ i := by
  let r (i : Fin 3) : UnitAddCircle := ((rep (γ i) / j : ℝ) : UnitAddCircle)
  have h1 (i : Fin 3) : j • r i = γ i := (smul_coe_div hj _).trans (coe_rep _)
  refine ⟨![r 0, r 1, -(r 0 + r 1)], by simp [Fin.sum_univ_three], fun i => ?_⟩
  rw [Fin.sum_univ_three] at h
  fin_cases i
  · exact h1 0
  · exact h1 1
  · change j • -(r 0 + r 1) = γ 2
    rw [smul_neg, smul_add, h1, h1]
    exact neg_eq_of_add_eq_zero_right h

/-- The sum over all cells of a function of their letters. -/
theorem sum_cell_eq (hL : Duplex.IsLatin L) (f : Letter n → ℝ) : ∑ e, ∑ v ∈ latin L e, f v = n * ∑ v, f v := by
  rw [swap univ fun _ v => f v, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_const, card_star hL, nsmul_eq_mul]

/-- Two multiples are close, and their difference is not one of the first multiples. -/
theorem exists_multiple (h₁ : Duplex.Dense L act D₁ ρ g) (hh : Hot L hot D ε) (hu : IsLift L D₁ φ u) (hD : D ⊆ D₁)
    (hu1 : ∀ e ∈ D₁, |u e| ≤ M) (hu0 : proj L act D₁ u ≠ 0) {N N₁ J : ℕ} (hJ : 0 < J) (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1)
    (hN : 8 * 12 ^ J * (n : ℝ) < N + 1) (hcost : N * ∑ e ∈ D, |u e| ≤ ε * n ^ 2) (hM : 0 ≤ M) (hN₁ : N₁ * M ≤ 1 / 100) :
    ∃ j : ℕ, N₁ < j ∧ j ≤ N ∧ Near (j • φ) := by
  have hS : 0 ≤ ∑ e ∈ D, |u e| := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨a, b, hab, hn⟩ := hh.exists_near (I := Fin (N + 1)) (fun i => ((i : ℕ) : ℤ) • φ) (fun i => by
    refine (((hu.mono hD).zsmul ((i : ℕ) : ℤ)).cost_le).trans (le_trans ?_ hcost)
    rw [norm₁]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ hS
    have := i.2
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.lt_succ_iff.mp this) hJ hε (by simpa using hN)
  have h1 : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ Near (j • φ) := by
    have ha := a.2
    have hb := b.2
    have h2 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · refine ⟨b - a, by omega, by omega, ?_⟩
      have h4 := near_sub_comm.mp hn
      rwa [← sub_smul, ← Nat.cast_sub h3.le, natCast_zsmul] at h4
    · refine ⟨a - b, by omega, by omega, ?_⟩
      rwa [← sub_smul, ← Nat.cast_sub h3.le, natCast_zsmul] at hn
  obtain ⟨j, hj, hjN, hn⟩ := h1
  refine ⟨j, ?_, hjN, hn⟩
  by_contra! h2
  have h3 := hu.zsmul (j : ℤ)
  rw [natCast_zsmul] at h3
  refine h₁.not_near_of_proj_ne (h3.small fun e he => ?_) ?_ hn
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    refine le_trans (mul_le_mul ?_ (hu1 e he) (abs_nonneg _) (Nat.cast_nonneg N₁)) hN₁
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast h2
  · rw [map_smul]
    refine smul_ne_zero ?_ hu0
    push_cast
    exact_mod_cast hj.ne'

/-- **Rounding.** -/
theorem exists_rounded (h₁ : Duplex.Dense L act D₁ ρ g) (hh : Hot L hot D ε) (hε1 : ε ≤ 1 / 10 ^ 12) (hu : IsLift L D₁ φ u)
    (hD : D ⊆ D₁) (hu1 : ∀ e ∈ D₁, |u e| ≤ M) (hu0 : proj L act D₁ u ≠ 0) {N N₁ J : ℕ} (hJ : 0 < J)
    (hε : (10 ^ 13 * J * ε) ^ J * n ≤ 1) (hN : 8 * 12 ^ J * (n : ℝ) < N + 1) (hcost : N * ∑ e ∈ D, |u e| ≤ ε * n ^ 2)
    (hM : 0 ≤ M) (hN₁ : N₁ * M ≤ 1 / 100) :
    ∃ (j : ℕ) (χ : Phase n) (w : Cell n → ℝ), N₁ < j ∧ j ≤ N ∧ j • χ = 0 ∧ IsLift L D₁ χ w ∧
      (∀ e ∈ D₁, |w e| ≤ M + 3 / (2 * j)) ∧ proj L act D₁ w = proj L act D₁ u ∧
      (#{e ∈ D | cellSum (latin L) χ e ≠ 0} : ℝ) ≤ 10 ^ 10 * ε * n ^ 2 := by
  obtain ⟨j, hj1, hjN, hn⟩ := exists_multiple h₁ hh hu hD hu1 hu0 hJ hε hN hcost hM hN₁
  have hj : 0 < j := by omega
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hS : 0 ≤ ∑ e ∈ D, |u e| := sum_nonneg fun _ _ => abs_nonneg _
  have hjS : j * ∑ e ∈ D, |u e| ≤ ε * n ^ 2 := le_trans (by gcongr) hcost
  have hmul : IsLift L D₁ (j • φ) ((j : ℝ) • u) := by
    have h3 := hu.zsmul (j : ℤ)
    rw [natCast_zsmul] at h3
    exact_mod_cast h3
  obtain ⟨γ, hγ, hsq⟩ := hh.near_improve hε1 (θ := j • φ) (by
    refine ((hmul.mono hD).cost_le).trans (le_trans (le_of_eq ?_) hjS)
    simp [norm₁, abs_mul, mul_sum]) hn
  obtain ⟨β, hβ, hβj⟩ := exists_root hj hγ
  let err : Letter n → ℝ := fun v => rep ((j • φ) v - γ v.1)
  have herr (v : Letter n) : (err v : UnitAddCircle) = (j • φ) v - γ v.1 := coe_rep _
  have herr1 (v : Letter n) : |err v| ≤ 1 / 2 := (abs_rep _).le.trans (norm_le_half _)
  have herr2 : ∑ v, err v ^ 2 ≤ hotC * ε * n := by
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) hsq
    rw [← sq_abs, abs_rep]
  let χ : Phase n := fun v => (φ v - ((err v / j : ℝ) : UnitAddCircle)) - β v.1
  let w : Cell n → ℝ := u - Lattice.add L fun v => err v / j
  have hχ0 : j • χ = 0 := by
    ext v
    change j • ((φ v - ((err v / j : ℝ) : UnitAddCircle)) - β v.1) = 0
    rw [smul_sub, smul_sub, smul_coe_div hj, herr, hβj, Pi.smul_apply]
    abel
  have hw : IsLift L D₁ χ w := fun e he => ((hu.shift fun v => err v / j) e he).trans (cell_sub_gauge hβ _ e).symm
  have hwe (e : Cell n) : w e = u e - cellSum (latin L) err e / j := by
    simp only [w, Pi.sub_apply, add_apply, cellSum, sum_div]
  have hcell (e : Cell n) : |cellSum (latin L) err e| ≤ 3 / 2 := (abs_cell_le herr1 e).trans_eq (by norm_num)
  refine ⟨j, χ, w, hj1, hjN, hχ0, hw, fun e he => ?_, ?_, ?_⟩
  · rw [hwe]
    refine (abs_sub _ _).trans (add_le_add (hu1 e he) ?_)
    rw [abs_div, abs_of_pos hj', div_le_div_iff₀ hj' (by positivity)]
    nlinarith [hcell e]
  · rw [show w = u - cellSum (latin L) fun v => err v / j from rfl, map_sub, h₁.proj_cell, sub_zero]
  · have h1 : ∀ e ∈ ({e ∈ D | cellSum (latin L) χ e ≠ 0} : Finset (Cell n)),
        (1 : ℝ) ≤ 4 * (j * |u e|) + 64 * ∑ v ∈ latin L e, err v ^ 2 := fun e he => by
      obtain ⟨heD, h2⟩ := mem_filter.mp he
      by_contra! h3
      have h0 : 0 ≤ j * |u e| := by positivity
      have h4 : ∀ v ∈ latin L e, err v ^ 2 ≤ ∑ v ∈ latin L e, err v ^ 2 := fun v hv =>
        single_le_sum (f := fun v => err v ^ 2) (fun _ _ => sq_nonneg _) hv
      have h5 : ∀ v ∈ latin L e, |err v| ≤ 1 / 8 := fun v hv => abs_le_of_sq_le_sq (by linarith [h4 v hv]) (by norm_num)
      have h6 : |cellSum (latin L) err e| ≤ 3 / 8 := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h5).trans_eq ?_)
        rw [sum_const, three, nsmul_eq_mul]
        norm_num
      have h7 : |j * u e| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hj']
        have : 0 ≤ ∑ v ∈ latin L e, err v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have h8 : (j : ℝ) * w e = j * u e - cellSum (latin L) err e := by
        rw [hwe]
        field_simp
      have h9 : ((j * w e : ℝ) : UnitAddCircle) = 0 := by
        rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hw e (hD heD)]
        have h10 : cellSum (latin L) (j • χ) e = j • cellSum (latin L) χ e := by simp [cellSum, smul_sum]
        rw [← h10, hχ0]
        simp [cellSum]
      have h10 := eq_zero_of_coe h9 (by
        rw [h8]
        refine (abs_sub _ _).trans_lt ?_
        linarith)
      have h11 : w e = 0 := (mul_eq_zero.mp h10).resolve_left hj'.ne'
      apply h2
      rw [← hw e (hD heD), h11, AddCircle.coe_zero]
    have h2 : (#{e ∈ D | cellSum (latin L) χ e ≠ 0} : ℝ) ≤
        ∑ e ∈ D with cellSum (latin L) χ e ≠ 0, (4 * (j * |u e|) + 64 * ∑ v ∈ latin L e, err v ^ 2) := by
      refine le_trans (le_of_eq ?_) (sum_le_sum h1)
      simp
    refine h2.trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have h3 : ∑ e ∈ D with cellSum (latin L) χ e ≠ 0, |u e| ≤ ∑ e ∈ D, |u e| :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
    have h4 : ∑ e ∈ D with cellSum (latin L) χ e ≠ 0, ∑ v ∈ latin L e, err v ^ 2 ≤ n * (hotC * ε * n) := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans ?_
      rw [sum_cell_eq h₁.square]
      exact mul_le_mul_of_nonneg_left herr2 (Nat.cast_nonneg _)
    have h5 : j * ∑ e ∈ D with cellSum (latin L) χ e ≠ 0, |u e| ≤ ε * n ^ 2 :=
      (mul_le_mul_of_nonneg_left h3 hj'.le).trans hjS
    have h6 : 0 ≤ ε * (n : ℝ) ^ 2 := (by positivity : 0 ≤ j * ∑ e ∈ D, |u e|).trans hjS
    have h7 : (n : ℝ) * (hotC * ε * n) = 10 ^ 8 * (ε * n ^ 2) := by rw [hotC]; ring
    rw [h7] at h4
    linarith

end

end Duplex.Reserve
