module

public import Duplex.Weights.Gap
public import Duplex.Closure.Free

@[expose] public section

/-!
# Correction of the sums on a domain

A `Profile` is restricted to a domain which loses a small part of each star. A relative correction by an additive function
restores the sums at the active letters, and the result satisfies `Core.Density`.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense Duplex.Closure

noncomputable section

variable {n : ℕ} {L : Square n} {act : Finset (Letter n)} {D : Finset (Cell n)} {p ρ : Cell n → ℝ} {κ : ℝ}

namespace Profile

/-- Convex combinations with the constant one. -/
theorem mix (hp : Profile L p) (hL : Duplex.IsLatin L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Profile L fun e => 1 - t + t * p e where
  nonneg e := by nlinarith [hp.nonneg e]
  sum v := by
    rw [sum_add_distrib, ← mul_sum, hp.sum v, sum_const, card_star hL, nsmul_eq_mul]
    ring
  le e := by nlinarith [hp.le e]
  var := by
    have h2 : ∑ e, (1 - t + t * p e - 1) ^ 2 = t ^ 2 * ∑ e, (p e - 1) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have h3 : t ^ 2 ≤ 1 := by nlinarith
    rw [h2]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h3).trans hp.var

/-- A profile is a density of reference on each domain with a small loss. -/
theorem dense (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) (inside : ∀ e ∈ D, latin L e ⊆ act)
    (many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i})
    (loss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, p e ≤ refGap * n / 10) : Duplex.Dense L act D p refGap where
  square := hL
  pos := hn
  gap_pos := by norm_num [refGap]
  gap_le := by norm_num [refGap]
  inside := inside
  many := many
  nonneg := hp.nonneg
  le e := (hp.le e).trans (by norm_num)
  degree v _ := hp.sum v
  loss := loss
  gap X _ := (abs_le.mp (hp.gap hL hn X)).1

/-- The mass outside the domain. -/
theorem mass (hp : Profile L p) (hκ : 0 ≤ κ) (loss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, p e ≤ κ * n)
    (hact : (#actᶜ : ℝ) ≤ κ * n) : ∑ e ∈ Dᶜ, p e ≤ 2 * κ * n ^ 2 := by
  have h1 (x : Fin n) : sums L Dᶜ p (0, x) ≤ κ * n + if ((0, x) : Letter n) ∈ actᶜ then (n : ℝ) else 0 := by
    have h2 : sums L Dᶜ p (0, x) = ∑ e with (0, x) ∈ latin L e ∧ e ∉ D, p e := by
      rw [sums_apply]
      exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
    have h3 : 0 ≤ κ * (n : ℝ) := by positivity
    rw [h2]
    split_ifs with h4
    · refine le_trans ?_ ((hp.sum (0, x)).le.trans (le_add_of_nonneg_left h3))
      exact sum_le_sum_of_subset_of_nonneg (fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩)
        fun e _ _ => hp.nonneg e
    · rw [add_zero]
      exact loss _ (by simpa using h4)
  rw [← sums_total (L := L) Dᶜ p 0]
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have h5 : #{x : Fin n | ((0, x) : Letter n) ∈ actᶜ} ≤ #actᶜ :=
    card_le_card_of_injOn (fun x => (0, x)) (fun x hx => (mem_filter.mp hx).2) fun x _ y _ h => (Prod.ext_iff.mp h).2
  have h6 : (#{x : Fin n | ((0, x) : Letter n) ∈ actᶜ} : ℝ) ≤ κ * n := (Nat.cast_le.mpr h5).trans hact
  have h7 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- A density on the domain which is close to a profile satisfies `Density`. -/
theorem density (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10 ^ 15)
    (loss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, p e ≤ κ * n) (hact : (#actᶜ : ℝ) ≤ κ * n)
    (h0 : ∀ e, 0 ≤ ρ e) (hoff : ∀ e ∉ D, ρ e = 0) (hsum : ∀ v ∈ act, ∑ e with v ∈ latin L e, ρ e = n)
    (hclose : ∀ e ∈ D, |ρ e - p e| ≤ 1 / 10 ^ 5) : Density L act D ρ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨h0, hoff, hsum, fun e => ?_, ?_, fun X hX => ?_⟩
  · by_cases he : e ∈ D
    · linarith [(abs_le.mp (hclose e he)).2, hp.le e]
    · rw [hoff e he]
      norm_num
  · have h1 : ∑ e, (ρ e - p e) ^ 2 ≤ 1 / 10 ^ 9 * (n : ℝ) ^ 2 := by
      rw [← sum_add_sum_compl D]
      have h2 : ∑ e ∈ D, (ρ e - p e) ^ 2 ≤ (n : ℝ) ^ 2 * (1 / 10 ^ 5) ^ 2 := by
        refine (sum_le_sum fun e he => show (ρ e - p e) ^ 2 ≤ (1 / 10 ^ 5) ^ 2 by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hclose e he) 2).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have h4 := card_le_univ D
        rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h4
        exact_mod_cast h4
      have h3 : ∑ e ∈ Dᶜ, (ρ e - p e) ^ 2 ≤ 6.01 * ∑ e ∈ Dᶜ, p e := by
        rw [mul_sum]
        refine sum_le_sum fun e he => ?_
        rw [hoff e (mem_compl.mp he)]
        nlinarith [hp.nonneg e, hp.le e]
      have h4 := hp.mass hκ0 loss hact
      have h5 : κ * (n : ℝ) ^ 2 ≤ 1 / 10 ^ 15 * n ^ 2 := by gcongr
      have h6 : 0 < (n : ℝ) ^ 2 := by positivity
      linarith
    have h2 : ∑ e, (ρ e - 1) ^ 2 ≤ 1.001 * ∑ e, (p e - 1) ^ 2 + 1001 * ∑ e, (ρ e - p e) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun e _ => by nlinarith [sq_nonneg ((p e - 1) - 1000 * (ρ e - p e))]
    have h3 := hp.var
    have h4 : 0 < (n : ℝ) ^ 2 := by positivity
    linarith
  · have h1 : ∀ v ∈ act, ∑ e with v ∈ latin L e, |(ρ e - p e + 1) - 1| ≤ 2 / 10 ^ 5 * n := fun v hv => by
      rw [← sum_filter_add_sum_filter_not _ (· ∈ D), filter_filter, filter_filter]
      have h3 : ∑ e with v ∈ latin L e ∧ e ∈ D, |(ρ e - p e + 1) - 1| ≤ n * (1 / 10 ^ 5) := by
        refine (sum_le_sum fun e he => show _ ≤ (1 / 10 ^ 5 : ℝ) by
          rw [add_sub_cancel_right]
          exact hclose e (mem_filter.mp he).2.2).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
        have h4 := card_le_card (s := ({e | v ∈ latin L e ∧ e ∈ D} : Finset (Cell n))) (t := {e | v ∈ latin L e})
          fun e he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
        rw [card_star hL v] at h4
        exact_mod_cast h4
      have h4 : ∑ e with v ∈ latin L e ∧ e ∉ D, |(ρ e - p e + 1) - 1| ≤ κ * n := by
        refine le_trans (le_of_eq (sum_congr rfl fun e he => ?_)) (loss v hv)
        rw [add_sub_cancel_right, hoff e (mem_filter.mp he).2.2, zero_sub, abs_neg, abs_of_nonneg (hp.nonneg e)]
      have h5 : κ * n ≤ 1 / 10 ^ 15 * n := by gcongr
      linarith
    have h2 := gap_of_close (ρ := fun e => ρ e - p e + 1) h1 hX
    have h3 := hp.gap hL hn X
    have h4 : ∑ e, (ρ e - 1) * cross L X e = ∑ e, (p e - 1) * cross L X e + ∑ e, ((ρ e - p e + 1) - 1) * cross L X e := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h4]
    refine (abs_add_le _ _).trans ((add_le_add h3 h2).trans ?_)
    have h5 : 0 ≤ n * ∑ v, X v ^ 2 := mul_nonneg hn'.le (sum_nonneg fun _ _ => sq_nonneg _)
    rw [refGap]
    linarith

/-- The relative correction. -/
theorem exists_factor (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10 ^ 15)
    (inside : ∀ e ∈ D, latin L e ⊆ act) (many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i}) (heven : Even act)
    (loss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, p e ≤ κ * n) :
    ∃ r : Cell n → ℝ, (∀ e, |r e| ≤ 10 ^ 9 * κ) ∧
      ∀ v ∈ act, ∑ e with v ∈ latin L e, (if e ∈ D then p e * (1 + r e) else 0) = n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD := hp.dense hL hn inside many fun v hv => (loss v hv).trans (by
    have : κ * n ≤ 1 / 10 ^ 15 * n := by gcongr
    rw [refGap]
    linarith)
  obtain ⟨B, hB⟩ := hD.exists_inverse (w := p) (fun e _ => by linarith [hp.nonneg e]) fun e _ => by linarith [hp.le e]
  let ind : Letter n → ℝ := fun v => if v ∈ act then (n : ℝ) else 0
  have hind : ind ∈ balanced act := by
    refine ⟨fun v hv => if_neg hv, fun i j => ?_⟩
    have h1 (i : Fin 3) : ∑ x, ind (i, x) = #{v ∈ act | v.1 = i} * (n : ℝ) := by
      have h2 : #{x | (i, x) ∈ act} = #{v ∈ act | v.1 = i} := by
        refine card_bij (fun x _ => (i, x)) (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
          (fun x _ y _ h => (Prod.ext_iff.mp h).2) fun v hv => ?_
        obtain ⟨h3, rfl⟩ := mem_filter.mp hv
        exact ⟨v.2, mem_filter.mpr ⟨mem_univ _, h3⟩, rfl⟩
      simp only [ind]
      rw [← sum_filter, sum_const, nsmul_eq_mul, h2]
    rw [h1, h1, heven i j]
  let y : Letter n → ℝ := ind - sums L D p
  have hy : y ∈ balanced act := Submodule.sub_mem _ hind (hD.sums_balanced _)
  have hsplit (v : Letter n) : ({e | v ∈ latin L e ∧ e ∈ D} : Finset (Cell n)) = {e ∈ D | v ∈ latin L e} := by
    ext e
    simp [and_comm]
  have hyv : ∀ v ∈ act, y v = ∑ e with v ∈ latin L e ∧ e ∉ D, p e := fun v hv => by
    have h1 := hp.sum v
    rw [← sum_filter_add_sum_filter_not _ (· ∈ D), filter_filter, filter_filter, hsplit] at h1
    simp only [y, ind, Pi.sub_apply, if_pos hv, sums_apply]
    linarith
  have hyb : ∀ v, |y v| ≤ κ * n := fun v => by
    by_cases hv : v ∈ act
    · rw [hyv v hv, abs_of_nonneg (sum_nonneg fun e _ => hp.nonneg e)]
      exact loss v hv
    · rw [hy.1 v hv, abs_zero]
      positivity
  obtain ⟨-, h1, h2, -⟩ := hB y hy
  have hb : ∀ v, |B y v| ≤ 7 * 10 ^ 7 * κ := fun v => by
    refine (h2 _ hyb v).trans (le_of_eq ?_)
    rw [bound, refGap]
    field_simp
    norm_num
    ring
  refine ⟨cellSum (latin L) (B y), fun e => (abs_cell_le hb e).trans (by linarith), fun v hv => ?_⟩
  have h3 : ∑ e with v ∈ latin L e, (if e ∈ D then p e * (1 + cellSum (latin L) (B y) e) else 0) =
      ∑ e ∈ D with v ∈ latin L e, (p e + p e * cellSum (latin L) (B y) e) := by
    rw [sum_ite, sum_const_zero, add_zero, filter_filter, hsplit]
    exact sum_congr rfl fun _ _ => by ring
  rw [h3, sum_add_distrib, h1 v]
  simp only [y, ind, Pi.sub_apply, if_pos hv, sums_apply]
  ring

/-- **Correction of a profile on a domain.** The relative error is at most `10^9 κ`. -/
theorem exists_density (hp : Profile L p) (hL : Duplex.IsLatin L) (hn : 0 < n) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10 ^ 15)
    (inside : ∀ e ∈ D, latin L e ⊆ act) (many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i}) (heven : Even act)
    (loss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ D, p e ≤ κ * n) (hact : (#actᶜ : ℝ) ≤ κ * n) :
    ∃ ρ, Density L act D ρ ∧ ∀ e ∈ D, |ρ e - p e| ≤ 10 ^ 9 * κ * p e := by
  obtain ⟨r, h1, h2⟩ := hp.exists_factor hL hn hκ0 hκ inside many heven loss
  have h3 : ∀ e ∈ D, |(if e ∈ D then p e * (1 + r e) else 0) - p e| ≤ 10 ^ 9 * κ * p e := fun e he => by
    rw [if_pos he, show p e * (1 + r e) - p e = r e * p e by ring, abs_mul, abs_of_nonneg (hp.nonneg e)]
    exact mul_le_mul_of_nonneg_right (h1 e) (hp.nonneg e)
  refine ⟨_, hp.density hL hn hκ0 hκ loss hact (fun e => ?_) (fun e he => if_neg he) h2 fun e he => (h3 e he).trans ?_, h3⟩
  · split_ifs
    · have := (abs_le.mp (h1 e)).1
      exact mul_nonneg (hp.nonneg e) (by linarith)
    · exact le_rfl
  · nlinarith [hp.nonneg e, hp.le e]

end Profile

end

end Duplex.Weights
