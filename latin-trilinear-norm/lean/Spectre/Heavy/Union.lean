module

public import Spectre.Heavy.Levels

/-!
# The union bound over the level functions

A level function costs `exp (-cost a)`. The levels below `i` are not used at the level `i`: they are replaced by `0`.
-/

@[expose] public section


namespace Spectre.Heavy

open Finset
open scoped Classical

variable {n : ℕ}

theorem exp_neg_three : Real.exp (-3) ≤ 1 / 8 := by
  have h : (8 : ℝ) ≤ Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem geom (i I : ℕ) : ∑ k ∈ Icc i I, Real.exp (-(3 * (1 + k))) ≤ (1 / 8 : ℝ) ^ i := by
  have each : ∀ k : ℕ, Real.exp (-(3 * (1 + k))) ≤ (1 / 8 : ℝ) ^ (k + 1) := by
    intro k
    have e : -(3 * (1 + (k : ℝ))) = ((k + 1 : ℕ) : ℝ) * (-3) := by push_cast; ring
    rw [e, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three _
  have tel : ∀ m, i ≤ m → ∑ k ∈ Ico i m, (1 / 8 : ℝ) ^ (k + 1) ≤ (1 / 8) ^ i - (1 / 8) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm]
      have : (0 : ℝ) < (1 / 8) ^ m := by positivity
      rw [pow_succ]
      linarith
  rcases le_or_gt i I with h | h
  · have ee : Icc i I = Ico i (I + 1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
    rw [ee]
    refine (sum_le_sum fun k _ => each k).trans ((tel (I + 1) (by omega)).trans ?_)
    have : (0 : ℝ) < (1 / 8) ^ (I + 1) := by positivity
    linarith
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity

/-- The level functions used at the level `i`. -/
noncomputable def Fam (n i I : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => insert 0 (Icc i I)).filter Adm

theorem sum_cost {i I : ℕ} (hi : 1 ≤ i) : ∑ a ∈ Fam n i I, Real.exp (-cost a) ≤ Real.exp (n * (1 / 8) ^ i) := by
  set w : ℕ → ℝ := fun k => if k = 0 then 1 else Real.exp (-(3 * (1 + k))) with hw
  have e : ∀ a : Fin n → ℕ, Real.exp (-cost a) = ∏ r, w (a r) := by
    intro a
    unfold cost
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun r _ => ?_
    simp only [hw]
    split_ifs <;> simp
  have h1 : ∑ a ∈ Fam n i I, Real.exp (-cost a) ≤ ∑ a ∈ Fintype.piFinset fun _ : Fin n => insert 0 (Icc i I),
      ∏ r, w (a r) := by
    simp only [e]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => prod_nonneg fun r _ => ?_
    simp only [hw]; split_ifs
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  refine h1.trans ?_
  rw [← prod_univ_sum (fun _ : Fin n => insert 0 (Icc i I)) fun _ k => w k, prod_const, card_univ, Fintype.card_fin,
    Real.exp_nat_mul]
  have z : 0 ∉ Icc i I := fun h => by have := (mem_Icc.1 h).1; omega
  have s : ∑ k ∈ insert 0 (Icc i I), w k ≤ Real.exp ((1 / 8) ^ i) := by
    rw [sum_insert z]
    have a : w 0 = 1 := if_pos rfl
    have b : ∑ k ∈ Icc i I, w k = ∑ k ∈ Icc i I, Real.exp (-(3 * (1 + k))) :=
      sum_congr rfl fun k hk => if_neg (by have := (mem_Icc.1 hk).1; omega)
    rw [a, b]
    have := Real.add_one_le_exp ((1 / 8 : ℝ) ^ i)
    linarith [geom i I]
  refine pow_le_pow_left₀ (sum_nonneg fun k _ => ?_) s n
  simp only [hw]; split_ifs
  · exact zero_le_one
  · exact (Real.exp_pos _).le

/-- The allowed total at the level `i`. -/
noncomputable def lim (i : ℕ) (a b c : Fin n → ℕ) : ℝ :=
  64 * (1 + i) * (num i a + num i b + num i c) + (cost a + cost b + cost c) + 3 * (n * (1 / 8) ^ i) + 2 * Real.log n

/-- The bad event of the level `i`. -/
def Bad (i I : ℕ) (h : List (Equiv.Perm (Fin n))) : Prop :=
  ∃ a ∈ Fam n i I, ∃ b ∈ Fam n i I, ∃ c ∈ Fam n i I, lim i a b c < tot i a b c h

theorem E_bad_le (hn : 1000 ≤ n) {i I : ℕ} (hi : 2 ≤ i) :
    (Intercalates.qKern n).E (n / 1000) (fun h => if Bad i I h then (1 : ℝ) else 0) [] ≤ 1 / (n : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set F := Fam n i I with hF
  have pt : ∀ h : List (Equiv.Perm (Fin n)), (if Bad i I h then (1 : ℝ) else 0) ≤
      ∑ p ∈ F ×ˢ F ×ˢ F, Real.exp (-lim i p.1 p.2.1 p.2.2) * Real.exp (tot i p.1 p.2.1 p.2.2 h) := by
    intro h
    have nn : ∀ p ∈ F ×ˢ F ×ˢ F, 0 ≤ Real.exp (-lim i p.1 p.2.1 p.2.2) * Real.exp (tot i p.1 p.2.1 p.2.2 h) :=
      fun p _ => by positivity
    split_ifs with b
    · obtain ⟨a, ha, b, hb, c, hc, lt⟩ := b
      refine le_trans ?_ (single_le_sum nn (mem_product.2 ⟨ha, mem_product.2 ⟨hb, hc⟩⟩ : (a, b, c) ∈ F ×ˢ F ×ˢ F))
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    · exact sum_nonneg nn
  refine (Schedules.Kern.E_mono (K := Intercalates.qKern n) fun h _ => pt h).trans ?_
  rw [Schedules.Kern.E_sum]
  have each : ∀ p ∈ F ×ˢ F ×ˢ F, (Intercalates.qKern n).E (n / 1000)
      (fun h => Real.exp (-lim i p.1 p.2.1 p.2.2) * Real.exp (tot i p.1 p.2.1 p.2.2 h)) [] ≤
      (Real.exp (-cost p.1) * (Real.exp (-cost p.2.1) * Real.exp (-cost p.2.2))) *
        Real.exp (-(3 * (n * (1 / 8) ^ i) + 2 * Real.log n)) := by
    intro p hp
    obtain ⟨a, b⟩ := mem_product.1 hp
    obtain ⟨b, c⟩ := mem_product.1 b
    rw [Schedules.Kern.E_mul]
    refine (mul_le_mul_of_nonneg_left (E_exp_tot_le hn hi (mem_filter.1 a).2 (mem_filter.1 b).2 (mem_filter.1 c).2)
      (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [← Real.exp_add]
    congr 1
    unfold lim
    ring
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul, sum_product]
  simp only [← mul_sum]
  rw [← sum_mul]
  have S := sum_cost (n := n) (I := I) (show 1 ≤ i by omega)
  rw [← hF] at S
  have S0 : 0 ≤ ∑ a ∈ F, Real.exp (-cost a) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have cube : (∑ a ∈ F, Real.exp (-cost a)) * ((∑ a ∈ F, Real.exp (-cost a)) * ∑ a ∈ F, Real.exp (-cost a)) ≤
      Real.exp (3 * (n * (1 / 8) ^ i)) := by
    refine (mul_le_mul S (mul_le_mul S S S0 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_right cube (Real.exp_pos _).le).trans (le_of_eq ?_)
  have r : 1 / (n : ℝ) ^ 2 = Real.exp (-(2 * Real.log n)) := by
    rw [Real.exp_neg, ← Real.log_rpow n0, Real.exp_log (by positivity), one_div]
    norm_num
  rw [r, ← Real.exp_add]
  congr 1
  ring

end Spectre.Heavy
