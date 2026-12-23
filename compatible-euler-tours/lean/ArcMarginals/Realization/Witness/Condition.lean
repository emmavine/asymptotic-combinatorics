module

public import ArcMarginals.Realization.Witness.Tests

@[expose] public section

/-!
# Conditioning the resampled law on a likely event
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Witness

open Finset ArcMarginals

noncomputable section

theorem condition {P : FinProd} {Te : Tests P} {s : ℕ} {G : ℝ}
    {J : P.Outcome × P.Outcome × Finset P.ι → ℝ} (W : ResampleLaw P Te s G J) (s0 : 0 < s)
    (E : P.Outcome × P.Outcome × Finset P.ι → Prop) [DecidablePred E] (η : ℝ) (η1 : η < 1)
    (hE : ∑ o, (if E o then 0 else J o) ≤ η) :
    ∃ q : P.Outcome → ℝ, (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1 ∧
      (∀ y, q y ≠ 0 → P.weight y ≠ 0 ∧ (∀ t, ¬ Te.fails t y) ∧ ∃ x T, E (x, y, T) ∧ J (x, y, T) ≠ 0) ∧
      (∀ U : Finset P.ι, (∀ t, Te.vars t ⊆ U) →
        ∀ y, q y ≤ P.weight y * Real.exp (2 * G * U.card) / (1 - η)) ∧
      ∀ (F : Finset P.ι) (A : P.Outcome → Prop) [DecidablePred A],
        (∀ ω ω', (∀ i ∈ F, ω i = ω' i) → (A ω ↔ A ω')) →
        |(∑ y, if A y then q y else 0) - P.prob A| ≤ 4 * G * F.card + η := by
  classical
  set Z := ∑ o, (if E o then J o else 0) with hZ
  have split : ∀ f : P.Outcome × P.Outcome × Finset P.ι → ℝ,
      ∑ o, f o = ∑ y, ∑ o, if o.2.1 = y then f o else 0 := by
    intro f
    rw [sum_comm]
    exact sum_congr rfl fun o _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  have nnE : ∀ o, 0 ≤ if E o then J o else 0 := fun o => by
    split_ifs
    exacts [W.nonneg o, le_rfl]
  have Zc : Z + ∑ o, (if E o then 0 else J o) = 1 := by
    rw [hZ, ← sum_add_distrib, ← W.total]
    exact sum_congr rfl fun o _ => by split_ifs <;> simp
  have Zlow : 1 - η ≤ Z := by linarith
  have Z0 : 0 < Z := lt_of_lt_of_le (by linarith) Zlow
  set q : P.Outcome → ℝ := fun y => (∑ o, if o.2.1 = y then (if E o then J o else 0) else 0) / Z
    with hq
  have nn : ∀ y o, 0 ≤ if o.2.1 = y then (if E o then J o else 0) else 0 := fun y o => by
    split_ifs
    exacts [W.nonneg o, le_rfl, le_rfl]
  refine ⟨q, fun y => div_nonneg (sum_nonneg fun o _ => nn y o) Z0.le, ?_, ?_, ?_, ?_⟩
  · simp only [hq]
    rw [← sum_div, ← split, ← hZ, div_self Z0.ne']
  · intro y hy
    have : (∑ o, if o.2.1 = y then (if E o then J o else 0) else 0) ≠ 0 := by
      intro c
      exact hy (by simp only [hq, c, zero_div])
    obtain ⟨o, _, ho⟩ := exists_ne_zero_of_sum_ne_zero this
    split_ifs at ho with h1 h2
    swap
    · exact absurd rfl ho
    swap
    · exact absurd rfl ho
    obtain ⟨x, z, T⟩ := o
    dsimp only at h1
    subst h1
    obtain ⟨a, b, _⟩ := W.supp _ ho
    exact ⟨a, b, x, T, h2, ho⟩
  · intro U hU y
    have h1 : (∑ o, if o.2.1 = y then (if E o then J o else 0) else 0)
        ≤ P.weight y * Real.exp (2 * G * U.card) := by
      refine le_trans (sum_le_sum fun o _ => ?_) (W.density U hU y)
      split_ifs
      exacts [le_rfl, W.nonneg o, le_rfl]
    have B0 : 0 ≤ P.weight y * Real.exp (2 * G * U.card) :=
      mul_nonneg (P.weight_nonneg y) (Real.exp_pos _).le
    exact div_le_div₀ B0 h1 (by linarith) Zlow
  · intro F A _ hA
    set u := ∑ o, (if A o.2.1 then (if E o then J o else 0) else 0) with hu
    set t := ∑ o, (if A o.2.1 then J o else 0) with ht
    set t0 := ∑ o, (if A o.1 then J o else 0) with ht0
    have qA : (∑ y, if A y then q y else 0) = u / Z := by
      rw [hu, split, sum_div]
      refine sum_congr rfl fun y _ => ?_
      simp only [hq]
      have e : (∑ o, if o.2.1 = y then (if A o.2.1 then (if E o then J o else 0) else 0) else 0)
          = if A y then ∑ o, (if o.2.1 = y then (if E o then J o else 0) else 0) else 0 := by
        split_ifs with h
        · refine sum_congr rfl fun o _ => ?_
          by_cases c : o.2.1 = y
          · simp only [if_pos c, if_pos (c.symm ▸ h : A o.2.1)]
          · simp only [if_neg c]
        · refine sum_eq_zero fun o _ => ?_
          by_cases c : o.2.1 = y
          · rw [if_pos c, if_neg (c.symm ▸ h : ¬ A o.2.1)]
          · rw [if_neg c]
      rw [e]
      split_ifs <;> simp
    have init : P.prob A = t0 := by
      have e : t0 = ∑ x, ∑ o, (if o.1 = x then (if A o.1 then J o else 0) else 0) := by
        rw [ht0, sum_comm]
        exact sum_congr rfl fun o _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
      rw [e]
      unfold FinProd.prob
      refine sum_congr rfl fun x _ => ?_
      have e2 : (∑ o, if o.1 = x then (if A o.1 then J o else 0) else 0)
          = if A x then ∑ o, (if o.1 = x then J o else 0) else 0 := by
        split_ifs with h
        · refine sum_congr rfl fun o _ => ?_
          by_cases c : o.1 = x
          · simp only [if_pos c, if_pos (c.symm ▸ h : A o.1)]
          · simp only [if_neg c]
        · refine sum_eq_zero fun o _ => ?_
          by_cases c : o.1 = x
          · rw [if_pos c, if_neg (c.symm ▸ h : ¬ A o.1)]
          · rw [if_neg c]
      rw [e2, W.initial]
      split_ifs <;> rfl
    have part1 : |u / Z - t| ≤ η := by
      have u0 : 0 ≤ u := sum_nonneg fun o _ => by
        split_ifs <;> first | exact le_rfl | exact W.nonneg o
      have uZ : u ≤ Z := sum_le_sum fun o _ => by
        split_ifs <;> first | exact le_rfl | exact W.nonneg o
      have ut : u ≤ t := sum_le_sum fun o _ => by
        split_ifs <;> first | exact le_rfl | exact W.nonneg o
      have tu : t - u ≤ 1 - Z := by
        have : t - u ≤ ∑ o, (if E o then 0 else J o) := by
          rw [ht, hu, ← sum_sub_distrib]
          exact sum_le_sum fun o _ => by
            have := W.nonneg o
            split_ifs <;> linarith
        linarith
      have r1 : u / Z ≤ 1 := (div_le_one Z0).2 uZ
      have r0 : 0 ≤ u / Z := div_nonneg u0 Z0.le
      have e : u / Z - u = u / Z * (1 - Z) := by field_simp
      have Z1 : Z ≤ 1 := by
        have : 0 ≤ ∑ o, (if E o then 0 else J o) := sum_nonneg fun o _ => by
          split_ifs
          exacts [le_rfl, W.nonneg o]
        linarith
      have m1 : u / Z * (1 - Z) ≤ 1 - Z := mul_le_of_le_one_left (by linarith) r1
      have m0 : 0 ≤ u / Z * (1 - Z) := mul_nonneg r0 (by linarith)
      rw [abs_le]
      constructor <;> linarith
    have part2 : |t - t0| ≤ 4 * G * F.card := by
      refine le_trans ?_ (prob_touches W.nonneg W.total W.touched s0 F)
      rw [ht, ht0, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun o _ => ?_)
      have J0 := W.nonneg o
      by_cases hJ : J o = 0
      · simp [hJ]
      by_cases d : Disjoint o.2.2 F
      · have agree : ∀ i ∈ F, o.2.1 i = o.1 i := fun i hi =>
          (W.supp o hJ).2.2 i fun c => disjoint_left.1 d c hi
        have h := hA _ _ agree
        rw [if_pos d]
        by_cases h1 : A o.1
        · rw [if_pos (h.2 h1), if_pos h1, sub_self, abs_zero]
        · rw [if_neg (fun c => h1 (h.1 c)), if_neg h1, sub_self, abs_zero]
      · rw [if_neg d, abs_le]
        split_ifs <;> constructor <;> linarith
    rw [qA, init]
    have := abs_sub_le (u / Z) t t0
    linarith

end

end Realization.Witness
