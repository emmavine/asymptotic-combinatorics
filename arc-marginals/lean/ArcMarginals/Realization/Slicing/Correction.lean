module

public import ArcMarginals.Realization.Steps
public import ArcMarginals.Toolbox.Diffusion

@[expose] public section

/-!
# Exact balancing of an approximately balanced active weight
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Filter Topology Toolbox Toolbox.Proofs

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The symmetric weight on `α ⊕ β` of a rectangular weight. -/
noncomputable def symW (Z : α → β → ℝ) : Sym2 (α ⊕ β) → ℝ :=
  Sym2.lift ⟨fun u v => match u, v with
    | Sum.inl x, Sum.inr y => Z x y
    | Sum.inr y, Sum.inl x => Z x y
    | _, _ => 0, fun u v => by cases u <;> cases v <;> rfl⟩

@[simp] lemma symW_lr (Z : α → β → ℝ) (x : α) (y : β) : symW Z s(Sum.inl x, Sum.inr y) = Z x y := rfl
@[simp] lemma symW_rl (Z : α → β → ℝ) (x : α) (y : β) : symW Z s(Sum.inr y, Sum.inl x) = Z x y := rfl
@[simp] lemma symW_ll (Z : α → β → ℝ) (x x' : α) : symW Z s(Sum.inl x, Sum.inl x') = 0 := rfl
@[simp] lemma symW_rr (Z : α → β → ℝ) (y y' : β) : symW Z s(Sum.inr y, Sum.inr y') = 0 := rfl

lemma wdeg_inl (Z : α → β → ℝ) (x : α) : wdeg (symW Z) (Sum.inl x) = ∑ y, Z x y := by
  unfold wdeg; rw [Fintype.sum_sum_type]; simp

lemma wdeg_inr (Z : α → β → ℝ) (y : β) : wdeg (symW Z) (Sum.inr y) = ∑ x, Z x y := by
  unfold wdeg; rw [Fintype.sum_sum_type]; simp

lemma energy_symW {E : Finset (Sym2 (α ⊕ β))} (Z : α → β → ℝ) (hY : IsWeight E (symW Z))
    (g : α ⊕ β → ℝ) :
    energy (symW Z) g = ∑ x, ∑ y, Z x y * (g (Sum.inl x) - g (Sum.inr y)) ^ 2 := by
  have h := two_mul_energy (symW Z) g
  simp only [Fintype.sum_sum_type, symW_lr, symW_rl, symW_ll, symW_rr, zero_mul, sum_const_zero,
    zero_add, add_zero] at h
  have e : ∑ y, ∑ x, Z x y * (g (Sum.inr y) - g (Sum.inl x)) ^ 2 =
      ∑ x, ∑ y, Z x y * (g (Sum.inl x) - g (Sum.inr y)) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e] at h
  linarith

/-- **Exact balancing.** `n` is large in the sense of the three last hypotheses. -/
theorem balance {n : ℕ} {B D c η : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) (hc : 0 < c) (hn : 1 ≤ n)
    (hn1 : 2 / c ≤ (n : ℝ)) (hn2 : 6 ≤ (n : ℝ)) (hη : 40 * (2 : ℝ) ^ (B / D + 2) * (n : ℝ) ^ (-2 : ℝ) ≤ η)
    (hsize : Real.log (Fintype.card α) ≤ (n : ℝ) ^ D)
    (I : Finset α) (J : Finset β) (hIJ : I.card = J.card) (hαβ : Fintype.card β = Fintype.card α)
    (Z : α → β → ℝ) (hZ0 : ∀ x y, 0 ≤ Z x y) (hZs : ∀ x y, Z x y ≠ 0 → x ∈ I ∧ y ∈ J)
    (hgap : ∀ (f : α → ℝ) (g : β → ℝ), ∃ m : ℝ,
      c * (n : ℝ) ^ (-B) * (∑ x ∈ I, (f x - m) ^ 2 + ∑ y ∈ J, (g y - m) ^ 2) ≤
        ∑ x, ∑ y, Z x y * (f x - g y) ^ 2 * (4 / 3))
    (hrow : ∀ x ∈ I, |∑ y, Z x y - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2)))
    (hcol : ∀ y ∈ J, |∑ x, Z x y - 1| ≤ (n : ℝ) ^ (-(B + 2 * D + 2))) :
    ∃ L : α → β → ℝ, (∀ x y, |L x y| ≤ η * Z x y) ∧ (∀ x ∈ I, ∑ y, (Z x y + L x y) = 1) ∧
      ∀ y ∈ J, ∑ x, (Z x y + L x y) = 1 := by
  classical
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set δ : ℝ := (n : ℝ) ^ (-(B + 2 * D + 2)) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hn0.le _
  have hδ2 : δ ≤ 1 / 2 := by
    have : δ ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    rw [Real.rpow_neg_one] at this
    refine this.trans ?_
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith)
  set Y := symW Z with hYdef
  have hY0 : ∀ e, 0 ≤ Y e := fun e => by
    induction e using Sym2.ind with
    | h u v => cases u <;> cases v <;> simp [hYdef, hZ0]
  set E := univ.filter fun e : Sym2 (α ⊕ β) => Y e ≠ 0 with hE
  have hY : IsWeight E Y := ⟨hY0, fun e he => by
    by_contra h; exact he (mem_filter.2 ⟨mem_univ _, h⟩)⟩
  set σ : α ⊕ β → ℝ := Sum.elim (fun _ => 1) (fun _ => -1) with hσ
  set act : α ⊕ β → Prop := fun v => Sum.elim (fun x => x ∈ I) (fun y => y ∈ J) v with hact
  set z : α ⊕ β → ℝ := fun v => if act v then 1 - wdeg Y v else 0 with hz
  have hZI : ∀ x y, x ∉ I → Z x y = 0 := fun x y h => by
    by_contra h'; exact h (hZs x y h').1
  have hZJ : ∀ x y, y ∉ J → Z x y = 0 := fun x y h => by
    by_contra h'; exact h (hZs x y h').2
  have hdeg : ∀ v, act v → |wdeg Y v - 1| ≤ δ := by
    rintro (x | y) h
    · rw [hYdef, wdeg_inl]; exact hrow x h
    · rw [hYdef, wdeg_inr]; exact hcol y h
  have hdeg0 : ∀ v, ¬ act v → wdeg Y v = 0 := by
    rintro (x | y) h
    · rw [hYdef, wdeg_inl]; exact sum_eq_zero fun y _ => hZI x y h
    · rw [hYdef, wdeg_inr]; exact sum_eq_zero fun x _ => hZJ x y h
  have hzw : ∀ v, wdeg Y v = 0 → z v = 0 := by
    intro v hv
    simp only [hz]
    split_ifs with h
    · have := hdeg v h
      rw [hv, zero_sub, abs_neg, abs_one] at this
      linarith
    · rfl
  -- size of `N`
  set N : ℕ := ⌈(n : ℝ) ^ D⌉₊ with hN
  have hnD : (n : ℝ) ≤ (n : ℝ) ^ D := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hnR hD
  have hND : (n : ℝ) ^ D ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 2 * (n : ℝ) ^ D := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le D)
    linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hBD : 0 ≤ B / D := div_nonneg hB (by linarith)
  have hsmall : (N : ℝ) ^ (-(B / D + 1)) ≤ c / 2 * (n : ℝ) ^ (-B) := by
    rw [neg_add, Real.rpow_add hN0, mul_comm (c / 2)]
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg hn0.le _)
    · have h1 : (N : ℝ) ^ (-(B / D)) ≤ ((n : ℝ) ^ D) ^ (-(B / D)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hND (neg_nonpos.2 hBD)
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_mul hn0.le]
      congr 1
      field_simp
    · rw [Real.rpow_neg_one]
      have h2 : 2 / c ≤ (N : ℝ) := by linarith
      have := inv_anti₀ (div_pos two_pos hc) h2
      rwa [inv_div] at this
  have hgapY : HasGap Y ((N : ℝ) ^ (-(B / D + 1))) := by
    intro g
    obtain ⟨m, hm⟩ := hgap (fun x => g (Sum.inl x)) (fun y => g (Sum.inr y))
    refine ⟨m, ?_⟩
    rw [hYdef, energy_symW Z (hYdef ▸ hY)]
    have hle : ∑ v, wdeg (symW Z) v * (g v - m) ^ 2 ≤
        3 / 2 * (∑ x ∈ I, (g (Sum.inl x) - m) ^ 2 + ∑ y ∈ J, (g (Sum.inr y) - m) ^ 2) := by
      have hb : ∀ v, wdeg Y v * (g v - m) ^ 2 ≤ if act v then 3 / 2 * (g v - m) ^ 2 else 0 := by
        intro v
        split_ifs with h
        · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have := (abs_le.1 (hdeg v h)).2
          linarith
        · rw [hdeg0 v h, zero_mul]
      have := sum_le_sum (s := univ) fun v (_ : v ∈ univ) => hb v
      rw [← hYdef]
      refine this.trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type, mul_add, mul_sum, mul_sum]
      simp only [hact, Sum.elim_inl, Sum.elim_inr, sum_ite_mem, univ_inter]
    have hS : 0 ≤ ∑ x ∈ I, (g (Sum.inl x) - m) ^ 2 + ∑ y ∈ J, (g (Sum.inr y) - m) ^ 2 :=
      add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have hR : ∑ x, ∑ y, Z x y * (g (Sum.inl x) - g (Sum.inr y)) ^ 2 * (4 / 3) =
        (∑ x, ∑ y, Z x y * (g (Sum.inl x) - g (Sum.inr y)) ^ 2) * (4 / 3) := by
      rw [sum_mul]; exact sum_congr rfl fun x _ => (sum_mul _ _ _).symm
    rw [hR] at hm
    have h1 := mul_le_mul hsmall hle (sum_nonneg fun v _ => mul_nonneg
      (by rw [← hYdef]; exact hY.wdeg_nonneg v) (sq_nonneg _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg hn0.le _))
    linarith
  have hmass : ∀ v, 0 < wdeg Y v → ∑ u, wdeg Y u ≤ Real.exp (7 * N) * wdeg Y v := by
    intro v hv
    have hva : act v := by
      by_contra h; rw [hdeg0 v h] at hv; exact lt_irrefl _ hv
    have hv2 : 1 / 2 ≤ wdeg Y v := by
      have := (abs_le.1 (hdeg v hva)).1
      linarith
    have hα : 0 < Fintype.card α := by
      rcases v with x | y
      · exact Fintype.card_pos_iff.2 ⟨x⟩
      · rw [← hαβ]; exact Fintype.card_pos_iff.2 ⟨y⟩
    have hsum : ∑ u, wdeg Y u ≤ 3 * Fintype.card α := by
      have : ∀ u, wdeg Y u ≤ 3 / 2 := fun u => by
        by_cases h : act u
        · have := (abs_le.1 (hdeg u h)).2
          linarith
        · rw [hdeg0 u h]; norm_num
      refine (sum_le_sum fun u _ => this u).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_sum, hαβ, nsmul_eq_mul]
      push_cast; ring
    have hexp : (Fintype.card α : ℝ) ≤ Real.exp N := by
      have h0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
      rw [← Real.exp_log h0, Real.exp_le_exp]
      exact hsize.trans hND
    have h6 : (6 : ℝ) ≤ Real.exp (6 * N) := by
      have h1 := Real.add_one_le_exp (6 * (N : ℝ))
      have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    calc ∑ u, wdeg Y u ≤ 3 * Fintype.card α := hsum
      _ ≤ 3 * Real.exp N := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ Real.exp (7 * N) * (1 / 2) := by
          rw [show (7 : ℝ) * N = 6 * N + N by ring, Real.exp_add]
          have := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (N : ℝ)).le
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hv2 (Real.exp_pos _).le
  have hbal : ∑ v, σ v * z v = 0 := by
    have e1 : ∑ x, z (Sum.inl x) = I.card - ∑ x, ∑ y, Z x y := by
      have : ∀ x, z (Sum.inl x) = (if x ∈ I then (1 : ℝ) else 0) - ∑ y, Z x y := fun x => by
        simp only [hz, hact, Sum.elim_inl, hYdef, wdeg_inl]
        split_ifs with h
        · rfl
        · rw [sum_eq_zero fun y _ => hZI x y h, sub_zero]
      simp only [this, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have e2 : ∑ y, z (Sum.inr y) = J.card - ∑ x, ∑ y, Z x y := by
      have : ∀ y, z (Sum.inr y) = (if y ∈ J then (1 : ℝ) else 0) - ∑ x, Z x y := fun y => by
        simp only [hz, hact, Sum.elim_inr, hYdef, wdeg_inr]
        split_ifs with h
        · rfl
        · rw [sum_eq_zero fun x _ => hZJ x y h, sub_zero]
      rw [sum_comm (f := fun x y => Z x y)]
      simp only [this, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [Fintype.sum_sum_type]
    simp only [hσ, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, sum_neg_distrib]
    rw [e1, e2, hIJ]
    ring
  have hσ1 : ∀ v, σ v = 1 ∨ σ v = -1 := by
    rintro (x | y)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσE : ∀ u v, s(u, v) ∈ E → σ u = -σ v := by
    intro u v h
    have h' := (mem_filter.1 h).2
    rcases u with x | y <;> rcases v with x' | y' <;> simp [hYdef, hσ] at h' ⊢
  obtain ⟨L, hLsupp, hLdiv, hLb⟩ := diffusion_core (B := B / D + 1) (C₂ := 7) hN1 (by linarith)
    (by norm_num) hY hσ1 hσE hzw hgapY hmass hbal 0
  have hf : ∀ v, |σ v * z v / wdeg Y v| ≤ 2 * δ := by
    intro v
    by_cases h : act v
    · have hd := abs_le.1 (hdeg v h)
      have hw : 1 / 2 ≤ wdeg Y v := by linarith
      have hw0 : 0 < wdeg Y v := by linarith
      have hzv : |z v| ≤ δ := by
        simp only [hz, if_pos h]
        rw [abs_sub_comm]; exact hdeg v h
      have hs : |σ v| = 1 := by
        rcases hσ1 v with h' | h' <;> rw [h'] <;> simp
      rw [abs_div, abs_mul, hs, one_mul, abs_of_pos hw0, div_le_iff₀ hw0]
      have := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * δ by linarith)
      linarith
    · have : z v = 0 := by simp only [hz, if_neg h]
      rw [this, mul_zero, zero_div, abs_zero]; linarith
  have hLb' : ∀ e, |L e| ≤ η * Y e := by
    intro e
    have h := hLb (fun _ => 2 * δ) (fun _ _ => by linarith) (fun i hi v => by
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact hf v) e
    rw [range_zero, sum_empty, zero_add] at h
    refine h.trans ?_
    have hpow : (N : ℝ) ^ (B / D + 1 + 1) ≤ (2 : ℝ) ^ (B / D + 2) * (n : ℝ) ^ (B + 2 * D) := by
      rw [show B / D + 1 + 1 = B / D + 2 by ring]
      refine (Real.rpow_le_rpow hN0.le hNle (by linarith)).trans (le_of_eq ?_)
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le]
      congr 2
      field_simp
    have hprod : (n : ℝ) ^ (B + 2 * D) * δ = (n : ℝ) ^ (-2 : ℝ) := by
      rw [hδ, ← Real.rpow_add hn0]
      congr 1; ring
    have hfin : 2 * ((7 + 3) * (N : ℝ) ^ (B / D + 1 + 1) * (2 * δ)) ≤ η := by
      have := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 40 * δ by linarith)
      refine le_trans (le_of_eq (by ring)) (this.trans (le_trans (le_of_eq ?_) hη))
      rw [← hprod]; ring
    calc 2 * Y e * ((7 + 3) * (N : ℝ) ^ (B / D + 1 + 1) * (2 * δ))
        = (2 * ((7 + 3) * (N : ℝ) ^ (B / D + 1 + 1) * (2 * δ))) * Y e := by ring
      _ ≤ η * Y e := mul_le_mul_of_nonneg_right hfin (hY0 e)
  refine ⟨fun x y => L s(Sum.inl x, Sum.inr y), fun x y => hLb' _, fun x hx => ?_, fun y hy => ?_⟩
  · have h := hLdiv (Sum.inl x)
    rw [Fintype.sum_sum_type] at h
    have h0 : ∑ x', L s(Sum.inl x, Sum.inl x') = 0 :=
      sum_eq_zero fun x' _ => hLsupp _ (by simp [hYdef])
    rw [h0, zero_add] at h
    rw [sum_add_distrib, h]
    simp only [hz, hact, Sum.elim_inl, if_pos hx, hYdef, wdeg_inl]
    ring
  · have h := hLdiv (Sum.inr y)
    rw [Fintype.sum_sum_type] at h
    have h0 : ∑ y', L s(Sum.inr y, Sum.inr y') = 0 :=
      sum_eq_zero fun y' _ => hLsupp _ (by simp [hYdef])
    rw [h0, add_zero] at h
    have h' : ∑ x, L s(Sum.inl x, Sum.inr y) = z (Sum.inr y) := by
      rw [← h]; exact sum_congr rfl fun x _ => by rw [Sym2.eq_swap]
    rw [sum_add_distrib, h']
    simp only [hz, hact, Sum.elim_inr, if_pos hy, hYdef, wdeg_inr]
    ring

end Realization.Slicing
