module

public import Decomp.Sector.Basic
public import ArcMarginals.Toolbox.Flow.MaxFlow

@[expose] public section

/-!
# Flows

* `flow_of_cuts`, `cut_of_flow`: a divergence is realized by a flow `|F| ≤ t M` if and only if the cuts allow it.
* `deletion`: deleting a part of small energy and restoring the degrees.
* `flow_of_walk`: flows from the walk, with the bound `C (j ‖b‖ + n ^ (B + D) ‖P ^ j b‖) Y`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Sector

open Finset Matrix Realization Realization.Slicing Toolbox Toolbox.Proofs Toolbox.Flow

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma sum_dv (F : α → β → ℝ) (f : α ⊕ β → ℝ) : ∑ x, f x * dv F x = ∑ x, ∑ y, F x y * (f (.inl x) - f (.inr y)) := by
  rw [Fintype.sum_sum_type]
  simp only [dv, Sum.elim_inl, Sum.elim_inr, mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm (f := fun y x => f (.inr y) * F x y), ← sub_eq_add_neg, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring

lemma sum_dv_zero (F : α → β → ℝ) : ∑ x, dv F x = 0 := by
  have := sum_dv F fun _ => 1
  simpa using this

lemma dv_add (F F' : α → β → ℝ) (x : α ⊕ β) : dv (fun x y => F x y + F' x y) x = dv F x + dv F' x := by
  rcases x with x | y <;> simp only [dv, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
  ring

/-- `|dv F| ≤ t` times the degree. -/
lemma abs_dv_le {F M : α → β → ℝ} {t C : ℝ} (t0 : 0 ≤ t) (h : ∀ x y, |F x y| ≤ t * M x y) (hr : ∀ x, ∑ y, M x y ≤ C)
    (hc : ∀ y, ∑ x, M x y ≤ C) (x : α ⊕ β) : |dv F x| ≤ t * C := by
  rcases x with x | y
  · simp only [dv, Sum.elim_inl]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => h x y).trans ?_)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hr x) t0
  · simp only [dv, Sum.elim_inr, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h x y).trans ?_)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hc y) t0

/-- The easy direction: a flow crosses a cut with at most its capacity. -/
lemma cut_of_flow {F M : α → β → ℝ} {t : ℝ} (h : ∀ x y, |F x y| ≤ t * M x y) (U : Finset (α ⊕ β)) :
    |∑ x, ind U x * dv F x| ≤ t * En M (ind U) := by
  rw [sum_dv, En, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  have hF := h x y
  rcases ind01 U (.inl x) with a | a <;> rcases ind01 U (.inr y) with b | b <;> rw [a, b]
  · simp
  · simpa using hF
  · simpa using hF
  · simp

lemma isWeight_symW {M : α → β → ℝ} (h : ∀ x y, 0 ≤ M x y) : IsWeight (univ.filter fun e => symW M e ≠ 0) (symW M) := by
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · induction e using Sym2.ind with
    | h u v => cases u <;> cases v <;> simp [h]
  · by_contra c; exact he (mem_filter.2 ⟨mem_univ _, c⟩)

lemma bip_symW (M : α → β → ℝ) (u v : α ⊕ β) (h : s(u, v) ∈ univ.filter fun e => symW M e ≠ 0) : (u.isLeft = true ↔ ¬ v.isLeft = true) := by
  have h' := (mem_filter.1 h).2
  rcases u with x | y <;> rcases v with x' | y' <;> simp at h' ⊢

lemma massIn_symW (M : α → β → ℝ) (I : Finset (α ⊕ β)) : massIn (symW M) I = ∑ x, ∑ y, ind I (.inl x) * ind I (.inr y) * M x y := by
  classical
  have e1 : massIn (symW M) I = ∑ e, restrictTo (symW M) I e := by
    unfold massIn restrictTo
    rw [sum_filter]
  have h := sum_sum_mk (f := restrictTo (symW M) I) (fun v => by rw [restrictTo_mk]; rcases v with x | y <;> simp)
  rw [e1]
  have e2 : ∑ u, ∑ v, restrictTo (symW M) I s(u, v) = 2 * ∑ x, ∑ y, ind I (.inl x) * ind I (.inr y) * M x y := by
    simp only [restrictTo_mk, Fintype.sum_sum_type, symW_ll, symW_rr, symW_lr, symW_rl, ite_self, sum_const_zero, zero_add, add_zero]
    rw [sum_comm (s := (univ : Finset β)), two_mul]
    congr 1 <;> refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_ <;>
      by_cases a : (.inl x : α ⊕ β) ∈ I <;> by_cases b : (.inr y : α ⊕ β) ∈ I <;> simp [ind, a, b]
  linarith

/-- **Flows and cuts.** -/
theorem flow_of_cuts {M : α → β → ℝ} (hM : ∀ x y, 0 ≤ M x y) {b : α ⊕ β → ℝ} (hb : ∑ x, b x = 0) {t : ℝ} (t0 : 0 ≤ t)
    (h : ∀ U : Finset (α ⊕ β), |∑ x, ind U x * b x| ≤ t * En M (ind U)) :
    ∃ F : α → β → ℝ, (∀ x y, |F x y| ≤ t * M x y) ∧ ∀ x, dv F x = b x := by
  classical
  set cp : α → β → ℝ := fun x y => 2 * t * M x y with hcp
  have cp0 : ∀ x y, 0 ≤ cp x y := fun x y => mul_nonneg (by linarith) (hM x y)
  set d : α ⊕ β → ℝ := fun v => t * wdeg (symW M) v + sg v * b v with hd
  have one : ∀ v, |b v| ≤ t * wdeg (symW M) v := by
    intro v
    have h1 := h {v}
    have e1 : ∑ x, ind {v} x * b x = b v := by simp [ind]
    rw [e1] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) t0)
    unfold En
    rcases v with x | y
    · rw [wdeg_inl, sum_eq_single x (fun x' _ ne => sum_eq_zero fun y _ => by simp [ind, ne]) (by simp)]
      exact sum_congr rfl fun y _ => by simp [ind]
    · rw [wdeg_inr]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single y (fun y' _ ne => by simp [ind, ne]) (by simp)]
      simp [ind]
  have d0 : ∀ v, 0 ≤ d v := fun v => by
    have h1 := one v
    have h2 : -|b v| ≤ sg v * b v := by
      have := neg_abs_le (sg v * b v)
      rwa [abs_mul, abs_sg, one_mul] at this
    simp only [hd]; linarith
  have split0 : ∑ x, b (.inl x) + ∑ y, b (.inr y) = 0 := by rwa [Fintype.sum_sum_type] at hb
  set T := ∑ x, ∑ y, M x y with hT
  have dl : ∑ x, d (.inl x) = t * T + ∑ x, b (.inl x) := by
    simp only [hd, sum_add_distrib, ← mul_sum, wdeg_inl, sg, Sum.elim_inl, one_mul, hT]
  have dr : ∑ y, d (.inr y) = t * T - ∑ y, b (.inr y) := by
    simp only [hd, sum_add_distrib, ← mul_sum, wdeg_inr, sg, Sum.elim_inr, neg_one_mul, sum_neg_distrib, hT]
    rw [sum_comm]; ring
  obtain ⟨-, mk⟩ := toolFlow (α ⊕ β) inferInstance inferInstance (univ.filter fun e => symW cp e ≠ 0) (fun v => v.isLeft = true) (symW cp) d
    (bip_symW cp) (isWeight_symW cp0) d0 (by
      simp only [Fintype.sum_sum_type]
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, if_true, Bool.false_eq_true, if_false, sum_const_zero, add_zero, zero_add]
      rw [dl, dr]; linarith)
  obtain ⟨W, hW, hWc, hWd⟩ := mk fun I => by
    have tot : ∑ v, d v = 2 * (t * T + ∑ x, b (.inl x)) := by rw [Fintype.sum_sum_type, dl, dr]; linarith
    set U : Finset (α ⊕ β) := univ.filter fun v => (v.isLeft = true ∧ v ∉ I) ∨ (v.isLeft = false ∧ v ∈ I) with hU
    have ul : ∀ x, ind U (.inl x) = 1 - ind I (.inl x) := fun x => by by_cases c : (.inl x : α ⊕ β) ∈ I <;> simp [ind, hU, c]
    have ur : ∀ y, ind U (.inr y) = ind I (.inr y) := fun y => by by_cases c : (.inr y : α ⊕ β) ∈ I <;> simp [ind, hU, c]
    have hcut := (abs_le.1 (h U)).1
    rw [Fintype.sum_sum_type] at hcut
    simp only [ul, ur, sub_mul, one_mul, sum_sub_distrib] at hcut
    have sI : ∑ v ∈ I, d v = ∑ v, ind I v * d v := by
      simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    have parts : ∑ v, ind I v * d v = t * (∑ x, ∑ y, (ind I (.inl x) + ind I (.inr y)) * M x y) + ∑ x, ind I (.inl x) * b (.inl x)
        - ∑ y, ind I (.inr y) * b (.inr y) := by
      rw [Fintype.sum_sum_type]
      simp only [hd, wdeg_inl, wdeg_inr, sg, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib, add_mul]
      have a1 : ∑ x, ind I (.inl x) * (t * ∑ y, M x y) = t * ∑ x, ∑ y, ind I (.inl x) * M x y := by
        simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have a2 : ∑ y, ind I (.inr y) * (t * ∑ x, M x y) = t * ∑ x, ∑ y, ind I (.inr y) * M x y := by
        rw [sum_comm]
        simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [a1, a2]; ring
    have id : ∑ x, ∑ y, (ind I (.inl x) + ind I (.inr y)) * M x y - T - 2 * ∑ x, ∑ y, ind I (.inl x) * ind I (.inr y) * M x y
        = - En M (ind U) := by
      simp only [hT, En, ul, ur, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rcases ind01 I (.inl x) with a | a <;> rcases ind01 I (.inr y) with c | c <;> rw [a, c] <;> ring
    have mI : massIn (symW cp) I = 2 * t * ∑ x, ∑ y, ind I (.inl x) * ind I (.inr y) * M x y := by
      rw [massIn_symW]
      simp only [hcp, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [sI, parts, tot, mI]
    have id' := congrArg (fun z => t * z) id
    beta_reduce at id'
    linarith
  have ne : ∀ u v, symW cp s(u, v) = 0 → W s(u, v) = 0 := fun u v c => le_antisymm (c ▸ hWc _) (hW.nonneg _)
  refine ⟨fun x y => W s(.inl x, .inr y) - t * M x y, fun x y => ?_, fun v => ?_⟩
  · have a := hW.nonneg s(.inl x, .inr y)
    have c := hWc s(.inl x, .inr y)
    simp only [symW_lr, hcp] at c
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hv := hWd v
    rcases v with x | y
    · have e : wdeg W (.inl x) = ∑ y, W s(.inl x, .inr y) := by
        unfold wdeg
        rw [Fintype.sum_sum_type, sum_eq_zero fun x' _ => ne _ _ (symW_ll _ _ _), zero_add]
      simp only [dv, Sum.elim_inl, sum_sub_distrib, ← mul_sum]
      rw [← e, hv]
      simp only [hd, wdeg_inl, sg, Sum.elim_inl]; ring
    · have e : wdeg W (.inr y) = ∑ x, W s(.inl x, .inr y) := by
        unfold wdeg
        rw [Fintype.sum_sum_type, sum_eq_zero fun y' (_ : y' ∈ univ) => ne (.inr y) (.inr y') (symW_rr _ _ _), add_zero]
        exact sum_congr rfl fun x _ => by rw [Sym2.eq_swap]
      simp only [dv, Sum.elim_inr, sum_sub_distrib, ← mul_sum]
      rw [← e, hv]
      simp only [hd, wdeg_inr, sg, Sum.elim_inr]; ring

/-- **Deletion** (Corollary 5.3 of the article): a part `Z ≤ Y` with `En Z ≤ η En Y` is deleted, and the degrees are restored by a relative change
of the remaining entries by at most `η / (1 - η)`. -/
theorem deletion {M Z : α → β → ℝ} (hZ : ∀ x y, 0 ≤ Z x y) (hZM : ∀ x y, Z x y ≤ M x y) {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1)
    (h : ∀ f, En Z f ≤ η * En M f) :
    ∃ M' : α → β → ℝ, (∀ x y, |M' x y - (M x y - Z x y)| ≤ η / (1 - η) * (M x y - Z x y)) ∧ (∀ x, ∑ y, M' x y = ∑ y, M x y) ∧
      ∀ y, ∑ x, M' x y = ∑ x, M x y := by
  have hd : 0 < 1 - η := by linarith
  set b : α ⊕ β → ℝ := Sum.elim (fun x => ∑ y, Z x y) (fun y => -∑ x, Z x y) with hb
  have hbZ : b = dv Z := rfl
  obtain ⟨F, hF, hFb⟩ := flow_of_cuts (M := fun x y => M x y - Z x y) (fun x y => sub_nonneg.2 (hZM x y)) (b := b) (by rw [hbZ]; exact sum_dv_zero Z)
    (t := η / (1 - η)) (div_nonneg h0 hd.le) fun U => by
      have e1 : |∑ x, ind U x * b x| ≤ 1 * En Z (ind U) := by
        rw [hbZ]; exact cut_of_flow (fun x y => by rw [one_mul, abs_of_nonneg (hZ x y)]) U
      have e2 : En (fun x y => M x y - Z x y) (ind U) = En M (ind U) - En Z (ind U) := by
        simp only [En, sub_mul, sum_sub_distrib]
      rw [e2]
      have e3 := h (ind U)
      rw [one_mul] at e1
      refine e1.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith
  refine ⟨fun x y => M x y - Z x y + F x y, fun x y => by rw [add_sub_cancel_left]; exact hF x y, fun x => ?_, fun y => ?_⟩
  · have := hFb (.inl x)
    simp only [hb, dv, Sum.elim_inl] at this
    rw [sum_add_distrib, sum_sub_distrib, this]; ring
  · have := hFb (.inr y)
    simp only [hb, dv, Sum.elim_inr, neg_inj] at this
    rw [sum_add_distrib, sum_sub_distrib, this]; ring

/-! ## Flows from the walk -/

lemma wdeg_one {Y : α → β → ℝ} (hY : Bistochastic₂ Y) (v : α ⊕ β) : wdeg (symW Y) v = 1 := by
  rcases v with x | y
  · rw [wdeg_inl]; exact hY.row x
  · rw [wdeg_inr]; exact hY.col y

lemma iterP_eq {Y : α → β → ℝ} (hY : Bistochastic₂ Y) (j : ℕ) (f : α ⊕ β → ℝ) : iterP (walkOf (symW Y)) j f = (Mw Y ^ j) *ᵥ f := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]; rfl
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih]
    funext u
    change ∑ v, symW Y s(u, v) / wdeg (symW Y) u * _ = ∑ v, placeWalk Y u v * _
    rw [wdeg_one hY]
    simp only [div_one]; rfl

/-- The walk does not increase the uniform norm. -/
lemma walk_contract {Y : α → β → ℝ} (hY : Bistochastic₂ Y) (j : ℕ) {f : α ⊕ β → ℝ} {m : ℝ} (h : ∀ x, |f x| ≤ m) (x : α ⊕ β) :
    |((Mw Y ^ j) *ᵥ f) x| ≤ m := by
  change |∑ y, (Mw Y ^ j) x y * f y| ≤ m
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y, |(Mw Y ^ j) x y * f y| ≤ ∑ y, (Mw Y ^ j) x y * m := sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (Mpow_nonneg hY j x y)]
        exact mul_le_mul_of_nonneg_left (h y) (Mpow_nonneg hY j x y)
    _ = m := by rw [← sum_mul, Mpow_row hY, one_mul]

/-- **Flows from the walk** (Lemma 5.4 of the article). -/
theorem flow_of_walk {a B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D) {nn : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) {Y : α → β → ℝ} (h : IsWeakSector a B D nn n Y)
    {b : α ⊕ β → ℝ} (hb : ∑ x, b x = 0) (j : ℕ) {K₁ K₂ : ℝ} (h1 : ∀ x, |b x| ≤ K₁) (h2 : ∀ x, |((Mw Y ^ j) *ᵥ b) x| ≤ K₂)
    (k1 : 0 ≤ K₁) (k2 : 0 ≤ K₂) :
    ∃ F : α → β → ℝ, (∀ x y, |F x y| ≤ 16 * (2 : ℝ) ^ (B / D) * (j * K₁ + (n : ℝ) ^ (B + D) * K₂) * Y x y) ∧ ∀ x, dv F x = b x := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set N : ℕ := ⌈(n : ℝ) ^ D⌉₊ with hN
  have hD1 : (1 : ℝ) ≤ (n : ℝ) ^ D := Real.one_le_rpow hn1 hD.le
  have hND : (n : ℝ) ^ D ≤ N := Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 2 * (n : ℝ) ^ D := by
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hn0.le D)
    linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hBD : 0 ≤ B / D := div_nonneg hB hD.le
  have hw := wdeg_one h.bisto
  have hgap : HasGap (symW Y) ((N : ℝ) ^ (-(B / D))) := by
    intro g
    obtain ⟨m, hm⟩ := h.gap g
    refine ⟨m, ?_⟩
    rw [energy_symW Y (isWeight_symW h.bisto.nonneg)]
    refine le_trans ?_ hm
    simp only [hw, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hND (neg_nonpos.2 hBD)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hn0.le]
    congr 1
    field_simp
  obtain ⟨L, -, hdiv, hL⟩ := diffusion_core (C₂ := 1) hN1 hBD zero_le_one (isWeight_symW h.bisto.nonneg) (σ := sg) (z := fun v => sg v * b v)
    (fun v => by rcases v with x | y <;> simp [sg])
    (fun u v huv => by have := bip_symW Y u v huv; rcases u with x | y <;> rcases v with x' | y' <;> simp [sg] at this ⊢)
    (fun v hv => by rw [hw] at hv; exact absurd hv one_ne_zero) hgap
    (fun v _ => by
      simp only [hw, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul]
      exact h.size.trans (Real.exp_le_exp.2 hND))
    (by rw [← hb]; exact sum_congr rfl fun v _ => by rw [← mul_assoc, sg_sq, one_mul]) j
  have hf : (fun w => sg w * (sg w * b w) / wdeg (symW Y) w) = b := by
    funext w; rw [hw, div_one, ← mul_assoc, sg_sq, one_mul]
  have key := hL (fun i => if i = j then K₂ else K₁) (fun i _ => by split_ifs <;> assumption) (fun i _ v => by
    rw [hf, iterP_eq h.bisto]
    split_ifs with c
    · subst c; exact h2 v
    · exact walk_contract h.bisto i h1 v)
  have s1 : ∑ i ∈ range j, (if i = j then K₂ else K₁) = j * K₁ := by
    rw [sum_congr rfl fun i hi => if_neg (mem_range.1 hi).ne, sum_const, card_range, nsmul_eq_mul]
  have pw : (N : ℝ) ^ (B / D + 1) ≤ 2 * (2 : ℝ) ^ (B / D) * (n : ℝ) ^ (B + D) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le, Real.rpow_add two_pos, Real.rpow_one]
    rw [show D * (B / D + 1) = B + D by field_simp]
    ring
  have two1 : (1 : ℝ) ≤ (2 : ℝ) ^ (B / D) := Real.one_le_rpow one_le_two hBD
  refine ⟨fun x y => L s(.inl x, .inr y), fun x y => ?_, fun v => ?_⟩
  · refine (key s(.inl x, .inr y)).trans ?_
    simp only [s1, if_true, symW_lr]
    have a1 : (1 + 3) * (N : ℝ) ^ (B / D + 1) * K₂ ≤ 8 * (2 : ℝ) ^ (B / D) * ((n : ℝ) ^ (B + D) * K₂) := by
      have := mul_le_mul_of_nonneg_right pw k2
      linarith
    have a2 : (j : ℝ) * K₁ ≤ 8 * (2 : ℝ) ^ (B / D) * (j * K₁) := by
      refine le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) k1) (by linarith)
    have := mul_le_mul_of_nonneg_left (add_le_add a2 a1) (show 0 ≤ 2 * Y x y by linarith [h.bisto.nonneg x y])
    refine this.trans (le_of_eq ?_)
    ring
  · have hv := hdiv v
    rw [Fintype.sum_sum_type] at hv
    have off : ∀ u w, symW Y s(u, w) = 0 → L s(u, w) = 0 := fun u w c => by
      have := key s(u, w)
      rw [c] at this
      simpa using this
    rcases v with x | y
    · rw [sum_eq_zero fun x' _ => off _ _ (symW_ll _ _ _), zero_add] at hv
      simp only [dv, Sum.elim_inl, hv, sg, one_mul]
    · rw [sum_eq_zero (s := (univ : Finset β)) fun y' _ => off _ _ (symW_rr _ _ _), add_zero] at hv
      simp only [dv, Sum.elim_inr]
      have e : ∑ x, L s(.inl x, .inr y) = ∑ x, L s(.inr y, .inl x) := sum_congr rfl fun x _ => by rw [Sym2.eq_swap]
      rw [e, hv]
      simp [sg]

end Decomp.Sector
