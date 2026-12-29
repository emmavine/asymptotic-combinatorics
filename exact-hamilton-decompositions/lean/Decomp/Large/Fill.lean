module

public import Decomp.Large.Split
public import Decomp.Sector.Flow

@[expose] public section

/-!
# Flows from a gap, and exact degrees

* `cuts_of_gap`, `flow_of_gap`: small divergences are carried by a small flow, as soon as there is a gap.
* `fill`: in a bipartite relation with a gap and nearly constant degrees, there is a subrelation with prescribed, nearly constant degrees.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Sector Decomp.Thin Decomp.Extract

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A gap for a nonnegative matrix, as a Poincaré inequality. -/
def Gap (M : α → β → ℝ) (γ : ℝ) : Prop := ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, γ * ∑ x, (f x - m) ^ 2 ≤ En M f

lemma min_card_le {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) (m : ℝ) :
    min (#U : ℝ) #Uᶜ ≤ 2 * ∑ x, ((if x ∈ U then (1 : ℝ) else 0) - m) ^ 2 := by
  have e : ∑ x, ((if x ∈ U then (1 : ℝ) else 0) - m) ^ 2 = #U * (1 - m) ^ 2 + #Uᶜ * m ^ 2 := by
    rw [← sum_add_sum_compl U]
    congr 1
    · rw [sum_congr rfl fun x hx => by rw [if_pos hx], sum_const, nsmul_eq_mul]
    · rw [sum_congr rfl fun x hx => by rw [if_neg (mem_compl.1 hx), zero_sub, neg_sq], sum_const, nsmul_eq_mul]
  rw [e]
  have u0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
  have v0 : (0 : ℝ) ≤ #Uᶜ := Nat.cast_nonneg _
  set u := (#U : ℝ)
  set v := (#Uᶜ : ℝ)
  have h1 : min u v * (1 - m) ^ 2 ≤ u * (1 - m) ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min u v * m ^ 2 ≤ v * m ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h3 : 0 ≤ min u v := le_min u0 v0
  have h4 : 1 ≤ 2 * ((1 - m) ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (1 - 2 * m)]
  have h5 := mul_le_mul_of_nonneg_left h4 h3
  linarith

lemma cuts_of_gap {M : α → β → ℝ} {γ κ : ℝ} (hγ : 0 < γ) (h : Gap M γ) {b : α ⊕ β → ℝ} (hb : ∑ x, b x = 0) (hκ : 0 ≤ κ) (hbκ : ∀ x, |b x| ≤ κ) (U : Finset (α ⊕ β)) :
    |∑ x, ind U x * b x| ≤ 2 * κ / γ * En M (ind U) := by
  obtain ⟨m, hm⟩ := h (ind U)
  have h1 : ∑ x, ind U x * b x = ∑ x ∈ U, b x := by simp only [ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have h2 : |∑ x ∈ U, b x| ≤ κ * #U := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ κ fun x _ => hbκ x).trans (le_of_eq ?_)); rw [nsmul_eq_mul]; ring
  have h3 : |∑ x ∈ U, b x| ≤ κ * #Uᶜ := by
    have e : ∑ x ∈ U, b x = -∑ x ∈ Uᶜ, b x := by have := sum_add_sum_compl U b; linarith
    rw [e, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ κ fun x _ => hbκ x).trans (le_of_eq ?_)); rw [nsmul_eq_mul]; ring
  have h4 : |∑ x ∈ U, b x| ≤ κ * min (#U : ℝ) #Uᶜ := by
    rcases min_choice (#U : ℝ) #Uᶜ with c | c <;> rw [c] <;> assumption
  have h5 := min_card_le U m
  rw [h1]
  refine h4.trans ?_
  have h6 : γ * min (#U : ℝ) #Uᶜ ≤ 2 * En M (ind U) := by
    have h7 := mul_le_mul_of_nonneg_left h5 hγ.le
    have h8 : γ * ∑ x, ((if x ∈ U then (1 : ℝ) else 0) - m) ^ 2 ≤ En M (ind U) := hm
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
  nlinarith

/-- **Flows from a gap.** -/
lemma flow_of_gap {M : α → β → ℝ} (hM : ∀ x y, 0 ≤ M x y) {γ κ : ℝ} (hγ : 0 < γ) (h : Gap M γ) {b : α ⊕ β → ℝ} (hb : ∑ x, b x = 0) (hκ : 0 ≤ κ) (hbκ : ∀ x, |b x| ≤ κ) :
    ∃ F : α → β → ℝ, (∀ x y, |F x y| ≤ 2 * κ / γ * M x y) ∧ (∀ x, ∑ y, F x y = b (.inl x)) ∧ ∀ y, ∑ x, F x y = -b (.inr y) := by
  obtain ⟨F, h1, h2⟩ := flow_of_cuts hM hb (by positivity) (cuts_of_gap hγ h hb hκ hbκ)
  exact ⟨F, h1, fun x => h2 (.inl x), fun y => by have := h2 (.inr y); simp only [dv, Sum.elim_inr] at this; linarith⟩

/-- **Prescribed degrees.** -/
theorem fill {H : α → β → Prop} {γ θ : ℝ} (hγ : 0 < γ) (h : Gap (ones H) γ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2) (r : α → ℕ) (c : β → ℕ) (hrc : ∑ x, r x = ∑ y, c y)
    (hr : ∀ x, |(r x : ℝ) - θ * ∑ y, ones H x y| ≤ θ * γ / 2) (hc : ∀ y, |(c y : ℝ) - θ * ∑ x, ones H x y| ≤ θ * γ / 2) :
    ∃ R : α → β → Prop, (∀ x y, R x y → H x y) ∧ (∀ x, ∑ y, ones R x y = r x) ∧ ∀ y, ∑ x, ones R x y = c y := by
  obtain ⟨F, h1, h2, h3⟩ := flow_of_gap (ones_nonneg H) hγ h
    (b := Sum.elim (fun x => (r x : ℝ) - θ * ∑ y, ones H x y) fun y => -((c y : ℝ) - θ * ∑ x, ones H x y)) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, sum_sub_distrib, ← mul_sum]
      rw [sum_comm (f := fun x y => ones H x y)]
      have : (∑ x, (r x : ℝ)) = ∑ y, (c y : ℝ) := by exact_mod_cast hrc
      rw [this]; ring) (by positivity : 0 ≤ θ * γ / 2) (by
      rintro (x | y)
      · exact hr x
      · simp only [Sum.elim_inr, abs_neg]; exact hc y)
  have e : 2 * (θ * γ / 2) / γ = θ := by field_simp
  rw [e] at h1
  obtain ⟨R, r1, -, r3, r4⟩ := integral_matrix (fun x y => θ * ones H x y + F x y) r c (fun x y => by have := (abs_le.1 (h1 x y)).1; linarith)
    (fun x y => by
      have h4 := (abs_le.1 (h1 x y)).2
      have h5 := mul_le_mul_of_nonneg_left (ones_le H x y) θ0
      linarith) (fun x => by rw [sum_add_distrib, ← mul_sum, h2]; simp) (fun y => by rw [sum_add_distrib, ← mul_sum, h3]; simp)
  refine ⟨R, fun x y hxy => ?_, r3, r4⟩
  by_contra c'
  refine r1 x y hxy ?_
  have h4 := h1 x y
  rw [ones_not c', mul_zero] at h4
  rw [ones_not c', mul_zero, zero_add]
  exact abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _))

/-- A gap is stable under small perturbations. -/
lemma Gap.perturb {M M' : α → β → ℝ} {γ δ : ℝ} (h : Gap M γ) (hd : ∀ f : α ⊕ β → ℝ, En M f - δ * ∑ x, f x ^ 2 ≤ En M' f) : Gap M' (γ - δ) := by
  intro f
  obtain ⟨m, hm⟩ := h f
  refine ⟨m, ?_⟩
  have h1 := hd fun x => f x - m
  rw [En_shift, En_shift] at h1
  rw [sub_mul]; linarith

end Decomp.Large
