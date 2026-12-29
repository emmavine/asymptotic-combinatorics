module

public import Decomp.Large.Near

@[expose] public section

/-!
# Norm of a relation with small density on all subsets

If every pair of subsets `A, B` of `S, T` has at most `ρ (|A| + |B|)` entries, the vertices can be removed one after another with at most `2 ρ`
entries at each step. So the bilinear form is at most `√(2 ρ Δ) (‖f‖² + ‖g‖²)`, where `Δ` bounds the degrees.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Large

open Finset Realization Decomp.Thin Decomp.Extract

/-- The bound to be proved by induction. -/
def Peelable {α β : Type} (N : α → β → Prop) (ρ s : ℝ) (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ) : Prop :=
  ∑ x ∈ A, ∑ y ∈ B, ones N x y * (|f x| * |g y|) ≤ ρ * s * (∑ x ∈ A, f x ^ 2 + ∑ y ∈ B, g y ^ 2) +
    s⁻¹ / 2 * (∑ x ∈ A, (∑ y ∈ B, ones N x y) * f x ^ 2 + ∑ y ∈ B, (∑ x ∈ A, ones N x y) * g y ^ 2)

lemma Peelable.swap {α β : Type} {N : α → β → Prop} {ρ s : ℝ} {A : Finset α} {B : Finset β} {f : α → ℝ} {g : β → ℝ}
    (h : Peelable (fun y x => N x y) ρ s B A g f) : Peelable N ρ s A B f g := by
  unfold Peelable at h ⊢
  have e : ∀ x y, ones (fun y x => N x y) y x = ones N x y := fun _ _ => rfl
  simp only [e] at h
  rw [sum_comm]
  calc _ = ∑ y ∈ B, ∑ x ∈ A, ones N x y * (|g y| * |f x|) := sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ _ := h
    _ = _ := by ring

lemma peel_step {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {N : α → β → Prop} {ρ s : ℝ} (hs : 0 < s) {A : Finset α} {B : Finset β} {f : α → ℝ} {g : β → ℝ} {x : α} (hx : x ∈ A)
    (hd : ∑ y ∈ B, ones N x y ≤ 2 * ρ) (ih : Peelable N ρ s (A.erase x) B f g) : Peelable N ρ s A B f g := by
  unfold Peelable at ih ⊢
  have si : 0 < s⁻¹ := inv_pos.2 hs
  have a1 := add_sum_erase A (fun x => ∑ y ∈ B, ones N x y * (|f x| * |g y|)) hx
  have a2 := add_sum_erase A (fun x => f x ^ 2) hx
  have a3 := add_sum_erase A (fun x => (∑ y ∈ B, ones N x y) * f x ^ 2) hx
  have a4 : ∑ y ∈ B, (∑ x ∈ A, ones N x y) * g y ^ 2 = ∑ y ∈ B, ones N x y * g y ^ 2 + ∑ y ∈ B, (∑ x ∈ A.erase x, ones N x y) * g y ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_mul, add_sum_erase A (fun x => ones N x y) hx]
  beta_reduce at a1 a2 a3
  have h1 : ∑ y ∈ B, ones N x y * (|f x| * |g y|) ≤ s / 2 * (∑ y ∈ B, ones N x y) * f x ^ 2 + s⁻¹ / 2 * ∑ y ∈ B, ones N x y * g y ^ 2 := by
    rw [mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h2 : |f x| * |g y| ≤ s / 2 * f x ^ 2 + s⁻¹ / 2 * g y ^ 2 := by
      have h3 : 0 ≤ s⁻¹ * (s * |f x| - |g y|) ^ 2 := mul_nonneg si.le (sq_nonneg _)
      have h4 : s⁻¹ * (s * |f x| - |g y|) ^ 2 = s * |f x| ^ 2 - 2 * (|f x| * |g y|) + s⁻¹ * |g y| ^ 2 := by field_simp; ring
      rw [h4, sq_abs, sq_abs] at h3
      linarith
    have := mul_le_mul_of_nonneg_left h2 (ones_nonneg N x y)
    linarith
  have h5 : s / 2 * (∑ y ∈ B, ones N x y) * f x ^ 2 ≤ ρ * s * f x ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); nlinarith
  have h6 : 0 ≤ s⁻¹ / 2 * ((∑ y ∈ B, ones N x y) * f x ^ 2) := by
    have : 0 ≤ ∑ y ∈ B, ones N x y := sum_nonneg fun _ _ => ones_nonneg _ _ _
    positivity
  rw [← a1, ← a2, ← a3, a4]
  linarith

lemma peelable {ρ s : ℝ} (hs : 0 < s) : ∀ (n : ℕ) {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (N : α → β → Prop) (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ),
    #A + #B = n → (∀ A' ⊆ A, ∀ B' ⊆ B, ∑ x ∈ A', ∑ y ∈ B', ones N x y ≤ ρ * (#A' + #B')) → Peelable N ρ s A B f g := by
  intro n
  induction n with
  | zero =>
    intro α β _ _ _ _ N A B f g h _
    have h1 : A = ∅ := card_eq_zero.1 (by omega)
    have h2 : B = ∅ := card_eq_zero.1 (by omega)
    subst h1; subst h2; simp [Peelable]
  | succ n ih =>
    intro α β _ _ _ _ N A B f g h hd
    by_cases c : ∃ x ∈ A, ∑ y ∈ B, ones N x y ≤ 2 * ρ
    · obtain ⟨x, hx, hx2⟩ := c
      refine peel_step hs hx hx2 (ih N _ B f g ?_ fun A' hA' B' hB' => hd A' (hA'.trans (erase_subset _ _)) B' hB')
      rw [card_erase_of_mem hx]; have := card_pos.2 ⟨x, hx⟩; omega
    by_cases c' : ∃ y ∈ B, ∑ x ∈ A, ones N x y ≤ 2 * ρ
    · obtain ⟨y, hy, hy2⟩ := c'
      refine Peelable.swap (peel_step hs hy hy2 (ih (fun y x => N x y) _ A g f ?_ fun B' hB' A' hA' => ?_))
      · rw [card_erase_of_mem hy]; have := card_pos.2 ⟨y, hy⟩; omega
      · rw [sum_comm, add_comm (#B' : ℝ)]; exact hd A' hA' B' (hB'.trans (erase_subset _ _))
    · exfalso
      push Not at c c'
      have h1 := hd A subset_rfl B subset_rfl
      have h2 : ∑ x ∈ A, 2 * ρ ≤ ∑ x ∈ A, ∑ y ∈ B, ones N x y := sum_le_sum fun x hx => (c x hx).le
      have h3 : ∑ y ∈ B, 2 * ρ ≤ ∑ y ∈ B, ∑ x ∈ A, ones N x y := sum_le_sum fun x hx => (c' x hx).le
      have h4 : (∑ x ∈ A, 2 * ρ) + ∑ y ∈ B, 2 * ρ < (∑ x ∈ A, ∑ y ∈ B, ones N x y) + ∑ y ∈ B, ∑ x ∈ A, ones N x y := by
        rcases Nat.eq_zero_or_pos #A with a | a
        · refine add_lt_add_of_le_of_lt h2 (sum_lt_sum_of_nonempty (card_pos.1 (by omega)) c')
        · exact add_lt_add_of_lt_of_le (sum_lt_sum_of_nonempty (card_pos.1 a) c) h3
      rw [sum_comm (s := B)] at h4
      simp only [sum_const, nsmul_eq_mul] at h4
      linarith

/-- **The norm.** -/
theorem dense_norm {V : Type} [Fintype V] [DecidableEq V] (N : V → V → Prop) {S T : Finset V} {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hd : ∀ A ⊆ S, ∀ B ⊆ T, ∑ x ∈ A, ∑ y ∈ B, ones N x y ≤ ρ * (#A + #B)) (hr : ∀ x ∈ S, ∑ y ∈ T, ones N x y ≤ Δ) (hc : ∀ y ∈ T, ∑ x ∈ S, ones N x y ≤ Δ) (f g : V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ T, ones N x y * (|f x| * |g y|) ≤ √(2 * ρ * Δ) * (∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2) := by
  set s := √(Δ / (2 * ρ)) with hsd
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have h1 := peelable s0 _ N S T f g rfl hd
  unfold Peelable at h1
  have h2 : ∑ x ∈ S, (∑ y ∈ T, ones N x y) * f x ^ 2 ≤ Δ * ∑ x ∈ S, f x ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hr x hx) (sq_nonneg _)
  have h3 : ∑ y ∈ T, (∑ x ∈ S, ones N x y) * g y ^ 2 ≤ Δ * ∑ y ∈ T, g y ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hc x hx) (sq_nonneg _)
  have si : 0 < s⁻¹ := inv_pos.2 s0
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : 0 ≤ s⁻¹ / 2)
  set Q := ∑ x ∈ S, f x ^ 2 + ∑ y ∈ T, g y ^ 2 with hQ
  have ss : s * s = Δ / (2 * ρ) := Real.mul_self_sqrt (by positivity)
  have e1 : ρ * s = √(2 * ρ * Δ) / 2 := by
    have : √(2 * ρ * Δ) = 2 * ρ * s := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have : 2 * ρ * s * (2 * ρ * s) = 4 * ρ ^ 2 * (s * s) := by ring
      rw [this, ss]; field_simp; ring
    rw [this]; ring
  have e2 : s⁻¹ / 2 * Δ = √(2 * ρ * Δ) / 2 := by
    rw [← e1]
    have : s⁻¹ = 2 * ρ * s / Δ := by
      rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (by positivity)]
      calc s * (2 * ρ * s) = 2 * ρ * (s * s) := by ring
        _ = Δ := by rw [ss]; field_simp
    rw [this]; field_simp
  calc _ ≤ ρ * s * Q + s⁻¹ / 2 * (Δ * ∑ x ∈ S, f x ^ 2 + Δ * ∑ y ∈ T, g y ^ 2) := h1.trans (by linarith)
    _ = ρ * s * Q + s⁻¹ / 2 * Δ * Q := by rw [hQ]; ring
    _ = _ := by rw [e1, e2]; ring

end Decomp.Large
