module

public import Decomp.Sector.Slow

@[expose] public section

/-!
# Relative comparison of energies

`energy_compare`: a signed matrix `M` which is small in the operator norm, and small on the slow functions relatively to the energy
of `Y`, is small relatively to the energy of `Y` on all functions.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Thin

open Finset Matrix Realization Realization.Slicing Decomp.Sector

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y M : α → β → ℝ}

/-- `H_x(u) = ∑_y M_xy (u_x - u_y)` at all places. -/
def lap (M : α → β → ℝ) (u : α ⊕ β → ℝ) : α ⊕ β → ℝ :=
  Sum.elim (fun x => ∑ y, M x y * (u (.inl x) - u (.inr y))) fun y => ∑ x, M x y * (u (.inr y) - u (.inl x))

/-- The mixed term. -/
lemma cross_eq (M : α → β → ℝ) (u v : α ⊕ β → ℝ) :
    ∑ x, ∑ y, M x y * ((u (.inl x) - u (.inr y)) * (v (.inl x) - v (.inr y))) = ∑ z, v z * lap M u z := by
  rw [Fintype.sum_sum_type]
  simp only [lap, Sum.elim_inl, Sum.elim_inr, mul_sum]
  rw [sum_comm (s := (univ : Finset β)), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

lemma En_add (M : α → β → ℝ) (u v : α ⊕ β → ℝ) : En M (fun z => u z + v z) = En M u + En M v + 2 * ∑ z, v z * lap M u z := by
  rw [← cross_eq]
  simp only [En, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- `lap Y u = (I - P) u`. -/
lemma lap_walk (hY : Bistochastic₂ Y) (u : α ⊕ β → ℝ) (z : α ⊕ β) : lap Y u z = u z - app (placeWalk Y) u z := by
  rcases z with x | y
  · simp only [lap, Sum.elim_inl, app, Fintype.sum_sum_type, placeWalk, symW_ll, symW_lr, zero_mul, sum_const_zero, zero_add, mul_sub,
      sum_sub_distrib, ← sum_mul, hY.row, one_mul]
  · simp only [lap, Sum.elim_inr, app, Fintype.sum_sum_type, placeWalk, symW_rr, symW_rl, zero_mul, sum_const_zero, add_zero, mul_sub,
      sum_sub_distrib, ← sum_mul, hY.col, one_mul]

lemma En_eq_lap (M : α → β → ℝ) (u : α ⊕ β → ℝ) : En M u = ∑ z, u z * lap M u z := by
  rw [← cross_eq]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- The energy is additive on the slow functions and their orthogonal complement. -/
lemma En_split (hY : Bistochastic₂ Y) {θ : ℝ} (θ0 : 0 ≤ θ) {u v : α ⊕ β → ℝ} (hu : u ∈ slowSpace (placeWalk Y) θ)
    (hv : ∀ w ∈ slowSpace (placeWalk Y) θ, ∑ x, v x * w x = 0) :
    En Y (fun z => u z + v z) = En Y u + En Y v ∧ (1 - θ) * ∑ z, v z ^ 2 ≤ En Y v := by
  have S := slow_slowSpace (placeWalk Y) (fun x y => pw_symm x y) θ0
  constructor
  · rw [En_add]
    simp only [lap_walk hY, mul_sub, sum_sub_distrib]
    rw [hv u hu, hv _ (S.stable u hu)]; ring
  · rw [En_eq_lap]
    simp only [lap_walk hY, mul_sub, sum_sub_distrib, ← sq]
    have := S.fast v hv
    linarith

/-- The form of a matrix with small norm and small degrees. -/
lemma En_small {b d : ℝ} (b0 : 0 ≤ b) (hn : LocalNormLE M univ univ b) (hr : ∀ x, |∑ y, M x y| ≤ d) (hc : ∀ y, |∑ x, M x y| ≤ d)
    (v : α ⊕ β → ℝ) : |En M v| ≤ (d + b) * ∑ z, v z ^ 2 := by
  set X := ∑ x, v (.inl x) ^ 2 with hX
  set Z := ∑ y, v (.inr y) ^ 2 with hZ
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have Z0 : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := hn (fun x => v (.inl x)) fun y => v (.inr y)
  set c := ∑ x, ∑ y, M x y * v (.inl x) * v (.inr y) with hcdef
  have h2 : |c| ≤ b * (X + Z) / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine h1.trans ?_
    nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (X - Z))]
  have e : En M v = ∑ x, (∑ y, M x y) * v (.inl x) ^ 2 + ∑ y, (∑ x, M x y) * v (.inr y) ^ 2 - 2 * c := by
    simp only [En, hcdef, sum_mul, mul_sum]
    rw [sum_comm (s := (univ : Finset β)), ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have d1 : |∑ x, (∑ y, M x y) * v (.inl x) ^ 2| ≤ d * X := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (v (.inl x)))]
    exact mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
  have d2 : |∑ y, (∑ x, M x y) * v (.inr y) ^ 2| ≤ d * Z := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (v (.inr x)))]
    exact mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
  rw [e, Fintype.sum_sum_type, ← hX, ← hZ]
  rw [abs_le] at *
  constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, h2.1, h2.2]

/-- **Relative comparison.** -/
theorem energy_compare (hY : Bistochastic₂ Y) {b d e₁ l : ℝ} (b0 : 0 ≤ b) (d0 : 0 ≤ d) (e0 : 0 ≤ e₁) (l0 : 0 < l) (hn : LocalNormLE M univ univ b)
    (hr : ∀ x, |∑ y, M x y| ≤ d) (hc : ∀ y, |∑ x, M x y| ≤ d)
    (s1 : ∀ u ∈ slowSpace (placeWalk Y) (1 / 2), ∑ x, u x = 0 → |En M u| ≤ e₁ * En Y u)
    (s2 : ∀ u ∈ slowSpace (placeWalk Y) (1 / 2), ∑ x, u x = 0 → ∑ z, lap M u z ^ 2 ≤ l ^ 2 * En Y u) (f : α ⊕ β → ℝ) :
    |En M f| ≤ (e₁ + 2 * (d + b) + 2 * l) * En Y f := by
  obtain ⟨g, hg, v, hfv, -, hv⟩ := decompose (slowSpace (placeWalk Y) (1 / 2)) (fun _ => 1) f (fun _ => Or.inr rfl) fun _ h => absurd h one_ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ x, (g x - m) = 0 := by
    rcases isEmpty_or_nonempty (α ⊕ β) with he | he
    · exact ⟨0, by simp⟩
    · refine ⟨(∑ x, g x) / Fintype.card (α ⊕ β), ?_⟩
      have : (Fintype.card (α ⊕ β) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  obtain ⟨E⟩ := exists_basis Y
  set u : α ⊕ β → ℝ := fun x => g x - m with hu
  have hu' : u ∈ slowSpace (placeWalk Y) (1 / 2) := Submodule.sub_mem _ hg (E.const_mem hY (by norm_num) m)
  have fe : ∀ N : α → β → ℝ, En N f = En N fun z => u z + v z := fun N => En_congr fun x y => by
    rw [hfv, hfv]; simp only [hu]; ring
  obtain ⟨a1, a2⟩ := En_split hY (by norm_num : (0 : ℝ) ≤ 1 / 2) hu' hv
  have Eu := En_nonneg hY.nonneg u
  have Ev := En_nonneg hY.nonneg v
  have b1 := s1 u hu' hm
  have b2 := s2 u hu' hm
  have b3 := En_small b0 hn hr hc v
  have b4 : |2 * ∑ z, v z * lap M u z| ≤ l * ∑ z, v z ^ 2 + l⁻¹ * ∑ z, lap M u z ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_le]
    have e1 : l * v z ^ 2 + l⁻¹ * lap M u z ^ 2 - 2 * (v z * lap M u z) = l⁻¹ * (l * v z - lap M u z) ^ 2 := by field_simp; ring
    have e2 : l * v z ^ 2 + l⁻¹ * lap M u z ^ 2 + 2 * (v z * lap M u z) = l⁻¹ * (l * v z + lap M u z) ^ 2 := by field_simp; ring
    have p1 := mul_nonneg (inv_pos.2 l0).le (sq_nonneg (l * v z - lap M u z))
    have p2 := mul_nonneg (inv_pos.2 l0).le (sq_nonneg (l * v z + lap M u z))
    constructor <;> linarith
  have b5 : l⁻¹ * ∑ z, lap M u z ^ 2 ≤ l * En Y u := by
    refine (mul_le_mul_of_nonneg_left b2 (inv_pos.2 l0).le).trans (le_of_eq ?_)
    field_simp
  have b6 : ∑ z, v z ^ 2 ≤ 2 * En Y v := by linarith
  have b7 := mul_le_mul_of_nonneg_left b6 l0.le
  have b8 := mul_le_mul_of_nonneg_left b6 (add_nonneg d0 b0)
  have q1 := mul_nonneg e0 Ev
  have q2 := mul_nonneg (add_nonneg d0 b0) Eu
  have q3 := mul_nonneg l0.le Eu
  rw [fe M, fe Y, En_add, a1]
  rw [abs_le] at *
  constructor <;> nlinarith [b1.1, b1.2, b3.1, b3.2, b4.1, b4.2]

end Decomp.Thin
