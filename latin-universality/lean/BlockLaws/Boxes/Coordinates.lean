module

public import BlockLaws.Boxes.Contract

@[expose] public section

namespace BlockLaws.Boxes

noncomputable section

variable {n i j k : ℕ} {ℓ : Period i j k}

theorem start_distance (h : GoodPeriod ℓ) (a y : Target i j k) (b : Block 1 i j k) :
    |(start ℓ a y b : ℝ) - y b| ≤ peak ℓ := by
  obtain ⟨hl,hu⟩ := remainder_bounds h b (y b - a b)
  have hh := le_peak ℓ b
  rw [start,Int.cast_sub,abs_le]
  constructor
  · have hh' : (((y b-a b) % (ℓ b:ℤ) : ℤ):ℝ) ≤ peak ℓ := by
      exact_mod_cast (show (y b-a b) % (ℓ b:ℤ) ≤ (peak ℓ:ℤ) by omega)
    linarith
  · have hh' : 0 ≤ (((y b-a b) % (ℓ b:ℤ) : ℤ):ℝ) := by exact_mod_cast hl
    linarith [Nat.cast_nonneg (α := ℝ) (peak ℓ)]

theorem start_vector (hn : 0 < n) (h : GoodPeriod ℓ) (l : Mark 1)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (a y : Target i j k) (b : Block 1 i j k) :
    |(deltaVec n l s t u (start ℓ a y) - deltaVec n l s t u y) b| ≤ (peak ℓ:ℝ)/n := by
  simp only [Pi.sub_apply,deltaVec,← sub_div,sub_sub_sub_cancel_right,abs_div]
  rw [abs_of_pos (by exact_mod_cast hn : 0 < (n:ℝ))]
  exact div_le_div_of_nonneg_right (start_distance h _ _ _) (Nat.cast_nonneg _)

theorem halfway_vector (hn : 0 < n) (hp : 0 < peak ℓ) (l : Mark 1)
    (s : Sizes i) (t : Sizes j) (u : Sizes k) (y : Target i j k) (b : Block 1 i j k) :
    |(deltaVec n l s t u (halfway (mean n l s t u) y) -
      (1/2:ℝ) • deltaVec n l s t u y) b| ≤ (peak ℓ:ℝ)/n := by
  have hh := halfway_error (mean n l s t u b) (y b)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,deltaVec,halfway,
    ← mul_div_assoc,← sub_div,abs_div]
  rw [abs_of_pos (by exact_mod_cast hn : 0 < (n:ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [one_div,inv_mul_eq_div]
  exact hh.trans (by exact_mod_cast hp)

end
end BlockLaws.Boxes
