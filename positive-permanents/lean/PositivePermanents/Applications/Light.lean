module

public import PositivePermanents.Skeleton
public import ArrayPermanents.Law.Basic

@[expose] public section

/-! Taking the light part as an energy witness. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

namespace Applications

variable {d n t r : ℕ} {w : Weights d n} {E : Finset (Cell d n)} {C α γ : ℝ}

theorem energy_cap {v : Weights d n} (hv : ∀ x, 0 ≤ v x)
    (hc : ∀ x, n*v x ≤ C) :
    second v ≤ C * ∑ x, prob v x := by
  simp only [second,density,prob,← sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun x _ => by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc x) (hv x)

theorem witness (hw : Polystochastic w) (hc : 0 < C) (hα : 0 < α)
    (hm : α ≤ lightMass w C) : Witness w α (C/α) := by
  let v : Weights d n := fun x => if n*w x ≤ C then w x else 0
  have hv (x) : 0 ≤ v x := by unfold v; split; exact hw.nonneg x; exact le_rfl
  have hle : v ≤ w := by intro x; unfold v; split; exact le_rfl; exact hw.nonneg x
  have he : ∑ x, prob v x = lightMass w C := by
    rw [lightMass,sum_filter]
    exact sum_congr rfl fun x _ => by simp [v,prob,ite_div]
  refine ⟨v,hv,hle,he.symm ▸ hm,?_⟩
  have hs : ∀ x, n*v x ≤ C := by
    intro x
    unfold v
    split
    · assumption
    · simpa using hc.le
  refine (energy_cap hv hs).trans ?_
  rw [he,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_mul_cancel₀ C hα.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hm (by positivity))) (hα.le.trans hm)

theorem entire (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (he : second w ≤ C) : Witness w 1 C :=
  ⟨w,hw.nonneg,le_rfl,(hw.total hd hn).ge,by simpa [hw.total hd hn] using he⟩

theorem safe (Q : ℕ) (h : Even d ∨ Odd n) : Safe d n Q := by
  intro q m _ _ he
  rcases h with h | h
  · exact Or.inl h
  · rw [he,Nat.odd_mul] at h
    exact Or.inr (Or.inl h.1)

theorem diffuse (hb : Bounded d) : Diffuse d := by
  intro C α hc hα
  have hx : 0 < C/α := by positivity
  obtain ⟨c,hc',h⟩ := hb α (C/α) ⌊C/α⌋₊ hα hx (Nat.lt_floor_add_one _)
  refine ⟨c,hc',?_⟩
  intro ε he
  obtain ⟨N,hN,h⟩ := h ε he
  refine ⟨N,hN,?_⟩
  intro n hn w hw hm
  obtain ⟨hu,hl⟩ := h n hn w hw (witness hw hc hα hm)
  exact ⟨hu.trans (add_le_add_left (Nat.floor_le hx.le) _), fun hp => hl (safe _ hp)⟩

end Applications

end

end PositivePermanents
