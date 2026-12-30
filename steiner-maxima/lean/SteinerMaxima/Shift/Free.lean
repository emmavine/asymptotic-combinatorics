module

public import SteinerMaxima.Shift.Tail

@[expose] public section

/-! A single anchor bound and the free row estimate. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

/-- A common bound and a sharper bound with any one of the required points chosen. -/
structure Bound (P R A : ℝ) (g : Fin n → ℝ) (L : ℕ) (F : Field n) : Prop where
  plain : Capacity P A 0 L F
  marked : ∀ (H S : Site n), H.card + S.card ≤ L → ∀ x ∈ S,
    cost P F H S ≤ R * g x * A

variable {P A R G : ℝ} {H S : Site n} {u : Phase n} {F : Field n} {x y : Fin n}
  {a : Tail n} {g : Fin n → ℝ} {L : ℕ}

lemma Bound.any (h : Bound P R A g L F) (hr : 0 ≤ R) (ha : 0 ≤ A)
    (hg : ∀ i, g i ≤ G) : Capacity P (R*G*A) 1 L F := by
  intro H S hs hL
  obtain ⟨x,hx⟩ := card_pos.mp hs
  refine (h.marked H S hL x hx).trans ?_
  gcongr
  exact hg x

def freePrice (P R G : ℝ) (u : Phase n) (H : Site n) (x y : Fin n) (a : Tail n) :=
  400 * ((loss u H x * loss u H y + (loss u H x+loss u H y)/P) + (R*G)/P^2) +
    (4*P)^4 * bad {x} y a

lemma Bound.free (h : Bound P R A g L F) (hp : 1 ≤ P)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hG : 0 ≤ G) (hg : ∀ i, g i ≤ G)
    (hu : ∀ i, ‖u i‖ ≤ 2) (hf : Fresh u F)
    (hL : H.card + 4 ≤ L) (x y : Fin n) (a : Tail n) :
    cost P (act (D u) (row x y a) F) H ∅ ≤ freePrice P R G u H x y a * A := by
  have hp0 : 0 < P := by linarith
  have hl := suffix_le a
  unfold freePrice
  by_cases hc : Clear {x} (y::suffix a)
  · rw [bad,if_pos hc,mul_zero,add_zero]
    refine (first_two h.plain (h.any hr ha hg) hp ha (by positivity) hu hf
      (row_clear.mpr hc) hl (H:=H) (by simp; omega)).trans ?_
    exact le_of_eq (by ring)
  · rw [bad,if_neg hc,mul_one]
    have hl' : (row x y a).length ≤ 4 := by simp [row]; omega
    refine (h.plain.raw hp hu (by omega) (by simp; omega)).trans ?_
    apply mul_le_mul_of_nonneg_right _ ha
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ 4*P) hl').trans
      (le_add_of_nonneg_left ?_)
    have hlx := loss_nonneg u H x
    have := loss_nonneg u H y
    positivity

end Shift

end

end SteinerMaxima
