module

public import SteinerMaxima.Shift.Free

@[expose] public section

/-! The price of a row after one required position has been specified. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}
variable {P A R G : ℝ} {H S : Site n} {u : Phase n} {F : Field n} {x y : Fin n}
  {a : Tail n} {g : Fin n → ℝ} {L : ℕ}

def penalties (R G : ℝ) (s : ℕ) := if s ≤ 3 then 1 else R*G

def pinPrice (P R G : ℝ) (g : Fin n → ℝ) (u : Phase n) (H S : Site n)
    (y : Fin n) (a : Tail n) :=
  (2000 * (loss u H y + loss u H (second y a)) + 400 * (R*G) / P^2) +
  (if a = none then (2/P) * R * g y else 0) +
  (4*P)^3 * penalties R G S.card * bad S y a

lemma Bound.short (h : Bound P R A g L F) (hp : 1 ≤ P)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hG : 0 ≤ G) (hg : ∀ i, g i ≤ G)
    (hu : ∀ i, ‖u i‖ ≤ 2) (hf : Fresh u F)
    (hL : H.card + S.card + 3 ≤ L) (y : Fin n) (a : Tail n)
    (hc : Clear S (y :: suffix a)) :
    cost P (act (D u) (y :: suffix a) F) H S ≤
      ((2000 * (loss u H y + loss u H (second y a)) + 400 * (R*G)/P^2) +
        (if a = none then (2/P) * R * g y else 0)) * A := by
  have hp0 : 0 < P := by linarith
  have hl := loss_nonneg u H y
  rcases a with _|⟨z,w⟩
  · have hy := hc.split.1
    have hh := card_insert_le y H
    have hs := card_insert_le y S
    change cost P (D u y F) H S ≤ _
    refine (cost_fresh hp0 (hu y) hf hy (A:=A) (B:=R*g y*A) ?_ ?_).trans ?_
    · intro H' he
      rcases he with rfl|rfl <;> exact h.plain _ _ (by omega) (by omega)
    · exact h.marked _ _ (by omega) _ (mem_insert_self _ _)
    · simp only [second, if_true]
      simp only [div_eq_mul_inv]
      linarith only [mul_nonneg hl ha,show 0 ≤ R*G*(P^2)⁻¹*A by positivity]
  · have hw : w.toList.length ≤ 1 := by cases w <;> simp
    have hz := loss_nonneg u H z
    change Clear S (y :: z :: w.toList) at hc
    refine (first_two h.plain (h.any hr ha hg) hp ha (by positivity) hu hf hc
      (by omega) (H:=H) (by omega)).trans ?_
    simp only [second, reduceCtorEq, if_false, add_zero]
    have h₁ : loss u H y * loss u H z ≤ 4 * (loss u H y + loss u H z) := by
      nlinarith [mul_le_mul_of_nonneg_left (loss_le (hu z) H) hl]
    have h₂ : (loss u H y + loss u H z)/P ≤ loss u H y + loss u H z :=
      div_le_self (by positivity) hp
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [mul_le_mul_of_nonneg_right h₁ ha, mul_le_mul_of_nonneg_right h₂ ha]

theorem Bound.pin (h : Bound P R A g L F) (hp : 1 ≤ P)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hG : 0 ≤ G) (hg : ∀ i, g i ≤ G)
    (hg' : ∀ i, 0 ≤ g i) (hu : ∀ i, ‖u i‖ ≤ 2) (hf : Fresh u F)
    (hL : H.card + S.card + 3 ≤ L) (y : Fin n) (a : Tail n) :
    cost P (act (D u) (y :: suffix a) F) H S ≤ pinPrice P R G g u H S y a * A := by
  by_cases hc : Clear S (y :: suffix a)
  · rw [pinPrice,bad,if_pos hc,mul_zero,add_zero]
    exact h.short hp hr ha hG hg hu hf hL y a hc
  have hp0 : 0 < P := by linarith
  have jl : (y :: suffix a).length ≤ 3 := Nat.succ_le_succ (suffix_le a)
  rw [pinPrice,bad,if_neg hc,mul_one,add_mul]
  refine le_add_of_nonneg_of_le ?_ ?_
  · have hl := loss_nonneg u H y
    have hz := loss_nonneg u H (second y a)
    have hgy := hg' y
    split <;> positivity
  · have jk : H.card + S.card + (y :: suffix a).length ≤ L := by omega
    have pw := pow_le_pow_right₀ (by linarith : 1 ≤ 4*P) jl
    rw [mul_assoc,penalties]
    split_ifs with hs
    · rw [one_mul]
      exact (h.plain.raw hp hu (by omega) jk).trans (mul_le_mul_of_nonneg_right pw ha)
    · exact ((h.any hr ha hg).raw hp hu (by omega) jk).trans
        (mul_le_mul_of_nonneg_right pw (by positivity))

end Shift

end

end SteinerMaxima
