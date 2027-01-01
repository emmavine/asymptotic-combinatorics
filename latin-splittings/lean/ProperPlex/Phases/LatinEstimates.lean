module

public import ProperPlex.Phases.Concentration
public import ProperPlex.Phases.Gauges
public import ProperPlex.LatinParity.Stars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reflection estimate for a Latin square -/

@[expose] public section

noncomputable section

namespace ProperPlex.Phases

open Finset SteinerArithmetic LatinParity
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {i b c : Fin 3}

def part (θ : Fin 3 × Fin n → ℝ) (i : Fin 3) (x : Fin n) : ℝ := θ (i, x)

variable [NeZero n]

theorem latin_decomp (θ : Fin 3 × Fin n → ℝ) (h : Triple i b c) (e : Fin n × Fin n) :
    cellSum (latin L) θ e = part θ i (label L i e) + part θ b (label L b e) +
      part θ c (label L c e) := by
  calc
    _ = ∑ k, part θ k (label L k e) := by rw [latin_sum, Fin.sum_univ_three]; rfl
    _ = _ := h.total _

theorem latin_slice (L : Square n) (i : Fin 3) (x : Fin n) :
    line (label L) i x = star (latin L) (i, x) := by
  ext e
  simp [mem_latin]

theorem latin_line_size (hL : IsLatin L) (i : Fin 3) (x : Fin n) :
    (line (label L) i x).card = n := by
  rw [latin_slice, hL.regular (i, x)]

theorem latin_project (hL : IsLatin L) (i : Fin 3) (f : Fin n → ℝ) :
    (∑ e, f (label L i e)) = (n : ℝ) * ∑ x, f x := by
  obtain ⟨b, hb⟩ := exists_ne i
  rw [← sum_lines (label L) b]
  simp_rw [sum_project (label L) hL.labels hb]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem cross_error (x y z : ℝ) :
    ‖turn x * turn y - conj (turn z)‖ ^ 2 ≤ 64 * turnDist (x + y + z) ^ 2 := by
  have he : ‖turn x * turn y - conj (turn z)‖ = ‖turn (x + y + z) - 1‖ := by
    calc
      _ = ‖(turn x * turn y - conj (turn z)) * turn z‖ := by rw [norm_mul, turn_norm, mul_one]
      _ = _ := by
        rw [sub_mul, mul_comm (conj (turn z)), mul_conj_unit (turn_norm _), ← turn_add, ← turn_add]
  rw [he]
  have h := pow_le_pow_left₀ (norm_nonneg _) (chord_upper (x + y + z)) 2
  linarith

theorem latin_error (hL : IsLatin L) (θ : Fin 3 × Fin n → ℝ) (h : Triple i b c) :
    (∑ x, ‖turn (part θ i x) * signal (part θ b) - conj (signal (part θ c))‖ ^ 2) ≤
      (n : ℝ) * (64 * energy (latin L) θ) := by
  let g (k : Fin 3) (u : Fin n) := turn (part θ k u)
  let F (e : Fin n × Fin n) :=
    g i (label L i e) * g b (label L b e) - conj (g c (label L c e))
  let H (e : Fin n × Fin n) := turnDist (cellSum (latin L) θ e) ^ 2
  have hid (x : Fin n) : (∑ e ∈ line (label L) i x, F e) =
      turn (part θ i x) * signal (part θ b) - conj (signal (part θ c)) := by
    calc
      _ = ∑ e ∈ line (label L) i x, (g i x * g b (label L b e) - conj (g c (label L c e))) :=
        sum_congr rfl fun e he => by unfold F; rw [mem_line.mp he]
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← map_sum, sum_project (label L) hL.labels h.ib x (g b),
          sum_project (label L) hL.labels h.ic x (g c)]
        rfl
  calc
    _ ≤ ∑ x, ((n : ℝ) * (64 * ∑ e ∈ line (label L) i x, H e)) := by
      refine sum_le_sum fun x _ => ?_
      rw [← hid x]
      refine (norm_sum_sq _ _).trans ?_
      rw [latin_line_size hL]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      unfold H
      rw [latin_decomp θ h]
      exact cross_error _ _ _
    _ = _ := by rw [← mul_sum, ← mul_sum, sum_lines]; rfl

/-- Recover the omitted type by enforcing the zero gauge sum. -/
theorem latin_missing (hL : IsLatin L) (θ : Fin 3 × Fin n → ℝ) (h : Triple i b c)
    (u v : ℝ) :
    (n : ℝ) * spread (part θ i) (-(u + v)) ≤
      3 * (energy (latin L) θ + n * spread (part θ b) u + n * spread (part θ c) v) := by
  have aux (x y z : ℝ) :
      turnDist (x - -(u + v)) ^ 2 ≤
        3 * (turnDist (x + y + z) ^ 2 + turnDist (y - u) ^ 2 + turnDist (z - v) ^ 2) := by
    have hab := turnDist_sub_le (x + y + z) (y - u)
    have hbc := turnDist_sub_le (x + y + z - (y - u)) (z - v)
    rw [show x + y + z - (y - u) - (z - v) = x - -(u + v) by ring] at hbc
    have h₃ := hbc.trans (add_le_add hab le_rfl)
    refine (pow_le_pow_left₀ (turnDist_nonneg _) h₃ 2).trans ?_
    nlinarith only [sq_nonneg (turnDist (x + y + z) - turnDist (y - u)),
      sq_nonneg (turnDist (x + y + z) - turnDist (z - v)),
      sq_nonneg (turnDist (y - u) - turnDist (z - v))]
  unfold spread energy
  rw [← latin_project hL i, ← latin_project hL b, ← latin_project hL c,
    ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [latin_decomp θ h]
  exact aux _ _ _

end ProperPlex.Phases

end
