module

public import ProperPlex.Phases.Slice
public import ProperPlex.SteinerArithmetic.Design
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact energy of a short lift to a Steiner gauge -/

@[expose] public section

namespace ProperPlex.Phases

open Finset SteinerArithmetic

theorem incidence_product {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (A : E → Finset V) (f : V → ℝ) (g : E → ℝ) :
    (∑ e, cellSum A f e * g e) = ∑ v, f v * starSum A g v := by
  simp only [cellSum, starSum, sum_mul, mul_sum]
  exact (swap_stars A (fun e v => f v * g e)).symm

variable {n : ℕ} {B : System n}

theorem steiner_quadratic (hB : IsSteiner B) (hn : 3 ≤ n) (ξ : Fin n → ℝ) :
    (∑ e, cellSum (steiner B) ξ e ^ 2) =
      (q n : ℝ) * (∑ v, ξ v ^ 2) + (∑ v, ξ v) ^ 2 := by
  simp only [pow_two]
  rw [incidence_product]
  simp_rw [sum_at_point hB hn, nsmul_eq_mul, mul_add]
  rw [sum_add_distrib, ← sum_mul]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

/-- If the sum of squared distances is small, every cell sum of the
centred lift is already a representative of smallest absolute value. -/
theorem steiner_short (hB : IsSteiner B) (hn : 9 ≤ n) (θ : Fin n → ℝ)
    (γ : ℝ) (hγ : Turns (3 * γ) 0) (hs : spread θ γ ≤ 1 / 12) :
    (n : ℝ) * spread θ γ ≤ 3 * energy (steiner B) θ := by
  let ξ (v : Fin n) := θ v - γ - round (θ v - γ)
  have he : spread θ γ = ∑ v, ξ v ^ 2 := by simp [spread, turnDist, ξ, sq_abs]
  have hrep (e : ↥B) : Turns (cellSum (steiner B) θ e) (cellSum (steiner B) ξ e) := by
    have hh : Turns (cellSum (steiner B) θ e) (∑ v ∈ steiner B e, (ξ v + γ)) := by
      exact Turns.sum fun v _ => ⟨round (θ v - γ), by unfold ξ; ring⟩
    rw [sum_add_distrib, sum_const, triples.steiner_card hB e, nsmul_eq_mul, Nat.cast_ofNat] at hh
    exact hh.trans (by simpa only [cellSum, add_zero] using (Turns.refl (cellSum (steiner B) ξ e)).add hγ)
  have hshort (e : ↥B) : |cellSum (steiner B) ξ e| ≤ 1 / 2 := by
    have hsq := sum_sq_bound (steiner B e) ξ
    rw [triples.steiner_card hB e, Nat.cast_ofNat] at hsq
    have hu : (∑ v ∈ steiner B e, ξ v ^ 2) ≤ spread θ γ := by
      rw [he]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    change |∑ v ∈ steiner B e, ξ v| ≤ _
    rw [abs_le]
    constructor <;> nlinarith only [hsq, hu, hs]
  have henergy : energy (steiner B) θ = ∑ e, cellSum (steiner B) ξ e ^ 2 := by
    refine sum_congr rfl fun e _ => ?_
    rw [(hrep e).turnDist_eq, turnDist_eq_abs (hshort e), sq_abs]
  rw [henergy, steiner_quadratic hB (by omega), ← he]
  have hh' := star_degree hB (⟨0, by omega⟩ : Fin n)
  have hq : (n : ℝ) ≤ 3 * q n := by exact_mod_cast (show n ≤ 3 * q n by unfold q; omega)
  have hh := mul_le_mul_of_nonneg_right hq (spread_nonneg θ γ)
  linarith only [hh, sq_nonneg (∑ v, ξ v)]

end ProperPlex.Phases
