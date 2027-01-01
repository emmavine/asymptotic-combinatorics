module

/- Adapted from ProperPlex/SteinerArithmetic/Uniform.lean of the library ProperPlex. -/

public import Splitting.SteinerShape.Reflection
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform alignment of the eighteenth powers -/

@[expose] public section

noncomputable section

namespace Splitting.SteinerShape

open scoped ComplexConjugate
open Finset ProperPlex

/-- If all three factors are near the same point, their product controls
the cube of that point. -/
theorem close_cube {a b c z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1)
    (he : a * (b * c) = 1)
    (h₁ : ‖z - a‖ ≤ 1 / 1000) (h₂ : ‖z - b‖ ≤ 1 / 1000)
    (h₃ : ‖z - c‖ ≤ 1 / 1000) : ‖z ^ 3 - 1‖ ≤ 3 / 1000 := by
  calc
    _ = ‖((z - a) * z ^ 2 + a * (z - b) * z) + a * b * (z - c)‖ := by
      rw [← he]
      congr 1
      ring
    _ ≤ (‖(z - a) * z ^ 2‖ + ‖a * (z - b) * z‖) + ‖a * b * (z - c)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [norm_mul, norm_pow, ha, hb, hz, one_pow, one_mul, mul_one]
      linarith

theorem close_eighteen {z : ℂ} (hz : ‖z‖ = 1) {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 3)
    (hc : ‖(z ^ t) ^ 3 - 1‖ ≤ 3 / 1000) : ‖z ^ 18 - 1‖ ≤ 18 / 1000 := by
  have hex : ∃ k : ℕ, (t * 3) * k = 18 ∧ k ≤ 6 := by
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
    · exact ⟨6, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  obtain ⟨k, hk, hk'⟩ := hex
  have hu : ‖(z ^ t) ^ 3‖ = 1 := by rw [norm_pow, norm_pow, hz, one_pow, one_pow]
  calc
    _ = ‖((z ^ t) ^ 3) ^ k - 1‖ := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, hk]
    _ ≤ (k : ℝ) * ‖(z ^ t) ^ 3 - 1‖ := power_chord hu k
    _ ≤ 6 * (3 / 1000) :=
      mul_le_mul (by exact_mod_cast hk') hc (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

namespace Data

variable {n K : ℕ} {B : System n} (d : Data B K)

theorem low_error :
    (∑ v, ‖defect (moment d.z 1) (d.z v)‖) ≤ (n : ℝ) / 10 := by
  have hq : (0 : ℝ) < q n := by exact_mod_cast d.q_pos
  have hlarge : 10000 * (K : ℝ) ≤ q n := by exact_mod_cast d.q_bound
  have hs : (∑ v, (d.mass v : ℝ)) ≤ 3 * ((n : ℝ) * K) := by exact_mod_cast d.mass_total
  calc
    _ ≤ ∑ v, (16 / (q n : ℝ) * d.mass v) := by
      exact sum_le_sum fun v _ => by simpa using d.star_error 1 v
    _ = 16 / (q n : ℝ) * ∑ v, (d.mass v : ℝ) := (mul_sum _ _ _).symm
    _ ≤ 16 / (q n : ℝ) * (3 * ((n : ℝ) * K)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (48 * K / (q n : ℝ)) * n := by ring
    _ ≤ (1 / 10 : ℝ) * n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_div_iff₀ hq (by norm_num : (0 : ℝ) < 10)]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    _ = _ := by ring

theorem uniform_error {t : ℕ} (ht : t ≤ 3) (v : Fin n) :
    ‖d.z v ^ t * moment d.z t - conj (moment d.z t)‖ ≤ (n : ℝ) / 20000 := by
  have hq : (0 : ℝ) < q n := by exact_mod_cast d.q_pos
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast d.hK
  have hn : (10 : ℝ) ^ 12 * K ≤ n := by exact_mod_cast d.hn
  have hmass : (d.mass v : ℝ) ≤ 3 * (q n : ℝ) * K := by
    exact_mod_cast (d.mass_le v).trans (Nat.mul_le_mul_right K d.order_le)
  have ht' : (t : ℝ) ≤ 3 := by exact_mod_cast ht
  have hu : ‖d.z v ^ t‖ = 1 := by rw [norm_pow, d.z_norm, one_pow]
  calc
    _ ≤ 2 + ‖defect (moment d.z t) (d.z v ^ t)‖ := align hu _
    _ ≤ 2 + 16 * (t : ℝ) / q n * d.mass v := add_le_add le_rfl (d.star_error t v)
    _ ≤ 2 + 16 * (3 : ℝ) / q n * (3 * (q n : ℝ) * K) := by gcongr
    _ = 2 + 144 * (K : ℝ) := by field_simp; ring
    _ ≤ _ := by linarith

theorem close_power {t : ℕ} (ht : t ≤ 3) (hS : (n : ℝ) / 10 < ‖moment d.z t‖) (v u : Fin n) :
    ‖d.z v ^ t - d.z u ^ t‖ ≤ 1 / 1000 := by
  have hpos : 0 < ‖moment d.z t‖ :=
    lt_of_le_of_lt (by positivity) hS
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = ‖(d.z v ^ t * moment d.z t - conj (moment d.z t)) -
        (d.z u ^ t * moment d.z t - conj (moment d.z t))‖ := by
      rw [sub_sub_sub_cancel_right, ← sub_mul, norm_mul]
    _ ≤ (n : ℝ) / 20000 + n / 20000 :=
      (norm_sub_le _ _).trans (add_le_add (d.uniform_error ht v) (d.uniform_error ht u))
    _ ≤ _ := by linarith

/-- The selected frequency, together with a weight-zero block, makes
all eighteenth powers uniformly close to one. -/
theorem aligned (v : Fin n) : ‖d.z v ^ 18 - 1‖ ≤ 18 / 1000 := by
  have hn : 10 ≤ (n : ℝ) := by exact_mod_cast (show 10 ≤ n by have := d.order; omega)
  obtain ⟨t, ht, ht', hS⟩ := large_moment d.z d.z_norm hn d.low_error
  obtain ⟨e, he, _⟩ := d.clean
  have hpos : (steiner B e).Nonempty :=
    card_pos.mp (by rw [triples.steiner_card d.hB e]; decide)
  obtain ⟨a, ha⟩ := hpos
  have hs := mem_star.mpr ha
  obtain ⟨b, c, hbc, hp⟩ := partners d.hB hs
  have hprod : d.z a ^ t * (d.z b ^ t * d.z c ^ t) = 1 := by
    rw [d.product_eq hs hbc hp, he]
    simp [turn]
  have hu (w : Fin n) : ‖d.z w ^ t‖ = 1 := by rw [norm_pow, d.z_norm, one_pow]
  exact close_eighteen (d.z_norm v) ht ht'
    (close_cube (hu a) (hu b) (hu v) hprod
      (d.close_power ht' hS v a) (d.close_power ht' hS v b) (d.close_power ht' hS v c))

theorem rounding_exists : Nonempty (Rounding d) := by
  have h (v : Fin n) := turn_eighteen (d.φ v) (d.aligned v)
  choose a ξ hξ using h
  exact ⟨⟨a, ξ, fun v => (hξ v).1, fun v => (hξ v).2⟩⟩

end Data

end Splitting.SteinerShape

end
