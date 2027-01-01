module

/- Adapted from ProperPlex/Uniform/Main and Uniform/Families.lean of the library ProperPlex. -/

public import Splitting.Port.Uniform.Step

@[expose] public section

/-! # Product probabilities from the laws of the two families -/

namespace ProperPlex.Central
open Finset

noncomputable section

open Selection Probabilities Fourier Covariance Window Stein

theorem sizes_mono {m ρ : ℕ} {α β : ℝ} {ok : ℕ → Prop} {k : Fin m → ℕ} (h : β ≤ α)
    (hk : Splitting.Sizes α ρ ok k) : Splitting.Sizes β ρ ok k :=
  ⟨hk.1, fun i => ⟨(mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (hk.2 i).1,
    (hk.2 i).2⟩⟩

variable {m n : ℕ} {α η L : ℝ} {k : Fin m → ℕ} [NeZero n]

theorem Large.latin (h : Large α m η L n (logLevel n)) (ha : 0 < α) (hL : Adequate m α L)
    (hj : Combine α m η L n (logLevel n)) {S : Square n} (hS : IsLatin S)
    (hk : Splitting.Sizes α n (latinOK n) k)
    (hw : ColorLaws (ProperPlex.latin S) n (logLevel n) n α k η) :
    ProductWitness (ProperPlex.latin S) n k η := by
  apply hw.witness
  intro X G hc b p hp
  have hw := latin_classes hS h.scale ha (cutoff_one m)
    (tailOrder_class.trans h.tails) hc hp
  exact h.mass ha hL hj (latin_geometry hS) hc hk hp (by simp)
    (latin_grid_gauges S h.scale.n_pos b _) hw

theorem Large.steiner (h : Large α m η L n (logLevel n)) (ha : 0 < α) (hL : Adequate m α L)
    (hj : Combine α m η L n (logLevel n)) {B : System n} (hB : IsSteiner B)
    (hk : Splitting.Sizes α ((n-1)/2) (steinerOK n) k)
    (hw : ColorLaws (ProperPlex.steiner B) n (logLevel n) ((n-1)/2) α k η) :
    ProductWitness (ProperPlex.steiner B) ((n-1)/2) k η := by
  apply hw.witness
  intro X G hc b p hp
  have hw := steiner_classes hB h.scale ha (cutoff_one m)
    (tailOrder_class.trans h.tails) hc hp
  exact h.mass ha hL hj (steiner_geometry hB h.nine) hc hk hp (by rw [Fintype.card_fin]; omega)
    (steiner_grid_gauges hB h.scale.n_pos b (three_dvd_modulus n)) hw

end

end ProperPlex.Central
