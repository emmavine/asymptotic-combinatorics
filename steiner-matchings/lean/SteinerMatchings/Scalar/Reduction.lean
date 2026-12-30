module

public import SteinerMatchings.Scalar

@[expose] public section

/-! A common cutoff and two estimates suffice for the choice of parameters. -/

namespace SteinerMatchings.Scalar

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

variable {d R j n p M : ℕ} {C α t b τ H β K e : ℝ}

/-- A common cutoff, chosen before the order or the indices. -/
structure Cutoff (d R : ℕ) (C α t : ℝ) : Prop where
  dim : 4 ≤ d
  base : 1 ≤ C
  fraction : 0 < α
  narrow : α ≤ 1/100
  pos : 0 < t
  small : t ≤ 1/4
  ready : ∀ {n M : ℕ} {τ : ℝ}, 0 < n → M ≤ ⌊α*n⌋₊ → τ ≤ t →
    Ready d (4*C) (scale d R n M) τ
  ratio : ∀ {n M : ℕ}, 0 < n → M ≤ ⌊α*n⌋₊ → C * scale d R n M ≤ 1/4

def factor (C : ℝ) (d R : ℕ) : ℝ := 2 * C^2 * ((d+R:ℕ):ℝ)

def envelope (C : ℝ) (d R j : ℕ) : ℝ := factor C d R * (2*C)^j

def remainder (C : ℝ) (d R j : ℕ) : ℝ :=
  C^(j+3) * ((d+R:ℕ):ℝ) * ((j+3:ℕ):ℝ)^2

def Selection : Prop :=
  ∀ (d R : ℕ) (C : ℝ), 4 ≤ d → 1 ≤ C → ∃ α t, Cutoff d R C α t

def Majorant : Prop :=
  ∀ {d R : ℕ} {C α t : ℝ}, Cutoff d R C α t → ∃ B, 0 < B ∧ Uniform d R C α t B

def Adjustment : Prop :=
  ∀ {d R : ℕ} {C α t : ℝ}, Cutoff d R C α t → Fixed d R C α

theorem parameters_of (hs : Selection) (hm : Majorant) (ha : Adjustment) : Parameters := by
  intro d R C hd hC
  obtain ⟨α,t,h⟩ := hs d R C hd hC
  obtain ⟨B,hB,hu⟩ := hm h
  exact ⟨α,t,B,h.fraction,h.narrow,h.pos,h.small,hB,hu,ha h⟩

theorem scale_nonneg (d R n M : ℕ) : 0 ≤ scale d R n M := Real.sqrt_nonneg _

theorem scale_square (hn : 0 < n) (d R M : ℕ) :
    (n:ℝ) * scale d R n M ^ 2 = ((d+R:ℕ):ℝ) * M := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [scale, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hn'.ne']

theorem scale_le (hn : 0 < n) (hb : 0 < b)
    (h : ((d+R:ℕ):ℝ) * M ≤ b^2 * n) : scale d R n M ≤ b := by
  rw [scale, Real.sqrt_le_iff]
  exact ⟨hb.le, (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr h⟩

theorem scale_mono (d R n : ℕ) {L M : ℕ} (h : L ≤ M) :
    scale d R n L ≤ scale d R n M :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end

end SteinerMatchings.Scalar
