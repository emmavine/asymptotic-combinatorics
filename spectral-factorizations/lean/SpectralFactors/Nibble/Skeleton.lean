module

public import SpectralFactors.Nibble.Statement

@[expose] public section

/-! Reduction of the uniform estimate to a finite parameter theorem. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

/-- A fixed scale with exact normalization. -/
structure Scale (d D : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1 / 10000
  unit : a ^ 200 * d = 1
  large : d ≤ 2 * D
  sub : D ≤ d

/-- The parameter range is uniform over the order. -/
def Parameters : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ D : ℕ, d ≤ 2 * D → D ≤ d →
    ∃ a : ℝ, Scale d D a ∧ 3 * a ≤ (d : ℝ) ^ (-c) ∧
      20 * a + 3 * a * Real.log D ≤ (d : ℝ) ^ (-c)

/-- The finite statement, before absorbing numerical errors. -/
def FiniteBound : Prop :=
  ∀ {d D : ℕ} {a : ℝ}, Scale d D a →
    ∀ (V : Type) [Fintype V] [Nonempty V], ∀ G H : Edges V,
    Simple G → Regular G d → H ⊆ G → Regular H D →
      Real.exp ((Fintype.card V : ℝ) * D / 2 *
        (Real.log D - 2 - (20 * a + 3 * a * Real.log D))) ≤
      (count G H D (3 * a * d) : ℝ)

lemma count_mono {V : Type} [Fintype V] {b b' : ℝ}
    (G H : Edges V) (D : ℕ) (hb : b ≤ b') :
    count G H D b ≤ count G H D b' := by
  apply card_le_card
  intro P hP
  obtain ⟨hu, h₁, h₂, h₃, h₄⟩ := mem_filter.mp hP
  exact mem_filter.mpr ⟨hu, h₁, h₂, fun x => (h₃ x).trans hb, fun x i => (h₄ x i).trans hb⟩

theorem assemble (hp : Parameters) (hf : FiniteBound) : LowerBound := by
  obtain ⟨c, hc, d₀, h⟩ := hp
  refine ⟨c, hc, d₀, ?_⟩
  intro d hd D hlarge hsub V _ _ G H hg hgd hHG hH
  obtain ⟨a, ha, hab, hae⟩ := h d hd D hlarge hsub
  refine le_trans ?_ ((hf ha V G H hg hgd hHG hH).trans ?_)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hae _) (by positivity))
  · exact_mod_cast count_mono G H D (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg d))

end

end SpectralFactors.Nibble
