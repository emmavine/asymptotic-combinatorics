module

public import NearTransversals.Rescale

@[expose] public section

/-! Applying the uniform estimate to a product of three spheres. -/

namespace NearTransversals

open Prox Contour Finset

noncomputable section

variable {n : ℕ} {w : Array3 n} {δ ρ η C : ℝ} {P : Point n → ℂ}

structure Caps (w : Array3 n) (δ C : ℝ) (P : Point n → ℂ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ u, UnitBlocks u → ‖P u‖ ≤ C
  small : ∀ ζ u, UnitBlocks u → 1-δ ≤ ‖marked w ζ u‖ → ‖P u‖ ≤ C * (1-δ)^n
  scale : ∀ c u, P (rescale c u) = (∏ i, c i)^n * P u

theorem Caps.on_spheres (h : Caps w δ C P) (hw : Polystochastic w) (hn : 0 < n)
    (g : Gaps δ ρ η) (ζ : ℂ) {u : Point n} (hu : UnitBlocks u) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b * ‖marked w ζ u‖ ≤ 1-δ ∧ ‖P u‖ ≤ C * b^n := by
  by_cases hh : 1-δ ≤ ‖marked w ζ u‖
  · exact ⟨1-δ,sub_nonneg.mpr g.le,sub_le_self _ g.pos.le,
      mul_le_of_le_one_right (sub_nonneg.mpr g.le) (hw.marked_bound hn ζ hu),h.small ζ u hu hh⟩
  · refine ⟨1,zero_le_one,le_rfl,by rw [one_mul]; exact le_of_not_ge hh,?_⟩
    rw [one_pow, mul_one]
    exact h.bound u hu

theorem Caps.located (h : Caps w δ C P) (hw : Polystochastic w) (hn : 0 < n)
    (g : Gaps δ ρ η) (ζ : ℂ) :
    Located (cyclicCopy (coeff w ζ)) δ tripartiteScale C n 0 (marked w ζ) P where
  ctrl := cyclicCopy_contractive hw hn ζ
  scale := tripartiteScale_ge
  nonneg := h.nonneg
  difference := marked_difference hn w ζ
  cap y := by
    obtain ⟨u,hu,he⟩ := normalize_blocks hn (readVec y)
    obtain ⟨b,hb,hb',hy,hp⟩ := h.on_spheres hw hn g ζ hu
    let c : Fin 3 → ℂ := fun i => lengths (readVec y) i
    have hc : ‖∏ i, c i‖ ≤ tripartiteScale * ‖y‖^3 := by
      simpa only [write_read, c] using product_lengths (readVec y)
    have hC := h.nonneg
    refine ⟨b,hb,hb',?_,?_⟩
    · rw [he, rescale_marked, norm_mul, mul_left_comm, mul_assoc (1-δ)]
      exact (mul_le_mul hc hy (by positivity)
        ((norm_nonneg _).trans hc)).trans_eq (mul_comm _ _)
    · rw [he, h.scale, norm_mul, norm_pow, pow_zero, mul_one]
      calc
        _ ≤ (tripartiteScale * ‖y‖^3)^n * (C*b^n) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc n) hp (norm_nonneg _)
            (pow_nonneg ((norm_nonneg _).trans hc) _)
        _ = _ := by rw [mul_assoc b, mul_pow b]; ring

theorem Caps.pairing (h : Caps w δ C P) (hw : Polystochastic w) (hn : 0 < n)
    (g : Gaps δ ρ η) (hr : ready ρ η n) (pP : Contour.Poly P) (ζ : ℂ) :
    ‖pairing (fun z => marked w ζ z ^ n) P‖ ≤ C * extraCost ρ η * (1-δ/4)^n := by
  have hd : Fintype.card (Coord n) ≤ 4*n := by simp [Coord]; omega
  have hh := (h.located hw hn g ζ).normalized g hn hr (by decide) hd
    (marked_poly w ζ) (Contour.Poly.const 1) pP (fun _ => by simp)
    (show 0 < (n.factorial:ℝ)^3 by positivity) (lowerMass_latin n)
  simpa only [mul_one, Complex.ofReal_pow, Complex.ofReal_natCast, NearTransversals.pairing, original] using hh

end

end NearTransversals
