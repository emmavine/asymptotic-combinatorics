module

public import SpectralFactors.Letters.Joint

@[expose] public section

/-! Two independent rows give a four-letter alphabet. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Slack Rows

namespace Letters

variable {V I X : Type} [Fintype V] [Fintype I] [Fintype X] {A S : Finset V} {B k d : ℕ}
variable {p : V → ℝ} {μ : V → X → ℝ} {η U : ℝ} {x y : V} {P : FinProd}

lemma unit_product {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

def rows (R : Survey P I A B k p η) (h : Margin p η) (i j : I) (hij : i ≠ j) :
    Code P B (dual p) η where
  loc := cells R i j
  word := bits R i j
  dep := bits_dep R i j
  size := cells_size R i j
  width := cells_width R i j
  small := by simp
  pos := h.pos
  bound x a := unit_product (range h x a.1) (range h x a.2)
  norm := dual_sum p
  single x a := by
    rw [joint_one R hij]
    exact (mul_close (P.prob_nonneg _) (prob_upper _ _) (range h x a.2).1 (range h x a.2).2
      (R.single i x a.1) (R.single j x a.2)).trans (by linarith [h.pos])
  pair x y a b hn := by
    rw [joint_two R hij]
    have hb := unit_product (range h x a.2) (range h y b.2)
    have hh := mul_close (P.prob_nonneg _) (prob_upper _ _) hb.1 hb.2
      (R.pair i x y a.1 b.1 hn) (R.pair j x y a.2 b.2 hn)
    unfold dual
    rw [mul_mul_mul_comm (side (p x) a.1) (side (p x) a.2)]
    exact hh.trans (by linarith)

end Letters

end

end SpectralFactors
