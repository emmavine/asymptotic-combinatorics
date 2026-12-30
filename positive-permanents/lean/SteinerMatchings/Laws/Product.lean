module

public import SteinerMatchings.Laws.Transport

@[expose] public section

/-! Localization of the partial matching polynomial for every size. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox

namespace Laws

variable {d n r : ℕ}
variable {m k h : ℕ} {w : Table d n} {δ C : ℝ} {P : Vec (Fin n) → ℂ}

theorem form_poly (w : Table d n) : Contour.Poly (form w) := by
  unfold form evaluate
  apply Contour.Poly.sum
  intro x _
  apply Contour.Poly.mul (Contour.Poly.const _)
  exact Contour.Poly.prod _ (f := fun i z => z (x i)) fun _ _ => Contour.Poly.coord _

theorem linear_poly : Contour.Poly (linear (n := n)) := by
  unfold linear
  apply Contour.Poly.sum
  intro i _
  exact (Contour.Poly.coord i).div_const _

theorem power_poly (w : Table d n) (k h : ℕ) : Contour.Poly (power w k h) :=
  ((form_poly w).pow k).mul (linear_poly.pow h)

theorem test_poly (D : Finset (Fin n)) : Contour.Poly (test D) := by
  unfold test
  apply Contour.Poly.prod
  intro i _
  exact (Contour.Poly.const _).mul (Contour.Poly.coord _)

def Cut (w : Table d n) (m : ℕ) (δ C : ℝ) (P : Vec (Fin n) → ℂ) : Prop :=
  ∀ y : Space (Fin n), ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
    b^d*‖form w (readVec y)‖ ≤ ((1-δ)*‖y‖)^d ∧
    b*‖linear (readVec y)‖ ≤ (1-δ)*‖y‖ ∧ ‖P (readVec y)‖ ≤ C*(b*‖y‖)^m

def degrees (d k h : ℕ) : Fin k ⊕ Fin h → ℕ := Sum.elim (fun _ => d) (fun _ => 1)
def factors (w : Table d n) (k h : ℕ) : Fin k ⊕ Fin h → Vec (Fin n) → ℂ :=
  Sum.elim (fun _ => form w) (fun _ => linear)

theorem Cut.factors {w : Table (r+2) n} (hp : Cut w m δ C P)
    (hw : Balanced w) (hs : Symmetric w) (hn : 0 < n) (hr : 0 < r)
    (he : (r+2)*k+h = m) :
    Localization.Factors (controller w) (r+2) m δ ((r+2:ℕ):ℝ) C (power w k h) P
      (degrees (r+2) k h) (Laws.factors w k h) where
  deg_pos i := by cases i <;> simp [degrees]
  deg_le i := by cases i <;> simp [degrees]
  sum_deg := by simpa [Fintype.sum_sum_type,degrees,mul_comm] using he
  prod z := by simp [Fintype.prod_sum_type,Laws.factors,power]
  move i := by
    cases i
    · exact hs.form_move hw hn hr
    · exact hw.linear_move hn hr
  cap y := by
    obtain ⟨b,hb,hb',h₁,h₂,h₃⟩ := hp y
    refine ⟨b,hb,hb',?_,h₃⟩
    intro i
    cases i
    · exact h₁
    · simpa only [degrees,Sum.elim_inr,factors,pow_one]

theorem localized (hd : 3 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n k h : ℕ, 0 < n → n ≤ 4*m → d*k+h = m →
      ∀ w : Table d n, Balanced w → Symmetric w → ∀ C : ℝ, 0 ≤ C →
      ∀ P : Vec (Fin n) → ℂ, Contour.Poly P → Cut w m δ C P →
      ‖Localization.bracket m (power w k h) P‖ ≤ C * (1-δ/4)^m := by
  obtain ⟨M,hM⟩ := Localization.localization hδ hδ' (show 1 ≤ d by omega)
    (show (1:ℝ) ≤ d by norm_cast; omega)
  refine ⟨M,?_⟩
  intro m hm n k h hn hn' he w hw hs C hc P pP hp
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2, by omega⟩
  exact hM m hm (hp.factors hw hs hn (by omega) he) (hw.controller_good hn (by omega))
    hc (by simpa) (power_poly _ _ _) pP

end Laws

end

end SteinerMatchings
