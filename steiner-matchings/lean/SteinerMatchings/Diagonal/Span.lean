module

public import SteinerMatchings.Diagonal.Reduction

@[expose] public section

/-! Linear combinations of normalized words and closure under products. -/

namespace SteinerMatchings.Diagonal

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour
open Directions (amplitude)
open scoped Real

variable {n k j J m : ℕ} {S : Finset (Fin n)} {x : Fin n} {v : Vec (Fin n)} {K : ℝ}

variable {G H : Vec (Fin n) → ℂ}
open Design

/-- Homogeneous polynomials, presented by linear combinations of normalized words. -/
inductive Span {n : ℕ} (k : ℕ) : (Vec (Fin n) → ℂ) → Prop
  | word {ι : Type} [Fintype ι] (f : ι → Fin n) (hk : Fintype.card ι = k) :
      Span k (wordProduct f)
  | zero : Span k (fun _ => 0)
  | add {G H : Vec (Fin n) → ℂ} : Span k G → Span k H → Span k (fun z => G z + H z)
  | scale (a : ℂ) {G : Vec (Fin n) → ℂ} : Span k G → Span k (fun z => a * G z)

theorem Span.poly (hg : Span k G) : Contour.Poly G := by
  induction hg with
  | word f _ => exact wordProduct_poly f
  | zero => exact Contour.Poly.const 0
  | add _ _ h g => exact h.add g
  | scale a _ h => exact (Contour.Poly.const a).mul h

theorem Span.one : Span 0 (fun _ : Vec (Fin n) => 1) := by
  let f : Fin 0 → Fin n := fun i => i.elim0
  have he : (fun _ : Vec (Fin n) => (1:ℂ)) = wordProduct f := by
    funext z
    simp [wordProduct]
  rw [he]
  exact Span.word f (Fintype.card_fin 0)

theorem Span.mul_word {ι : Type} [Fintype ι] (hg : Span k G)
    (f : ι → Fin n) (hm : Fintype.card ι = m) : Span (k+m) (fun z => G z * wordProduct f z) := by
  induction hg with
  | @word κ _ g hk =>
    have he : Fintype.card (κ ⊕ ι) = k + m := by rw [Fintype.card_sum, hk, hm]
    have hprod : (fun z => wordProduct g z * wordProduct f z) = wordProduct (Sum.elim g f) := by
      funext z
      simp only [wordProduct, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hprod]
    exact Span.word (Sum.elim g f) he
  | zero => simp only [zero_mul]; exact Span.zero
  | add _ _ a b => simp only [add_mul]; exact a.add b
  | scale a _ h => simp only [mul_assoc]; exact Span.scale a h

theorem Span.mul (hg : Span k G) (hh : Span m H) : Span (k+m) (fun z => G z * H z) := by
  induction hh with
  | word f hm => exact hg.mul_word f hm
  | zero => simp only [mul_zero]; exact Span.zero
  | add _ _ a b => simp only [mul_add]; exact a.add b
  | scale a _ h =>
    simp only [mul_left_comm (G _) a]
    exact Span.scale a h

theorem Span.sum {ι : Type} (s : Finset ι) {F : ι → Vec (Fin n) → ℂ}
    (h : ∀ i, Span k (F i)) : Span k (fun z => ∑ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Span.zero
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Span.pow (hg : Span k G) (r : ℕ) : Span (k*r) (fun z => G z ^ r) := by
  induction r with
  | zero => simp only [pow_zero, mul_zero]; exact Span.one
  | succ r ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hg

theorem Span.powers (hg : Span 1 G) (r : ℕ) : Span r (fun z => G z ^ r) := by
  simpa only [one_mul] using hg.pow r

def coord (i : Fin n) (z : Vec (Fin n)) : ℂ := z i / (√(n : ℝ) : ℂ)

theorem coord_word (x : Fin n) : coord x = wordProduct (fun _ : Unit => x) := by
  funext z
  simp [coord, wordProduct]

theorem coord_span (x : Fin n) : Span 1 (coord x) := by
  rw [coord_word]
  exact Span.word _ (by simp)

theorem form_span (a : Fin n → ℂ) : Span 1 (Reading.linearForm a) :=
  Span.sum univ (F := fun i z => a i * coord i z) (fun i => Span.scale _ (coord_span i))

theorem herm_span (hn : 0 < n) (v : Vec (Fin n)) : Span 1 (herm v) := by
  simpa only [Reading.axial_linear hn] using
    (show Span 1 (fun z => Reading.linearForm (Reading.axialCoefficients v) z) from
      form_span (Reading.axialCoefficients v))

theorem linear_span : Span 1 (Laws.linear (n := n)) :=
  Span.sum univ (F := coord) coord_span

theorem tilted_span (hn : 0 < n) (v : Vec (Fin n)) : Span 1 (tilted v) :=
  (herm_span hn v).add (form_span _)

end

end SteinerMatchings.Diagonal
