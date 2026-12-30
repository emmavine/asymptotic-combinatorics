module

public import NearTransversals.AxisRead

@[expose] public section

/-! Identification of the Gaussian reading with the finite-moment projected word. -/

namespace NearTransversals

open Contour Finset Prox
open scoped ComplexConjugate Classical

noncomputable section

variable {n : ℕ} {ι : Type*} [DecidableEq ι]

def crossLetter (a z : Plane n) (x : Fin n) := letter z x - a x * axial a z

def projectedWord (a : Plane n) (s : Finset ι) (f : ι → Fin n) (z : Plane n) :=
  (∏ i ∈ s, crossLetter a z (f i)) * axial a z^(n-s.card)

theorem axial_scaled (hn : 0 < n) (u z : Point n) (i : Fin 3) :
    axial (block (scaled u) i) (block z i) = overlap u z i := by
  have hh := sqrt_complex_ne hn
  rw [axial,overlap]
  refine sum_congr rfl fun x _ => ?_
  simp only [block,scaled,letter,map_mul,Complex.conj_ofReal]
  rw [← sqrt_sq_complex]
  field_simp

theorem cross_scaled (hn : 0 < n) (u z : Point n) (i : Fin 3) (x : Fin n) :
    crossLetter (block (scaled u) i) (block z i) x = (Real.sqrt n:ℂ) * perp u z i x := by
  rw [crossLetter,axial_scaled hn,letter,perp,Pi.sub_apply,parallelPart,mul_sub]
  change _ - ((Real.sqrt n:ℂ) * u (i,x)) * overlap u z i = _
  rw [mul_assoc]

theorem projectedWord_sum (a : Plane n) (s : Finset ι) (f : ι → Fin n) (hs : s.card ≤ n)
    (z : Plane n) :
    projectedWord a s f z = ∑ t ∈ s.powerset, (∏ i ∈ s \ t, -a (f i)) *
      ((∏ i ∈ t, letter z (f i)) * axial a z^(n-t.card)) := by
  have he (i : ι) : crossLetter a z (f i) = letter z (f i) + (-a (f i)) * axial a z := by
    rw [crossLetter,sub_eq_add_neg,neg_mul]
  simp only [projectedWord,he,Finset.prod_add,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have hsub := mem_powerset.mp ht
  have hc := card_le_card hsub
  rw [prod_mul_distrib,prod_const,card_sdiff_of_subset hsub,
    show n-t.card = s.card-t.card + (n-s.card) by omega, pow_add]
  ring

theorem read_projected (a : Plane n) (s : Finset ι) (f : ι → Fin n) (hs : s.card ≤ n) :
    reading (projectedWord a s f) = Words.projected n a (Words.hist s f) := by
  let G := fun (t : Finset ι) (z : Plane n) =>
    (∏ i ∈ t, letter z (f i)) * axial a z^(n-t.card)
  have hg (t : Finset ι) (_ : t ∈ s.powerset) : Contour.Poly (G t) := by
    unfold G
    apply Contour.Poly.mul _ ((axial_poly a).pow _)
    apply Contour.Poly.prod
    exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)
  have he : projectedWord a s f = fun z =>
      ∑ t ∈ s.powerset, (∏ i ∈ s \ t, -a (f i)) * G t z :=
    funext (projectedWord_sum a s f hs)
  rw [he,reading_sum _ G _ hg,Words.projected_formula]
  refine sum_congr rfl fun t ht => ?_
  dsimp only [G]
  rw [read_retained a t f ((card_le_card (mem_powerset.mp ht)).trans hs)]
  split <;> ring

end

end NearTransversals
