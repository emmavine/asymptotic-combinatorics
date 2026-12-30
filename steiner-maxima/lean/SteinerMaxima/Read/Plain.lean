module

public import SteinerMatchings.Reading.Initial
public import SteinerMaxima.Equations.Test

@[expose] public section

/-! Homogeneous forms and multiplication by a scaled coordinate. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour SteinerMatchings SteinerMatchings.Directions SteinerMatchings.Localization SteinerMatchings.Design Shift Tensor

namespace Read

variable {n : ℕ}
variable {v : Vec (Fin n)} {m q : ℕ} {P Q : Vec (Fin n) → ℂ} {H : Site n}

/-- A homogeneous form written in the normalized word basis. -/
inductive Plain (n : ℕ) : ℕ → (Vec (Fin n) → ℂ) → Prop
  | basis {ι : Type} [Fintype ι] {m : ℕ} (f : ι → Fin n) (hc : Fintype.card ι = m) :
      Plain n m (wordProduct f)
  | linear {ι : Type} [Fintype ι] {m : ℕ} (a : ι → ℂ) (F : ι → Vec (Fin n) → ℂ)
      (h : ∀ i, Plain n m (F i)) : Plain n m (fun z => ∑ i, a i * F i z)

lemma Plain.poly (h : Plain n m P) : Contour.Poly P := by
  induction h with
  | basis f _ => exact wordProduct_poly f
  | linear a F _ ih =>
    exact Contour.Poly.sum _ (f:=fun i z => a i * F i z)
      fun i _ => (Contour.Poly.const _).mul (ih i)

lemma Plain.scale (h : Plain n m P) (c : ℂ) : Plain n m (fun z => c * P z) := by
  simpa using Plain.linear (fun _ : Unit => c) (fun _ => P) (fun _ => h)

lemma axial (hn : 0 < n) (v : Vec (Fin n)) (m : ℕ) :
    Plain n m (fun z => herm v z ^ m) := by
  let B := fun _ : Fin m => Reading.axialCoefficients v
  have he : (fun z => herm v z ^ m) = Reading.productForm B := by
    funext z
    simp [Reading.productForm, B, Reading.axial_linear hn]
  let _ : DecidableEq (Fin m) := fun i j => Classical.propDecidable (i=j)
  rw [he, Reading.productForm_expand]
  exact Plain.linear _ _ (fun f => .basis f (Fintype.card_fin m))

def insertLetter {ι : Type} (x : Fin n) (f : ι → Fin n) : Unit ⊕ ι → Fin n :=
  Sum.elim (fun _ => x) f

lemma insert_eq (hn : 0 < n) (x : Fin n) {ι : Type} [Fintype ι] (f : ι → Fin n) :
    (fun z => scaled z x * wordProduct f z) =
      fun z => (n:ℂ) * wordProduct (insertLetter x f) z := by
  funext z
  have hs := Laws.root_ne hn
  have hr : (Real.sqrt n : ℂ)^2 = n := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  simp only [wordProduct, Fintype.prod_sum_type, insertLetter, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_unique, Directions.scaled]
  field_simp
  rw [hr]
  ring

lemma Plain.letter (h : Plain n m P) (hn : 0 < n) (x : Fin n) :
    Plain n (m+1) (fun z => scaled z x * P z) := by
  induction h with
  | basis f hc =>
    rw [insert_eq hn]
    exact (Plain.basis (insertLetter x f) (by rw [Fintype.card_sum, Fintype.card_unit, hc, add_comm])).scale _
  | linear a F _ ih =>
    have he (z : Vec (Fin n)) : scaled z x * (∑ i, a i * F i z) =
        ∑ i, a i * (scaled z x * F i z) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp only [he]
    exact Plain.linear a _ ih

end Read

end

end SteinerMaxima
