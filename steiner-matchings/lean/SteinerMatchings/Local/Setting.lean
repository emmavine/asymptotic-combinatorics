module

public import SteinerMatchings.Budget.Gain
public import SteinerMatchings.Series
public import SteinerMatchings.Diagonal.Conclusion

@[expose] public section

/-! Three types of sector and the discrepancy at a single order. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows Budget

namespace Local

variable {n r R k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {α B t K e : ℝ}

structure Setting (w : Table (r+2) n) (v : Vec (Fin n)) (D : Finset (Fin n))
    (R k h p : ℕ) (t : ℝ) : Prop where
  data : Matrices.Data w v
  deleted : D.card ≤ R
  order : 4 ≤ n
  many : 4*R ≤ n
  high : 1-value w v ≤ t
  total : (r+2)*k+h+D.card=n
  role : (p = 0 ∧ v = Laws.center n) ∨ (p = h ∧ Laws.linear v = 0 ∧
    (3 ≤ h ∨ (h = 2 ∧ D = ∅)))

theorem Setting.mode (g : Setting w v D R k h p t) : FreeMode v h p := by
  rcases g.role with ⟨hp,hv⟩|⟨hp,hv,_⟩
  · exact Or.inl ⟨hv,hp⟩
  · exact Or.inr ⟨hv,hp⟩

theorem Setting.cases_free (g : Setting w v D R k h p t) : p = 0 ∨ 2 ≤ p := by
  rcases g.role with ⟨hp,_⟩|⟨hp,_,hh|⟨hh,_⟩⟩ <;> omega

theorem Setting.axis (g : Setting w v D R k h p t) (hp : p = 0) : v = Laws.center n := by
  rcases g.role with ⟨_,hv⟩|⟨hu,_,hh|⟨hh,_⟩⟩
  · exact hv
  all_goals omega

theorem Setting.boundary (g : Setting w v D R k h p t) (hp : p = 2) :
    Laws.linear v = 0 ∧ D = ∅ ∧ (r+2)*k+2=n := by
  rcases g.role with ⟨hu,_⟩|⟨hu,hv,hh|⟨hh,hD⟩⟩
  · omega
  · omega
  · have he := g.total
    rw [hh,hD,card_empty,Nat.add_zero] at he
    exact ⟨hv,hD,he⟩

def discrepancy (w : Table (r+2) n) (v : Vec (Fin n)) (D : Finset (Fin n))
    (k p l j : ℕ) : ℂ :=
  (Scalar.units n p:ℂ) * Rows.orderTerm w D k p l v j +
    (if p = 2 then (Rows.lead w v k j:ℂ) * Diagonal.signal v else 0) -
    (if j+p = 0 then 1 else 0)

theorem discrepancy_zero (g : Setting w v D R k h p t) (h0 : j+p=0) (l : ℕ) :
    discrepancy w v D k p l j = 0 := by
  obtain ⟨hj,hp⟩ := Nat.add_eq_zero_iff.mp h0
  have he := g.axis hp
  subst j p v
  simp [discrepancy,center_zero D k l g.data,Scalar.units]

theorem discrepancy_norm (hp : p ≠ 2) (h0 : 0 < j+p) (w : Table (r+2) n)
    (v : Vec (Fin n)) (D : Finset (Fin n)) (k l : ℕ) :
    ‖discrepancy w v D k p l j‖ = Scalar.units n p * ‖Rows.orderTerm w D k p l v j‖ := by
  rw [discrepancy,if_neg hp,if_neg h0.ne',add_zero,sub_zero,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (units_nonneg _ _)]

end Local

end

end SteinerMatchings
