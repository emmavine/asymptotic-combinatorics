module

public import SteinerMatchings.Rows.Powers

@[expose] public section

/-! Exact decomposition of every sector by order, with the orthogonal cutoff. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

variable {w : Table (r+2) n} {j p k h : ℕ}

open SteinerMatchings.Localization (bracket)

def item (w : Table (r+2) n) (D : Finset (Fin n)) (k p l : ℕ) (v : Vec (Fin n))
    {j : ℕ} (u : Choice r j) :=
  let R := bundle w v p u
  prefactor w v k j * (if degree R ≤ l then
    bracket (n-D.card) (build (n-D.card) R v) (Laws.test D) else 0)

def orderTerm (w : Table (r+2) n) (D : Finset (Fin n)) (k p l : ℕ) (v : Vec (Fin n)) (j : ℕ) :=
  ∑ u : Choice r j, item w D k p l v u

theorem profile_read (D : Finset (Fin n)) (k p l j : ℕ) (w : Table (r+2) n)
    (hv : energy v = 1) :
    prefactor w v k j * bracket (n-D.card) (profile w v p (n-D.card) j) (Sectors.project D l v) =
    orderTerm w D k p l v j := by
  have he := Sectors.bracket_sum (m := n-D.card) (univ : Finset (Choice r j))
    (fun u => build (n-D.card) (bundle w v p u) v) (fun _ => 1)
    (fun _ _ => build_poly _ _ _) (Sectors.project_poly D l v)
  simp only [one_mul] at he
  unfold profile
  rw [he,mul_sum,orderTerm]
  refine sum_congr rfl fun u _ => ?_
  rw [Sectors.read_degree D l hv (build_poly _ _ _) (build_degree _ _ hv)]
  rfl

theorem sector_eq (D : Finset (Fin n)) (α : ℝ) (hd : Matrices.Data w v)
    (hf : FreeMode v h p) (hm : (r+2)*k+h+D.card=n) :
    Sectors.sector w D k h α v =
      ∑ j ∈ range (k+1), orderTerm w D k p ⌊α*n⌋₊ v j := by
  have he : (r+2)*k+h=n-D.card := by omega
  rw [Sectors.sector,power_expansion hd hf he,
    Sectors.bracket_sum _ _ _ (fun j _ => profile_poly _ _ _ _ j) (Sectors.project_poly _ _ _)]
  exact sum_congr rfl fun j _ => profile_read _ _ _ _ _ _ hd.unit

theorem item_zero {D : Finset (Fin n)} {l : ℕ} {u : Choice r j}
    (hu : ¬degree (bundle w v p u) ≤ l) (k : ℕ) : item w D k p l v u = 0 := by
  simp only [item,if_neg hu,mul_zero]

theorem outside {l : ℕ} (hp : l < j+p) (w : Table (r+2) n)
    (D : Finset (Fin n)) (k : ℕ) (v : Vec (Fin n)) : orderTerm w D k p l v j = 0 := by
  apply sum_eq_zero
  intro u _
  apply item_zero
  have := degree_ge w v p u
  omega

theorem prefactor_norm (h : Matrices.Data w v) (k j : ℕ) :
    ‖prefactor w v k j‖ = (k.choose j:ℕ) * (value w v)^(k-j) := by
  rw [prefactor,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h.pos]

end Rows

end

end SteinerMatchings
