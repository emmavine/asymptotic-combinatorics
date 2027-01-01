module

/- Adapted from ProperPlex/Covariance/Penalty.lean of the library ProperPlex. -/

public import Splitting.Port.Fourier.Base
public import ProperPlex.Phases.SteinerQuad
public import ProperPlex.Selection.Geometry

@[expose] public section

namespace ProperPlex.Covariance
open Finset

noncomputable section

open Selection Probabilities Fourier
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {m n r ρ q w : ℕ} {b : Fin m} {A : E → Finset V}
  {α : ℝ} {k : Fin m → ℕ} {D G : Finset E} {X : Finset V}
  {p : E → Fin m → ℝ} {x y : Angles b V}

/-- The extra term kills precisely the real gauge directions on each colour. -/
def penaltyMap (A : E → Finset V) (q w : ℕ) (z : V → ℝ) (v : V) : ℝ :=
  (q : ℝ) * z v + (w : ℝ) / 3 * (∑ u, z u) - starSum A (cellSum A z) v

def penalty (A : E → Finset V) (q w : ℕ) (f g : V → ℝ) : ℝ :=
  ∑ v, f v * penaltyMap A q w g v

theorem penalty_eq (A : E → Finset V) (q w : ℕ) (f g : V → ℝ) :
    penalty A q w f g = (q : ℝ) * (∑ v, f v * g v) +
      (w : ℝ) / 3 * (∑ v, f v) * (∑ v, g v) -
      ∑ e, cellSum A f e * cellSum A g e := by
  simp only [penalty, penaltyMap,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [← Phases.incidence_product]
  rw [← sum_mul]
  have he : ∑ v, f v * ((q : ℝ) * g v) = ∑ v, (q : ℝ) * (f v * g v) :=
    sum_congr rfl fun v _ => mul_left_comm _ _ _
  rw [he, ← Finset.mul_sum]
  ring

theorem penalty_symm (A : E → Finset V) (q w : ℕ) (f g : V → ℝ) :
    penalty A q w f g = penalty A q w g f := by
  rw [penalty_eq,penalty_eq,show (∑ v, f v * g v) = ∑ v, g v * f v from
    sum_congr rfl fun _ _ => mul_comm _ _,show (∑ e, cellSum A f e * cellSum A g e) =
      ∑ e, cellSum A g e * cellSum A f e from sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem penalty_cells (ht : triples A) (hl : WeightLaw A q w) (g : V → ℝ) (e : E) :
    cellSum A (penaltyMap A q w g) e = 0 := by
  have he := hl.psi_letters g e
  rw [psi_expansion] at he
  rw [cellSum,cellSum] at he
  rw [cellSum]
  simp only [penaltyMap,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    sum_const,nsmul_eq_mul,ht e]
  push_cast
  linarith only [he]

theorem penalty_total (ht : triples A) (hr : regular A ρ) (hρ : 0 < ρ)
    (hl : WeightLaw A q w) (g : V → ℝ) : ∑ v, penaltyMap A q w g v = 0 := by
  have he := hr.full.sum_letters (penaltyMap A q w g)
  simp only [penalty_cells ht hl,sum_const_zero,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

theorem penalty_sq (ht : triples A) (hr : regular A ρ) (hρ : 0 < ρ)
    (hl : WeightLaw A q w) (g : V → ℝ) :
    (∑ v, (penaltyMap A q w g v)^2) = (q : ℝ) * penalty A q w g g := by
  let z := penaltyMap A q w g
  have he := penalty_eq A q w z g
  simp only [z,penalty_total ht hr hρ hl,penalty_cells ht hl, mul_zero,zero_mul,
    sum_const_zero,add_zero,sub_zero] at he
  rw [show ∑ v, penaltyMap A q w g v * g v = ∑ v, g v * penaltyMap A q w g v from
    sum_congr rfl fun _ _ => mul_comm _ _] at he
  simpa only [penalty,z,pow_two] using he

theorem penalty_nonneg (ht : triples A) (hr : regular A ρ) (hρ : 0 < ρ)
    (hl : WeightLaw A q w) (hq : 0 < q) (g : V → ℝ) :
    0 ≤ penalty A q w g g := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (q : ℝ))
  rw [← penalty_sq ht hr hρ hl]
  exact sum_nonneg fun _ _ => sq_nonneg _

end

end ProperPlex.Covariance
