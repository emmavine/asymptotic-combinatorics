module

public import ArrayPermanents.Maxima.Origin
public import SteinerMatchings.Sectors.Pair
public import NearTransversals.ProjectedRead

@[expose] public section

/-! Block pairings in arbitrary dimension and the two coefficient identities. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings MeasureTheory

namespace Multi

variable {d n : ℕ}

def blocks (z : Point d n) : Bundles.Bundle d n := fun i x => z (i,x)

def main (w : Weights d n) (z : Point d n) : ℂ := Bundles.form w (blocks z)

def free (z : Point d n) : ℂ := ∏ i, Laws.linear (blocks z i)

def power (w : Weights d n) (k : ℕ) (z : Point d n) : ℂ :=
  main w z ^ k * free z ^ (n-k)

def test (z : Point d n) : ℂ := ∏ i, Laws.test ∅ (blocks z i)

def cut (l : ℕ) (u : Bundles.Bundle d n) (z : Point d n) : ℂ :=
  ∏ i, Sectors.project ∅ l (u i) (blocks z i)

def residual (l : ℕ) (A : Finset (Bundles.Bundle d n)) (z : Point d n) : ℂ :=
  test z - ∑ u ∈ A, cut l u z

def pair (G P : Point d n → ℂ) : ℂ :=
  (∫ z, original G P z) / ((Real.pi:ℂ)^(Fintype.card (Coord d n)) * (n.factorial:ℂ)^d)

def sector (w : Weights d n) (k l : ℕ) (u : Bundles.Bundle d n) :=
  pair (power w k) (cut l u)

/-- Exact coefficient extraction in every positive dimension. -/
def Extraction (d : ℕ) : Prop := ∀ n : ℕ, 0 < n → ∀ w : Weights d n, ∀ k ≤ n,
    pair (power w k) test = (normalized w k:ℂ)

/-- The constant sector, including the endpoint before adding the other sectors. -/
def Central (d : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n, Polystochastic w →
    ∀ k ≤ n, ‖sector w k ⌊α*n⌋₊ (Bundles.origin d n) - 1 - (correction w k:ℂ)‖ ≤
      C / (n:ℝ)^(d-2)

def joinBlocks (d n : ℕ) : (Fin d → (Fin n → ℂ)) ≃ᵐ Point d n where
  toFun z p := z p.1 p.2
  invFun z i x := z (i,x)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun (z : Fin d → (Fin n → ℂ)) (p : Coord d n) => z p.1 p.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (z : Point d n) (i : Fin d) (x : Fin n) => z (i,x))
    fun_prop

theorem joinBlocks_volume (d n : ℕ) : MeasurePreserving (joinBlocks d n) := by
  refine ⟨(joinBlocks d n).measurable,Eq.symm ?_⟩
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (joinBlocks d n).measurable (MeasurableSet.univ_pi hs)]
  have he : joinBlocks d n ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun x => s (i,x))) := by
    ext z
    simp [Set.mem_pi,joinBlocks]
  rw [he,volume_pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => volume_pi_pi _

theorem block_original (F P : Fin d → (Fin n → ℂ) → ℂ) (z : Fin d → (Fin n → ℂ)) :
    original (fun y : Point d n => ∏ i, F i (blocks y i))
      (fun y => ∏ i, P i (blocks y i)) (joinBlocks d n z) =
      ∏ i, original (F i) (P i) (z i) := by
  simp only [original,map_prod,Fintype.sum_prod_type,← sum_neg_distrib,
    Complex.exp_sum,prod_mul_distrib]
  rfl

theorem pair_blocks (F P : Fin d → (Fin n → ℂ) → ℂ) :
    pair (fun y : Point d n => ∏ i, F i (blocks y i))
      (fun y => ∏ i, P i (blocks y i)) =
      ∏ i, Localization.bracket n (F i) (P i) := by
  rw [pair,← (joinBlocks_volume d n).integral_comp']
  simp only [block_original,Localization.bracket,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,Coord,Fintype.card_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i z => original (F i) (P i) z),
    mul_pow,← pow_mul,Nat.mul_comm n d]

end Multi

end

end ArrayPermanents
