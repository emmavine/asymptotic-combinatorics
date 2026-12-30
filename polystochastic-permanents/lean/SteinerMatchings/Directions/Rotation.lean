module

public import SteinerMatchings.Directions.Views

@[expose] public section

/-! Rotation and unit vectors in the two embeddings. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}

theorem homogeneous (w : Table d n) (c : ℂ) (v : Vec (Fin n)) :
    Laws.form w (c • v) = c^d * Laws.form w v := by
  simp only [Laws.form,evaluate,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem rotate (w : Table d n) (hd : 0 < d) (v : Vec (Fin n)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Laws.form w (c • v) = (‖Laws.form w v‖:ℂ) := by
  obtain ⟨b,hb,he⟩ := Geometry.align (Laws.form w v)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq b hd
  refine ⟨c,?_,by rw [homogeneous,hc,he]⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp
  rw [← norm_pow,hc,hb,one_pow]

theorem same (w : Table d n) (i : Fin d) (v : Vec (Fin n)) :
    atPlace w i v v = Laws.form w v := by
  have he : Function.update (fun _ : Fin d => v) i v = (fun _ => v) := by
    funext j
    simp [Function.update_apply]
  rw [atPlace,he]
  rfl

theorem sub_first {ι : Type*} [Fintype ι] (x y z : Vec ι) :
    herm (x-y) z = herm x z - herm y z := by
  simp [herm,sub_mul,sum_sub_distrib]

theorem unit_inner {ι : Type*} [Fintype ι] {x y : Vec ι} (hx : energy x = 1)
    (hy : energy y = 1) : ‖herm x y‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  exact (herm_bound _ _).trans_eq (by rw [hx,hy,mul_one])

theorem unit_norm {ι : Type*} [Fintype ι] {x : Vec ι} (hx : energy x = 1) :
    ‖writeVec x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,norm_write_sq,hx,one_pow]

end Directions

end

end SteinerMatchings
