module

public import NearTransversals.ComplexMoment

@[expose] public section

/-! Block factorization of the three-part pairing against the square-free test. -/

namespace NearTransversals

open MeasureTheory Contour Prox Finset
open scoped ComplexConjugate

noncomputable section

abbrev Plane (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

def joinBlocks (n : ℕ) : (Fin 3 → Plane n) ≃ᵐ Point n where
  toFun z p := z p.1 p.2
  invFun z i x := z (i,x)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun (z : Fin 3 → Plane n) (p : Coord n) => z p.1 p.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (z : Point n) (i : Fin 3) (x : Fin n) => z (i,x))
    fun_prop

theorem joinBlocks_volume (n : ℕ) : MeasurePreserving (joinBlocks n) := by
  refine ⟨(joinBlocks n).measurable,Eq.symm ?_⟩
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (joinBlocks n).measurable (MeasurableSet.univ_pi hs)]
  have he : joinBlocks n ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun x => s (i,x))) := by
    ext z
    simp [Set.mem_pi,joinBlocks]
  rw [he,volume_pi_pi,Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => volume_pi_pi _

def reading (G : Plane n → ℂ) : ℂ :=
  (∫ z, original G blockTest z) / ((Real.pi:ℂ)^n * n.factorial)

theorem block_original (F : Fin 3 → Plane n → ℂ) (z : Fin 3 → Plane n) :
    original (fun y : Point n => ∏ i, F i (block y i)) test (joinBlocks n z) =
      ∏ i, original (F i) blockTest (z i) := by
  have he : test (joinBlocks n z) = ∏ i, blockTest (z i) := rfl
  simp only [original,he,map_prod,Fintype.sum_prod_type,← sum_neg_distrib,
    Complex.exp_sum,prod_mul_distrib]
  rfl

theorem pairing_blocks (F : Fin 3 → Plane n → ℂ) :
    pairing (fun y : Point n => ∏ i, F i (block y i)) test = ∏ i, reading (F i) := by
  let G := fun y : Point n => ∏ i, F i (block y i)
  change (∫ z, original G test z) / _ = _
  rw [← (joinBlocks_volume n).integral_comp']
  dsimp only [G]
  simp only [block_original,reading,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,Coord,Fintype.card_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun i z => original (F i) blockTest z),
    mul_pow,← pow_mul,Nat.mul_comm n 3]

theorem blockTest_poly (n : ℕ) : Contour.Poly (blockTest (n := n)) := by
  unfold blockTest
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem reading_sum {ι : Type*} (s : Finset ι) (G : ι → Plane n → ℂ) (a : ι → ℂ)
    (hG : ∀ i ∈ s, Contour.Poly (G i)) :
    reading (fun z => ∑ i ∈ s, a i * G i z) = ∑ i ∈ s, a i * reading (G i) := by
  have he : original (fun z => ∑ i ∈ s, a i * G i z) blockTest =
      fun z => ∑ i ∈ s, a i * original (G i) blockTest z := by
    funext z
    simp only [original,sum_mul,mul_assoc]
  unfold reading
  rw [he,integral_finsetSum s (f := fun i z => a i * original (G i) blockTest z)
    (fun i hi => (original_integrable (hG i hi) (blockTest_poly n)).const_mul _),sum_div]
  exact sum_congr rfl fun _ _ => by rw [integral_const_mul,mul_div_assoc]

end

end NearTransversals
