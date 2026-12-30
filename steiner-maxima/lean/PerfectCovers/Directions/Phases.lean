module

public import PerfectCovers.Statement
public import NearTransversals.SingleGeometry
public import NearTransversals.TestProjection

@[expose] public section

/-! Product-one phase changes preserve the normalized stationary sum. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox NearTransversals.Geometry

variable {n : ℕ} {u z v : Point n}

theorem Equivalent.refl (u : Point n) : Equivalent u u :=
  ⟨fun _ => 1, fun _ => norm_one,by simp,fun _ _ => (one_mul _).symm⟩

theorem Equivalent.symm (h : Equivalent u z) : Equivalent z u := by
  obtain ⟨a,ha,hp,he⟩ := h
  refine ⟨fun i => (a i)⁻¹,fun i => by simp [ha],by simp [prod_inv_distrib,hp],?_⟩
  intro i x
  have hn : a i ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  rw [he,inv_mul_cancel_left₀ hn]

theorem Equivalent.trans (h : Equivalent u z) (g : Equivalent z v) : Equivalent u v := by
  obtain ⟨a,ha,hp,he⟩ := h
  obtain ⟨b,hb,hq,hf⟩ := g
  exact ⟨fun i => b i * a i,fun i => by simp [norm_mul,ha,hb],
    by rw [prod_mul_distrib,hq,hp,one_mul],fun i x => by rw [hf,he,mul_assoc]⟩

theorem Equivalent.overlap_norm (h : Equivalent u z) (hu : UnitBlocks u) (i : Fin 3) :
    ‖overlap u z i‖ = 1 := by
  obtain ⟨a,ha,_,he⟩ := h
  have hh : block z i = a i • block u i := funext (he i)
  change ‖herm (block u i) (block z i)‖ = 1
  rw [hh,herm_right,herm_self,show energy (block u i) = 1 from hu i,
    Complex.ofReal_one,mul_one,ha]

theorem Equivalent.form_eq (h : Equivalent u z) (w : Array3 n) : form w u = form w z := by
  obtain ⟨a,_,hp,he⟩ := h
  have hh : z = rescale a u := funext fun p => he p.1 p.2
  rw [hh,rescale_form,hp,one_mul]

theorem Equivalent.Z_eq (h : Equivalent u z) : Z u = Z z := by
  obtain ⟨a,_,hp,he⟩ := h
  have hh : z = rescale a u := funext fun p => he p.1 p.2
  rw [Z,Z,hh,rescale_test,hp,one_pow,one_mul]

theorem Z_le (hu : UnitBlocks u) : ‖Z u‖ ≤ 1 := by
  rw [Z,Complex.norm_conj,test_blocks,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => blockTest_unit (hu i))

theorem Representatives.sum_eq {w : Array3 n} {P : Point n → Prop} {ε : ℝ}
    {A B : Finset (Point n)} (hA : Representatives w ε P A)
    (hB : Representatives w ε P B) : stationarySum w A = stationarySum w B := by
  have ht (x : Point n) (hx : x ∈ A) := hB.complete x (hA.good x hx).1 (hA.good x hx).2
  choose f hf he using ht
  unfold stationarySum
  refine sum_bij f hf ?_ ?_ ?_
  · intro x hx y hy hxy
    have hh := he x hx
    rw [hxy] at hh
    exact hA.distinct x hx y hy (hh.symm.trans (he y hy))
  · intro y hy
    obtain ⟨x,hx,h⟩ := hA.complete y (hB.good y hy).1 (hB.good y hy).2
    exact ⟨x,hx,hB.distinct _ (hf x hx) _ hy ((he x hx).trans h)⟩
  · intro x hx
    rw [(he x hx).form_eq w,(he x hx).Z_eq]

theorem Equivalent.uniform {u v : Point n} (h : Equivalent u v)
    (h1 : OneBlock.Uniform u) (h2 : OneBlock.Uniform v) (hu : UnitBlocks u) :
    ∃ c : ℂ, c^3 = 1 ∧ v = c • u := by
  obtain ⟨a,_,hp,he⟩ := h
  have hex : ∃ x, u (0,x) ≠ 0 := by
    by_contra! h
    simpa [h] using hu 0
  obtain ⟨x,hx⟩ := hex
  have h (i : Fin 3) : a i = a 0 := by
    apply mul_right_cancel₀ hx
    rw [← h1 i 0 x,← he,h2 i 0 x,h1 i 0 x,he 0 x]
  refine ⟨a 0,?_,?_⟩
  · simpa only [h,prod_const,card_univ,Fintype.card_fin] using hp
  · funext p
    change v (p.1,p.2) = a 0 * u (p.1,p.2)
    rw [he,h]

end

end PerfectCovers
