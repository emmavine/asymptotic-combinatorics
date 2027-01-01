module

public import ArrayPermanents.Caps.Damping
public import NearTransversals.SingleScale

@[expose] public section

/-! Homogeneous scaling and the arithmetic-geometric mean across parts. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi Caps
open NearTransversals.OneBlock (normalize_vector)

namespace Radial

variable {d n : ℕ} {u v z : Bundle d n} {w : Weights d n} {A : Finset (Bundle d n)}
  {α ε δ : ℝ}

def stretch (r : Fin d → ℂ) (z : Bundle d n) : Point d n :=
  Caps.join (fun i => r i • z i)

theorem main_stretch (w : Weights d n) (r : Fin d → ℂ) (z : Bundle d n) :
    main w (stretch r z) = (∏ i, r i) * main w (Caps.join z) := shift _ _ _

theorem free_stretch (r : Fin d → ℂ) (z : Bundle d n) :
    free (stretch r z) = (∏ i, r i) * free (Caps.join z) := by
  have he (i : Fin d) : Laws.linear (r i • z i) = r i * Laws.linear (z i) := by
    rw [← origin_herm,NearTransversals.herm_right,origin_herm]
  change (∏ i, Laws.linear (r i • z i)) = _ * (∏ i, Laws.linear (z i))
  simp_rw [he,prod_mul_distrib]

theorem test_smul (x : Vec (Fin n)) (c : ℂ) :
    Laws.test ∅ (c • x) = c^n * Laws.test ∅ x := by
  simp only [Laws.test,compl_empty,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (√(n:ℝ):ℂ) c]
  simp [prod_mul_distrib]

theorem project_smul (l : ℕ) (u x : Vec (Fin n)) (c : ℂ) :
    Sectors.project ∅ l u (c • x) = c^n * Sectors.project ∅ l u x := by
  have hh := Sectors.residual_smul ∅ l {u} c x
  simp only [Sectors.residual,test_smul,sum_singleton,card_empty,Nat.sub_zero,mul_sub] at hh
  exact sub_right_inj.mp hh

theorem residual_stretch (l : ℕ) (A : Finset (Bundle d n)) (r : Fin d → ℂ)
    (z : Bundle d n) :
    Multi.residual l A (stretch r z) = (∏ i, r i)^n * Multi.residual l A (Caps.join z) := by
  have he (i : Fin d) : blocks (stretch r z) i = r i • z i := rfl
  have hh (i : Fin d) : blocks (Caps.join z) i = z i := rfl
  simp only [Multi.residual,test,cut,he,hh,test_smul,project_smul,prod_mul_distrib,
    prod_pow,mul_sub,mul_sum]

def cst (d : ℕ) := (√(d:ℝ))^d

theorem cst_pos (hd : 0 < d) : 0 < cst d := by unfold cst; positivity

theorem cst_one (hd : 0 < d) : 1 ≤ cst d := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_pow₀ (by simpa using sqrt_le_sqrt hh)

theorem volume_bound (hd : 0 < d) (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i)
    {R : ℝ} (hR : 0 ≤ R) (he : ∑ i, r i ^ 2 = R^2) :
    cst d * (∏ i, r i) ≤ R^d := by
  have hp := cst_pos hd
  by_cases hz : R = 0
  · have hm : (∏ i, r i) = 0 := by
      let i : Fin d := ⟨0,hd⟩
      have hh := single_le_sum (f := fun i => r i^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [he,hz] at hh
      exact prod_eq_zero (mem_univ i) (by nlinarith)
    rw [hm,mul_zero]
    positivity
  have ht : 0 < R := lt_of_le_of_ne hR (Ne.symm hz)
  let a := fun i => (d:ℝ) * (r i)^2/R^2
  have hh : ∑ i, (a i - 1) = 0 := by
    simp only [a,sum_sub_distrib,← sum_div,← mul_sum,he,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have hu : ∏ i, a i ≤ 1 := by
    have hh' (i : Fin d) : a i ≤ exp (a i-1) := by linarith only [add_one_le_exp (a i-1)]
    refine (prod_le_prod₀ (fun i _ => by unfold a; positivity) (fun i _ => hh' i)).trans_eq ?_
    rw [← exp_sum,hh,exp_zero]
  simp only [a,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow] at hu
  rw [← sq_le_sq₀ (mul_nonneg hp.le (prod_nonneg fun i _ => hr i)) (by positivity),
    mul_pow,cst,← pow_mul,Nat.mul_comm d 2,pow_mul,sq_sqrt (Nat.cast_nonneg _),
    ← pow_mul R,Nat.mul_comm d 2,pow_mul R]
  exact (div_le_one (by positivity)).mp hu

theorem normalize (hd : 0 < d) (hn : 0 < n) (y : Space (Coord d n)) :
    ∃ (r : Fin d → ℂ) (z : Bundle d n), unit z ∧ readVec y = stretch r z ∧
      cst d * ‖∏ i, r i‖ ≤ ‖y‖^d := by
  let x := fun i => writeVec (blocks (readVec y) i)
  choose z hz he using fun i => normalize_vector hn (x i)
  refine ⟨fun i => (‖x i‖:ℂ),z,hz,?_,?_⟩
  · funext p
    exact congrFun (he p.1) p.2
  · simp only [norm_prod,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    have hb := Direct.block_decomp (readVec y)
    rw [write_read] at hb
    exact volume_bound hd _ (fun _ => norm_nonneg _) (norm_nonneg _) hb.symm

end Radial

end

end ArrayPermanents
