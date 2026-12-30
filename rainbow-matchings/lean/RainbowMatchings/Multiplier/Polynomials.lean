module

public import RainbowMatchings.Multiplier.Sums

@[expose] public section

/-! Interpolation gives polynomials of degree at most twice the order. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Polynomial

namespace OrderPoly

def liftIndex (P : Polynomial ℝ) : Polynomial ℝ := P.comp (X+1)

def leftFactor : Polynomial ℝ := C 3 * X + C 2

def rightFactor : Polynomial ℝ := (C 2 * X + 1)*(X+1)

theorem lift_degree (P : Polynomial ℝ) : (liftIndex P).natDegree ≤ P.natDegree := by
  apply natDegree_comp_le.trans
  simp

theorem left_degree : leftFactor.natDegree ≤ 1 := by
  unfold leftFactor
  rw [natDegree_add_C]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem right_degree : rightFactor.natDegree ≤ 2 := by
  apply natDegree_mul_le.trans
  rw [natDegree_add_one,natDegree_add_one]
  exact Nat.add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) natDegree_X_le

theorem lift_eval (P : Polynomial ℝ) (j : ℕ) :
    (liftIndex P).eval (j:ℝ) = P.eval ((j+1:ℕ):ℝ) := by
  simp [liftIndex,eval_comp]

theorem left_eval (j : ℕ) : leftFactor.eval (j:ℝ) = A j := by simp [leftFactor,A]

theorem right_eval (j : ℕ) : rightFactor.eval (j:ℝ) = B j := by simp [rightFactor,B]

theorem interpolated (r : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 2*r ∧ ∀ j : ℕ, P.eval (j:ℝ) = p r j := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => exact ⟨1,by simp,fun j => by simp [initial]⟩
    | succ r =>
      obtain ⟨P,hP,hE⟩ := ih r (Nat.lt_succ_self _)
      have hd : ∃ T : Polynomial ℝ, T.natDegree ≤ 2*r ∧
          ∀ j : ℕ, T.eval (j:ℝ) = B j * prev r (j+1) := by
        cases r with
        | zero => exact ⟨0,by simp,fun j => by simp [prev]⟩
        | succ k =>
          obtain ⟨Q,hQ,hF⟩ := ih k (by omega)
          refine ⟨rightFactor * liftIndex Q,natDegree_mul_le.trans ?_,?_⟩
          · have hq := (lift_degree Q).trans hQ
            have hb := right_degree
            omega
          · intro j
            rw [eval_mul,right_eval,lift_eval,hF]
            rfl
      obtain ⟨T,ht,he⟩ := hd
      let S := (leftFactor * liftIndex P - P) - T
      have hs : S.natDegree ≤ 2*r+1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
        refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by omega))
        have hq := (lift_degree P).trans hP
        have ha := left_degree
        omega
      obtain ⟨Q,hQ,hF⟩ := discrete S
      refine ⟨Q,by omega,?_⟩
      intro j
      rw [hF]
      have hsum : ∀ i : ℕ, S.eval (i:ℝ) = p (r+1) (i+1) - p (r+1) i := by
        intro i
        rw [difference]
        simp only [S,eval_sub,eval_mul,left_eval,lift_eval,hE,he]
      simp_rw [hsum]
      rw [sum_range_sub,empty,sub_zero]

theorem polynomials : ∃ P, Multipliers P := by
  choose P hP he using interpolated
  exact ⟨P,fun r => ⟨hP r,he r⟩⟩

end OrderPoly

end

end RainbowMatchings
