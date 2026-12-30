module

public import ArcMarginals.VdW.SourceBetheLower
public import ArcMarginals.VdW.SourceStableReindex

@[expose] public section

/-!
# The Bethe lower bound for all admissible matrices

The bound of `ArcMarginals.VdW` concerns positive matrices indexed by `Fin n` with `2 ≤ n`. One passes to the limit in
the marginals and then in the weights. The sizes zero and one are treated separately.
-/

open Finset Real Filter Topology BeyondBethe

noncomputable section

namespace BetheBound

lemma le_at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 < t → t < 1 → f t ≤ g t) : f 0 ≤ g 0 := by
  refine le_of_tendsto_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  filter_upwards [h₀, h₁] with t ht ht' using h t ht ht'

lemma objective_continuous {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (X : ℝ → Matrix ι ι ℝ) (hc : ∀ i j, Continuous fun t => X t i j) :
    Continuous (fun t => exp (betheObjective A (X t))) := by
  unfold betheObjective betheRowObjective
  apply continuous_exp.comp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((hc i j).mul continuous_const).add (continuous_negMulLog.comp (hc i j))).add
    (continuous_mul_log.comp (continuous_const.sub (hc i j)))

theorem positive_fin {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : BeyondBethe.Matrix.Positive A) (hX : IsDoublyStochastic X) :
    exp (betheObjective A X) ≤ A.permanent := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [betheObjective, Matrix.permanent_isEmpty]
    · have h : X 0 0 = 1 := by simpa using hX.row_sum 0
      simp [betheObjective, betheRowObjective, h, negMulLog,
        exp_log (hA 0 0)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t i j => (1-t) * X i j + t / n
  have hy : Y 0 = X := by ext i j; simp [Y]
  rw [← hy]
  refine le_at_zero (objective_continuous A Y fun _ _ => by unfold Y; fun_prop)
    (continuous_const (y := A.permanent)) ?_
  intro t ht ht'
  have hpos (i j) : 0 < Y t i j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hX.1 i j)) (div_pos ht hn0)
  have hds : IsDoublyStochastic (Y t) := by
    refine ⟨fun i j => (hpos i j).le, fun i => ?_, fun j => ?_⟩
    · unfold Y
      rw [sum_add_distrib, ← mul_sum, hX.row_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
      ring
    · unfold Y
      rw [sum_add_distrib, ← mul_sum, hX.col_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
      ring
  exact exp_betheObjective_le_permanent_of_stableCoefficient hn
    anariOveisGharanStableCoefficient.{0} hA hds hpos

theorem admissible_fin {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : Matrix.Nonnegative A) (hX : BetheAdmissible A X) :
    exp (betheObjective A X) ≤ A.permanent := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t i j => A i j + t
  have he : (M 0).permanent = A.permanent := by simp [M]
  rw [← he]
  refine le_at_zero (continuous_const (y := exp (betheObjective A X)))
    (g := fun t => (M t).permanent) (by unfold M Matrix.permanent; fun_prop) ?_
  intro t ht _
  have hp : BeyondBethe.Matrix.Positive (M t) :=
    fun i j => add_pos_of_nonneg_of_pos (hA i j) ht
  refine le_trans (Real.exp_le_exp.mpr ?_) (positive_fin hp hX.1)
  unfold betheObjective betheRowObjective
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases ha : A i j = 0
  · simp [hX.2 i j ha]
  · have hl := log_le_log ((hA i j).lt_of_ne (Ne.symm ha))
      (show A i j ≤ M t i j from le_add_of_nonneg_right ht.le)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl (hX.1.1 i j)) le_rfl) le_rfl

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The permanent after a simultaneous change of the two index sets. -/
lemma permanent_equiv (e : α ≃ β) (A : Matrix α α ℝ) :
    Matrix.permanent (fun i j => A (e.symm i) (e.symm j) : Matrix β β ℝ) =
      A.permanent := by
  symm
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply]

/-- Gurvits's bound without restriction on the size or the support, under the only condition that the zeros are
compatible. -/
theorem admissible {A X : Matrix α α ℝ} (hA : Matrix.Nonnegative A)
    (hX : BetheAdmissible A X) : exp (betheObjective A X) ≤ A.permanent := by
  let e := Fintype.equivFin α
  let B : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ :=
    fun i j => A (e.symm i) (e.symm j)
  let Y : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ :=
    fun i j => X (e.symm i) (e.symm j)
  have hB : Matrix.Nonnegative B := fun i j => hA _ _
  have hY : BetheAdmissible B Y := by
    refine ⟨⟨fun _ _ => hX.1.1 _ _, fun i => ?_, fun j => ?_⟩, fun _ _ => hX.2 _ _⟩
    · exact (e.symm.sum_comp (X (e.symm i))).trans (hX.1.row_sum _)
    · exact (e.symm.sum_comp (fun i => X i (e.symm j))).trans (hX.1.col_sum _)
  have he : betheObjective A X = betheObjective B Y := by
    unfold betheObjective betheRowObjective
    exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => by simp [B, Y]
  rw [he, ← permanent_equiv e A]
  exact admissible_fin hB hY

/-- The entropy part of the Bethe functional. -/
def entropy (X : Matrix α α ℝ) : ℝ :=
  ∑ i, ∑ j, (negMulLog (X i j) + (1-X i j) * log (1-X i j))

omit [DecidableEq α] in
lemma objective_split (A X : Matrix α α ℝ) :
    betheObjective A X = entropy X + ∑ i, ∑ j, X i j * log (A i j) := by
  unfold betheObjective betheRowObjective entropy
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring

/-- The correction to the entropy of the rows costs at most one per row. -/
theorem entropy_lower {X : Matrix α α ℝ} (hX : IsDoublyStochastic X) :
    (∑ i, ∑ j, negMulLog (X i j)) - Fintype.card α ≤ entropy X := by
  have hh (i j) : negMulLog (X i j) - X i j ≤
      negMulLog (X i j) + (1-X i j) * log (1-X i j) := by
    rcases (hX.entry_le_one i j).eq_or_lt with he | h
    · rw [he]; norm_num
    have hp : 0 < 1 - X i j := by linarith
    have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hl
    linarith
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hh i j)))
  simp [sum_sub_distrib, hX.row_sum]

end BetheBound
