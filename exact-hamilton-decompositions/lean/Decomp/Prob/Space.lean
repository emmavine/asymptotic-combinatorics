module

public import ArcMarginals.Common.FiniteProbability

@[expose] public section

/-!
# Finite product spaces: one coordinate, two copies, telescoping

`double P` is the space of two independent copies `X, X'` of the variables. `mix T` takes `X'` on `T` and `X` elsewhere.
* `prob_hit`: a coordinate takes a value determined by the others with probability at most `u`.
* `cov_le`: covariance of two functions with values in `[0, 1]` by replacing the variables one after the other.
* `efron_stein`: the inequality of Efron and Stein.
-/

noncomputable section

namespace Decomp.Prob

open Finset Function ArcMarginals

variable (P : FinProd)

lemma expect_add (f g : P.Outcome → ℝ) : P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  unfold FinProd.expect
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by ring

lemma expect_sub (f g : P.Outcome → ℝ) : P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  unfold FinProd.expect
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

lemma expect_sum {α : Type*} (s : Finset α) (f : α → P.Outcome → ℝ) :
    P.expect (fun ω => ∑ a ∈ s, f a ω) = ∑ a ∈ s, P.expect (f a) := by
  unfold FinProd.expect
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => mul_sum _ _ _

lemma expect_nonneg {f : P.Outcome → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect f :=
  sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (h ω)

lemma abs_expect_le (f : P.Outcome → ℝ) : |P.expect f| ≤ P.expect fun ω => |f ω| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
  rw [abs_mul, abs_of_nonneg (P.weight_nonneg ω)]

lemma prob_le_one (A : P.Outcome → Prop) : P.prob A ≤ 1 := by
  classical
  rw [FinProd.prob_eq_expect]
  refine (ExpectTools.expect_mono'' P (g := fun _ => 1) fun ω => ?_).trans_eq (P.expect_const 1)
  split_ifs <;> norm_num

lemma prob_congr {A B : P.Outcome → Prop} (h : ∀ ω, A ω ↔ B ω) : P.prob A = P.prob B :=
  congrArg P.prob (funext fun ω => propext (h ω))

/-- A coordinate takes a value determined by the others. -/
lemma prob_hit {κ : Type*} [DecidableEq κ] (i : P.ι) (π : P.Ω i → κ) {u : ℝ}
    (hu : ∀ k, ∑ a, (if π a = k then P.p i a else 0) ≤ u) (g : P.Outcome → κ) (hg : ∀ ω a, g (update ω i a) = g ω)
    (A : P.Outcome → Prop) (hA : ∀ ω a, A (update ω i a) ↔ A ω) :
    P.prob (fun ω => π (ω i) = g ω ∧ A ω) ≤ u * P.prob A := by
  classical
  rw [FinProd.prob_eq_expect, FinProd.prob_eq_expect, ExpectTools.expect_resample P _ i, ← ExpectTools.expect_const_mul'']
  refine ExpectTools.expect_mono'' P fun ω => ?_
  simp only [update_self, hg, hA]
  by_cases h : A ω
  · simpa [h] using hu (g ω)
  · simp [h]

/-- Two independent copies of the variables. -/
@[reducible] noncomputable def double : FinProd where
  ι := P.ι
  Ω i := P.Ω i × P.Ω i
  p i x := P.p i x.1 * P.p i x.2
  p_nonneg i x := mul_nonneg (P.p_nonneg i _) (P.p_nonneg i _)
  p_sum i := by rw [Fintype.sum_prod_type]; simp only [← mul_sum, P.p_sum, mul_one]

variable {P}

/-- `X'` on `T`, and `X` elsewhere. -/
def mix (T : Finset P.ι) (ω : (double P).Outcome) : P.Outcome := fun i => if i ∈ T then (ω i).2 else (ω i).1

/-- Exchange of the two copies on `T`. -/
def sw (T : Finset P.ι) (ω : (double P).Outcome) : (double P).Outcome := fun i => if i ∈ T then (ω i).swap else ω i

lemma sw_sw (T : Finset P.ι) (ω : (double P).Outcome) : sw T (sw T ω) = ω := by
  funext i; by_cases h : i ∈ T <;> simp [sw, h]

lemma weight_sw (T : Finset P.ι) (ω : (double P).Outcome) : (double P).weight (sw T ω) = (double P).weight ω := by
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ T <;> simp [sw, h, mul_comm]

lemma expect_sw (T : Finset P.ι) (f : (double P).Outcome → ℝ) :
    (double P).expect (fun ω => f (sw T ω)) = (double P).expect f := by
  have h := Equiv.sum_comp (Function.Involutive.toPerm (sw T) (sw_sw T)) fun ω => (double P).weight ω * f ω
  refine Eq.trans (sum_congr rfl fun ω _ => ?_) h
  change _ = (double P).weight (sw T ω) * f (sw T ω)
  rw [weight_sw]

lemma mix_sw (T : Finset P.ι) (ω : (double P).Outcome) : mix ∅ (sw T ω) = mix T ω := by
  funext i; by_cases h : i ∈ T <;> simp [sw, mix, h]

lemma mix_sw_single {T : Finset P.ι} {i : P.ι} (hi : i ∉ T) (ω : (double P).Outcome) :
    mix T (sw {i} ω) = mix (insert i T) ω := by
  funext j
  by_cases h : j = i
  · subst h; simp [sw, mix, hi]
  · by_cases hj : j ∈ T <;> simp [sw, mix, h, hj]

lemma mix_insert_sw_single {T : Finset P.ι} {i : P.ι} (hi : i ∉ T) (ω : (double P).Outcome) :
    mix (insert i T) (sw {i} ω) = mix T ω := by
  rw [← mix_sw_single hi, sw_sw]

lemma mix_single_sw {T : Finset P.ι} {i : P.ι} (hi : i ∉ T) (ω : (double P).Outcome) :
    mix {i} (sw T ω) = mix (insert i T) ω := by
  funext j
  by_cases h : j = i
  · subst h; simp [sw, mix, hi]
  · by_cases hj : j ∈ T <;> simp [sw, mix, h, hj]

lemma mix_single (i : P.ι) (ω : (double P).Outcome) : mix {i} ω = update (mix ∅ ω) i (ω i).2 := by
  funext j
  by_cases h : j = i
  · subst h; simp [mix]
  · simp [mix, h]

/-- The two copies, as a pair of outcomes. -/
def pairEquiv : (double P).Outcome ≃ P.Outcome × P.Outcome where
  toFun ω := (mix ∅ ω, mix univ ω)
  invFun x i := (x.1 i, x.2 i)
  left_inv ω := by funext i; simp [mix]
  right_inv x := by ext i <;> simp [mix]

lemma expect_double (Φ : P.Outcome → P.Outcome → ℝ) :
    (double P).expect (fun ω => Φ (mix ∅ ω) (mix univ ω)) = P.expect fun ω => P.expect fun η => Φ ω η := by
  have h := Equiv.sum_comp (pairEquiv (P := P)) fun x => P.weight x.1 * (P.weight x.2 * Φ x.1 x.2)
  have hw (ω : (double P).Outcome) : (double P).weight ω = P.weight (mix ∅ ω) * P.weight (mix univ ω) := by
    unfold FinProd.weight
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp [mix]
  unfold FinProd.expect
  calc _ = ∑ ω, P.weight (pairEquiv ω).1 * (P.weight (pairEquiv ω).2 * Φ (pairEquiv ω).1 (pairEquiv ω).2) :=
        sum_congr rfl fun ω _ => by rw [hw]; simp only [pairEquiv, Equiv.coe_fn_mk]; ring
    _ = _ := by
        rw [h, Fintype.sum_prod_type]
        refine sum_congr rfl fun ω _ => ?_
        simp only [mul_sum]

/-- **Telescoping.** The variables are replaced one after the other. -/
theorem cov_telescope (H H' : P.Outcome → ℝ) (β : P.ι → ℝ)
    (h : ∀ i T, i ∉ T → |(double P).expect fun ω => (H (mix ∅ ω) - H (mix {i} ω)) * (H' (mix T ω) - H' (mix (insert i T) ω))| ≤
      2 * β i) :
    |P.expect (fun ω => H ω * H' ω) - P.expect H * P.expect H'| ≤ ∑ i, β i := by
  have term (i : P.ι) (T : Finset P.ι) (hi : i ∉ T) :
      (double P).expect (fun ω => H (mix ∅ ω) * H' (mix T ω)) - (double P).expect (fun ω => H (mix ∅ ω) * H' (mix (insert i T) ω)) =
        (double P).expect (fun ω => (H (mix ∅ ω) - H (mix {i} ω)) * (H' (mix T ω) - H' (mix (insert i T) ω))) / 2 := by
    have h1 := expect_sw {i} fun ω : (double P).Outcome => H (mix ∅ ω) * (H' (mix T ω) - H' (mix (insert i T) ω))
    simp only [mix_sw, mix_sw_single hi, mix_insert_sw_single hi] at h1
    have h2 : (double P).expect (fun ω => H (mix ∅ ω) * (H' (mix T ω) - H' (mix (insert i T) ω))) =
        (double P).expect (fun ω => H (mix ∅ ω) * H' (mix T ω)) - (double P).expect (fun ω => H (mix ∅ ω) * H' (mix (insert i T) ω)) := by
      rw [← expect_sub]; exact FinProd.expect_congr _ fun ω => by ring
    have h3 : (double P).expect (fun ω => (H (mix ∅ ω) - H (mix {i} ω)) * (H' (mix T ω) - H' (mix (insert i T) ω))) =
        (double P).expect (fun ω => H (mix ∅ ω) * (H' (mix T ω) - H' (mix (insert i T) ω))) +
          (double P).expect (fun ω => H (mix {i} ω) * (H' (mix (insert i T) ω) - H' (mix T ω))) := by
      rw [← expect_add]; exact FinProd.expect_congr _ fun ω => by ring
    rw [h3, h1, ← h2]; ring
  have key : ∀ T : Finset P.ι, |(double P).expect (fun ω => H (mix ∅ ω) * H' (mix ∅ ω)) -
      (double P).expect (fun ω => H (mix ∅ ω) * H' (mix T ω))| ≤ ∑ i ∈ T, β i := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [sum_insert hi]
      have h1 := term i T hi
      have h2 := h i T hi
      have h3 : |(double P).expect (fun ω => (H (mix ∅ ω) - H (mix {i} ω)) * (H' (mix T ω) - H' (mix (insert i T) ω))) / 2| ≤ β i := by
        rw [abs_div, abs_two]; linarith
      rw [← h1] at h3
      have := abs_add_le ((double P).expect (fun ω => H (mix ∅ ω) * H' (mix ∅ ω)) - (double P).expect (fun ω => H (mix ∅ ω) * H' (mix T ω)))
        ((double P).expect (fun ω => H (mix ∅ ω) * H' (mix T ω)) - (double P).expect (fun ω => H (mix ∅ ω) * H' (mix (insert i T) ω)))
      rw [sub_add_sub_cancel] at this
      linarith
  have h1 := key univ
  rw [expect_double fun ω η => H ω * H' η, expect_double fun ω _ => H ω * H' ω] at h1
  simp only [P.expect_const, ExpectTools.expect_const_mul''] at h1
  have h2 : P.expect (fun ω => H ω * P.expect H') = P.expect H * P.expect H' := by
    rw [mul_comm (P.expect H), ← ExpectTools.expect_const_mul'']
    exact P.expect_congr fun ω => mul_comm _ _
  rwa [h2] at h1

/-- **Covariance.** If the replacement of the variable `i` changes both functions, then `B i` holds. -/
theorem cov_le {H H' : P.Outcome → ℝ} (H0 : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (H1 : ∀ ω, 0 ≤ H' ω ∧ H' ω ≤ 1)
    (B : P.ι → (double P).Outcome → Prop)
    (hB : ∀ i T ω, i ∉ T → H (mix ∅ ω) ≠ H (mix {i} ω) → H' (mix T ω) ≠ H' (mix (insert i T) ω) → B i ω) :
    |P.expect (fun ω => H ω * H' ω) - P.expect H * P.expect H'| ≤ ∑ i, (double P).prob (B i) := by
  classical
  refine cov_telescope H H' _ fun i T hi => (abs_expect_le _ _).trans ?_
  have h0 : (0 : ℝ) ≤ (double P).prob (B i) := (double P).prob_nonneg _
  refine le_trans ?_ (by linarith : (double P).prob (B i) ≤ _)
  rw [FinProd.prob_eq_expect]
  refine ExpectTools.expect_mono'' _ fun ω => ?_
  by_cases h1 : H (mix ∅ ω) = H (mix {i} ω)
  · rw [h1, sub_self, zero_mul, abs_zero]; split_ifs <;> norm_num
  by_cases h2 : H' (mix T ω) = H' (mix (insert i T) ω)
  · rw [h2, sub_self, mul_zero, abs_zero]; split_ifs <;> norm_num
  rw [if_pos (hB i T ω hi h1 h2), abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) ?_ <;> rw [abs_le]
  · constructor <;> linarith [H0 (mix ∅ ω), H0 (mix {i} ω), (H0 (mix ∅ ω)).1, (H0 (mix {i} ω)).1, (H0 (mix ∅ ω)).2, (H0 (mix {i} ω)).2]
  · constructor <;> linarith [(H1 (mix T ω)).1, (H1 (mix (insert i T) ω)).1, (H1 (mix T ω)).2, (H1 (mix (insert i T) ω)).2]

/-- One variable is replaced by an independent copy: from two copies to one coordinate. -/
lemma expect_replace (Φ : P.Outcome → P.Outcome → ℝ) (i : P.ι) :
    (double P).expect (fun ω => Φ (mix ∅ ω) (mix {i} ω)) = P.expect fun ω => ∑ b, P.p i b * Φ ω (update ω i b) := by
  have h := expect_double (P := P) fun ω η => Φ ω (update ω i (η i))
  have h1 (ω : (double P).Outcome) : mix {i} ω = update (mix ∅ ω) i (mix univ ω i) := by
    rw [mix_single]; simp [mix]
  simp only [h1, h]
  exact P.expect_congr fun ω => ExpectTools.expect_coord P i fun b => Φ ω (update ω i b)

/-- The expected square of the change of `h` if one variable is replaced by a copy, summed over the variables. -/
noncomputable def influence (h : P.Outcome → ℝ) (ω : P.Outcome) : ℝ :=
  ∑ i, ∑ b, P.p i b * (h ω - h (update ω i b)) ^ 2

lemma influence_nonneg (h : P.Outcome → ℝ) (ω : P.Outcome) : 0 ≤ influence h ω :=
  sum_nonneg fun i _ => sum_nonneg fun b _ => mul_nonneg (P.p_nonneg i b) (sq_nonneg _)

/-- **Efron-Stein.** -/
theorem efron_stein (h : P.Outcome → ℝ) :
    P.expect (fun ω => h ω ^ 2) - P.expect h ^ 2 ≤ P.expect (influence h) / 2 := by
  have h1 := cov_telescope h h (fun i => (double P).expect (fun ω => (h (mix ∅ ω) - h (mix {i} ω)) ^ 2) / 2) fun i T hi => by
    refine (abs_expect_le _ _).trans ?_
    have h2 := expect_sw T fun ω : (double P).Outcome => (h (mix ∅ ω) - h (mix {i} ω)) ^ 2
    simp only [mix_sw, mix_single_sw hi] at h2
    have h3 : (double P).expect (fun ω => |(h (mix ∅ ω) - h (mix {i} ω)) * (h (mix T ω) - h (mix (insert i T) ω))|) ≤
        (double P).expect (fun ω => 1 / 2 * (h (mix ∅ ω) - h (mix {i} ω)) ^ 2 + 1 / 2 * (h (mix T ω) - h (mix (insert i T) ω)) ^ 2) := by
      refine ExpectTools.expect_mono'' _ fun ω => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|h (mix ∅ ω) - h (mix {i} ω)| - |h (mix T ω) - h (mix (insert i T) ω)|),
        sq_abs (h (mix ∅ ω) - h (mix {i} ω)), sq_abs (h (mix T ω) - h (mix (insert i T) ω))]
    rw [expect_add, ExpectTools.expect_const_mul'', ExpectTools.expect_const_mul'', h2] at h3
    linarith
  have h4 : ∑ i, (double P).expect (fun ω => (h (mix ∅ ω) - h (mix {i} ω)) ^ 2) / 2 = P.expect (influence h) / 2 := by
    rw [← sum_div]
    congr 1
    unfold influence
    rw [expect_sum]
    exact sum_congr rfl fun i _ => expect_replace (fun ω η => (h ω - h η) ^ 2) i
  rw [h4] at h1
  have h5 : P.expect (fun ω => h ω * h ω) = P.expect fun ω => h ω ^ 2 := P.expect_congr fun ω => (sq _).symm
  rw [h5] at h1
  linarith [le_abs_self (P.expect (fun ω => h ω ^ 2) - P.expect h * P.expect h), sq (P.expect h)]

end Decomp.Prob
