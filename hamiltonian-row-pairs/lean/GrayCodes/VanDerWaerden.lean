module

public import GrayCodes.Definitions
public import GrayCodes.VdW.SourceBetheLower
public import GrayCodes.VdW.SourceStableReindex

@[expose] public section

/-!
# Proof of the weak van der Waerden bound (`GrayCodes.VdWBound`)

For a `d`-regular 0-1 relation on a finite type with `n` elements, the number of admissible permutations is at least `(d/e)^n`.

Ingredient: Gurvits's Bethe lower bound, `exp (bethe A X) ≤ per A` for `A` positive and `X` positive doubly stochastic
(`n ≥ 2`), ported from `nimaanari/formalization-beyond-bethe` (commit `325cda6`, Apache 2.0) into `GrayCodes/VdW/`.

Passage: for `0 < ε < 1`, take `A_ε = B + ε` (where `B` is the 0-1 matrix of the relation) and `X_ε = (1-ε)/d · B + ε/n`. Each
term of the Bethe objective is bounded below by a continuous function `L ε` of `ε`; letting `ε → 0⁺` (the permanent is
continuous in `ε`) gives `per B ≥ exp (n · d · (negMulLog (1/d) + (1-1/d) log (1-1/d)))`, and
`d · (…) = log d + (d-1) log (1-1/d) ≥ log d - 1`.
-/

open Finset Real Filter Topology

namespace GrayCodes.VdWProof

/-- Arithmetic: `d · (negMulLog (1/d) + (1-1/d) log (1-1/d)) = log d + (d-1) log (1-1/d)` is `≥ log d - 1`, since
`log (1-1/d) ≥ -1/(d-1)`. -/
lemma key_arith (d : ℕ) (hd : 1 ≤ d) :
    Real.log d - 1 ≤
      d * (Real.negMulLog (1 / d) + (1 - 1 / d) * Real.log (1 - 1 / d)) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0:ℝ) < d := by linarith
  have h1 : (d:ℝ) * Real.negMulLog (1 / d) = Real.log d := by
    rw [Real.negMulLog, one_div, Real.log_inv]; field_simp
  have h2 : -1 ≤ (d:ℝ) * ((1 - 1 / d) * Real.log (1 - 1 / d)) := by
    rcases eq_or_lt_of_le hd' with h | h
    · rw [← h]; simp
    · have hpos : 0 < 1 - 1 / (d:ℝ) := by
        rw [sub_pos, div_lt_one hdpos]; exact h
      have hlog := Real.one_sub_inv_le_log_of_pos hpos
      have hdm1 : (0:ℝ) < d - 1 := by linarith
      have e1 : (d:ℝ) * (1 - 1 / d) = d - 1 := by field_simp
      have hinv : (1 - 1 / (d:ℝ))⁻¹ = d / (d - 1) := by
        rw [show (1:ℝ) - 1 / d = (d - 1) / d by field_simp, inv_div]
      have e2 : ((d:ℝ) - 1) * (1 - d / (d - 1)) = -1 := by
        field_simp; ring
      rw [← mul_assoc, e1]
      rw [hinv] at hlog
      nlinarith [mul_le_mul_of_nonneg_left hlog hdm1.le]
  rw [mul_add, h1]; linarith

/-- Lower bound, continuous in `ε`, for the term `(i,j)` of the Bethe objective at `(A_ε, X_ε)`; `b` says whether the entry of the
0-1 matrix is 1. -/
noncomputable def L (n d : ℕ) (ε : ℝ) (b : Prop) [Decidable b] : ℝ :=
  if b then
    Real.negMulLog ((1 - ε) / d + ε / n) +
      (1 - ((1 - ε) / d + ε / n)) * Real.log (1 - ((1 - ε) / d + ε / n))
  else (1 - ε / n) * Real.log (1 - ε / n)

lemma L_continuous (n d : ℕ) (b : Prop) [Decidable b] : Continuous fun ε => L n d ε b := by
  unfold L
  split_ifs
  · have h1 : Continuous fun ε : ℝ => (1 - ε) / d + ε / n := by fun_prop
    have h2 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
    exact (Real.continuous_negMulLog.comp h1).add
      (h2.comp (continuous_const.sub h1))
  · have h1 : Continuous fun ε : ℝ => 1 - ε / n := by fun_prop
    exact Real.continuous_mul_log.comp h1

/-- The permanent of the (transposed) 0-1 matrix of `R` counts the admissible permutations. -/
lemma perm_count {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    Matrix.permanent (fun i j : Fin n => if R j i then (1:ℝ) else 0) =
      ((univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a, R a (σ a)).card : ℝ) := by
  simp only [Matrix.permanent, Fintype.prod_boole]
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun σ _ => by congr

/-- Main case `n ≥ 2`, `d ≥ 1`: `per B ≥ (d/e)^n`, by Gurvits's Bethe bound applied to `A_ε = B + ε`,
`X_ε = (1-ε)/d · B + ε/n`, then `ε → 0⁺`. -/
theorem main_fin {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d)
    (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hrow : ∀ a, (univ.filter (R a)).card = d)
    (hcol : ∀ b, (univ.filter fun a => R a b).card = d) :
    ((d:ℝ) / exp 1) ^ n ≤ Matrix.permanent (fun i j : Fin n => if R j i then (1:ℝ) else 0) := by
  set B : Matrix (Fin n) (Fin n) ℝ := fun i j => if R j i then 1 else 0 with hBdef
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by simp only [B]; split_ifs <;> norm_num
  have hBrow : ∀ i, ∑ j, B i j = d := by
    intro i; simp only [B]; rw [Finset.sum_boole, hcol i]
  have hBcol : ∀ j, ∑ i, B i j = d := by
    intro j; simp only [B]; rw [Finset.sum_boole, hrow j]
  set A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε i j => B i j + ε with hA
  set X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε i j => (1 - ε) / d * B i j + ε / n with hX
  set g : ℝ → ℝ := fun ε => Real.exp (∑ i, ∑ j, L n d ε (R j i)) with hg
  set p : ℝ → ℝ := fun ε => Matrix.permanent (A ε) with hp
  have hpc : Continuous p := by
    simp only [p, A, Matrix.permanent]
    fun_prop
  have hgc : Continuous g := by
    simp only [g]
    exact Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => L_continuous n d (R j i))
  have hle : ∀ ε, 0 < ε → ε < 1 → g ε ≤ p ε := by
    intro ε hε hε1
    have hApos : ∀ i j, 0 < A ε i j := fun i j => by
      simp only [A]; linarith [hB0 i j]
    have hX0 : ∀ i j, 0 < X ε i j := fun i j => by
      simp only [X]
      have : 0 ≤ (1 - ε) / d * B i j :=
        mul_nonneg (div_nonneg (by linarith) hdpos.le) (hB0 i j)
      have : 0 < ε / n := div_pos hε hnpos
      linarith
    have hXds : BeyondBethe.IsDoublyStochastic (X ε) := by
      unfold BeyondBethe.IsDoublyStochastic Matrix.Nonnegative
      refine ⟨fun i j => (hX0 i j).le, fun i => ?_, fun j => ?_⟩
      · simp only [X]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hBrow i, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
      · simp only [X]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hBcol j, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
    have hG := BeyondBethe.exp_betheObjective_le_permanent_of_stableCoefficient hn
      BeyondBethe.anariOveisGharanStableCoefficient.{0} hApos hXds hX0
    refine le_trans ?_ hG
    apply Real.exp_le_exp.mpr
    unfold BeyondBethe.betheObjective BeyondBethe.betheRowObjective
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    by_cases h : R j i
    · have hB1 : B i j = 1 := by simp [B, h]
      simp only [L, h, ↓reduceIte, X, A, hB1, mul_one]
      have hx : 0 ≤ (1 - ε) / d + ε / n := by
        have := div_nonneg (show (0:ℝ) ≤ 1 - ε by linarith) hdpos.le
        have := div_pos hε hnpos
        linarith
      have hl : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
      nlinarith [mul_nonneg hx hl]
    · have hB1 : B i j = 0 := by simp [B, h]
      simp only [L, h, ↓reduceIte, X, A, hB1, mul_zero, zero_add]
      have key : ε / n * Real.log ε + Real.negMulLog (ε / n) = ε / n * Real.log n := by
        rw [Real.negMulLog, Real.log_div hε.ne' hnpos.ne']; ring
      have : 0 ≤ ε / n * Real.log n :=
        mul_nonneg (div_pos hε hnpos).le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      linarith
  have hlim : g 0 ≤ p 0 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), g ε ≤ p ε := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
      have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
      filter_upwards [h1, h2] with ε hε1 hε0 using hle ε hε0 hε1
    exact le_of_tendsto_of_tendsto ((hgc.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hpc.tendsto 0).mono_left nhdsWithin_le_nhds) hev
  have hp0 : p 0 = Matrix.permanent B := by simp [p, A]
  have hg0 : g 0 = Real.exp (n * (d * (Real.negMulLog (1 / d) +
      (1 - 1 / d) * Real.log (1 - 1 / d)))) := by
    simp only [g]
    congr 1
    have hL : ∀ b : Prop, ∀ [Decidable b], L n d 0 b =
        if b then Real.negMulLog (1 / d) + (1 - 1 / d) * Real.log (1 - 1 / d) else 0 := by
      intro b _
      simp [L]
    simp only [hL]
    have hrowsum : ∀ i : Fin n, ∑ j, (if R j i then
        Real.negMulLog (1 / d) + (1 - 1 / d) * Real.log (1 - 1 / d) else (0:ℝ)) =
        d * (Real.negMulLog (1 / d) + (1 - 1 / d) * Real.log (1 - 1 / d)) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, hcol i, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => hrowsum i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [← hp0]
  refine le_trans ?_ (hg0 ▸ hlim)
  rw [show ((d:ℝ) / exp 1) = Real.exp (Real.log d - 1) by
    rw [Real.exp_sub, Real.exp_log hdpos], ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (key_arith d hd) hnpos.le)

/-- The case `α = Fin n`, for all `n` and `d` (including `n ≤ 1` and `d = 0`). -/
theorem vdw_fin {n d : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hrow : ∀ a, (univ.filter (R a)).card = d)
    (hcol : ∀ b, (univ.filter fun a => R a b).card = d) :
    ((d:ℝ) / exp 1) ^ n ≤
      ((univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a, R a (σ a)).card : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hid : (1 : Equiv.Perm (Fin 0)) ∈
          univ.filter fun σ : Equiv.Perm (Fin 0) => ∀ a, R a (σ a) := by
        simp
      have : 0 < (univ.filter fun σ : Equiv.Perm (Fin 0) => ∀ a, R a (σ a)).card :=
        Finset.card_pos.mpr ⟨_, hid⟩
      rw [pow_zero]
      exact_mod_cast this
    · rw [Nat.cast_zero, zero_div, zero_pow hpos.ne']
      positivity
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hid : (1 : Equiv.Perm (Fin n)) ∈
        univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a, R a (σ a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_one, id]
      intro a
      have hne : (univ.filter (R a)).Nonempty := by
        rw [← Finset.card_pos, hrow a]; omega
      obtain ⟨b, hb⟩ := hne
      have hba : b = a := by
        have := b.isLt; have := a.isLt
        exact Fin.ext (by omega)
      rw [hba] at hb
      simpa using hb
    have hcard : (1:ℝ) ≤
        ((univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a, R a (σ a)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hid⟩
    interval_cases n
    · rw [pow_zero]; exact hcard
    · rw [pow_one]
      refine le_trans ?_ hcard
      have hdn : d ≤ 1 := by
        have := Finset.card_filter_le (univ : Finset (Fin 1)) (R 0)
        rw [hrow 0] at this
        simpa using this
      rw [div_le_one (exp_pos 1)]
      have : (d:ℝ) ≤ 1 := by exact_mod_cast hdn
      linarith [Real.add_one_le_exp (1:ℝ)]
  · rw [← perm_count]
    exact main_fin hn hd R hrow hcol

end GrayCodes.VdWProof

open Finset in
/-- **Weak van der Waerden bound**: `GrayCodes.VdWBound` is proved. -/
theorem GrayCodes.vdwBound_proved : GrayCodes.VdWBound := by
  intro α _ _ R _ d hrow hcol
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let R' : Fin (Fintype.card α) → Fin (Fintype.card α) → Prop :=
    fun i j => R (e.symm i) (e.symm j)
  letI : DecidableRel R' := fun i j => inferInstanceAs (Decidable (R (e.symm i) (e.symm j)))
  have hrow' : ∀ i, (univ.filter (R' i)).card = d := by
    intro i
    rw [← hrow (e.symm i)]
    exact Finset.card_equiv e.symm (by intro j; simp [R'])
  have hcol' : ∀ j, (univ.filter fun i => R' i j).card = d := by
    intro j
    rw [← hcol (e.symm j)]
    exact Finset.card_equiv e.symm (by intro i; simp [R'])
  have hcount : (univ.filter fun σ : Equiv.Perm α => ∀ a, R a (σ a)).card =
      (univ.filter fun τ : Equiv.Perm (Fin (Fintype.card α)) => ∀ i, R' i (τ i)).card := by
    refine Finset.card_equiv (e.permCongr) ?_
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, R', Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    constructor
    · intro h i; exact h (e.symm i)
    · intro h a; simpa using h (e a)
  rw [hcount]
  exact GrayCodes.VdWProof.vdw_fin R' hrow' hcol'
