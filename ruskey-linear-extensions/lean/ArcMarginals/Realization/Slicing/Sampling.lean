module

public import ArcMarginals.Realization.Slicing.Moments

@[expose] public section

/-!
# Sampling of positive forms
-/

set_option linter.unusedSectionVars false

namespace Realization.Slicing

open Finset Matrix ArcMarginals

variable {m : Type} [Fintype m] [DecidableEq m]

lemma eigenvalues_le_of_le {Y : Matrix m m ℝ} (hY : Y.IsHermitian) {η : ℝ}
    (h : (η • (1 : Matrix m m ℝ) - Y).PosSemidef) (i : m) : hY.eigenvalues i ≤ η := by
  have e : η • (1 : Matrix m m ℝ) - Y = specFun hY (fun j => η - hY.eigenvalues j) := by
    have h1 : η • (1 : Matrix m m ℝ) = specFun hY (fun _ => η) := by
      rw [← specFun_one hY]
      unfold specFun
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 2
      congr 1
      funext j
      simp
    rw [h1]
    conv_lhs => arg 2; rw [← specFun_eigen hY]
    rw [specFun_sub]
  have h2 := h.conjTranspose_mul_mul_same (hY.eigenvectorUnitary : Matrix m m ℝ)
  have h3 : (hY.eigenvectorUnitary : Matrix m m ℝ)ᴴ * (η • 1 - Y) * (hY.eigenvectorUnitary : Matrix m m ℝ)
      = diagonal (fun j => η - hY.eigenvalues j) := by
    rw [e, ← star_eq_conjTranspose]
    unfold specFun
    simp only [Matrix.mul_assoc]
    rw [star_mul_U, Matrix.mul_one, ← Matrix.mul_assoc, star_mul_U, Matrix.one_mul]
  rw [h3, posSemidef_diagonal_iff] at h2
  exact sub_nonneg.1 (h2 i)

/-- `0 ≤ Y ≤ η` gives `Y² ≤ η Y`. -/
lemma sq_le_smul {Y : Matrix m m ℝ} (hY : Y.PosSemidef) {η : ℝ}
    (h : (η • (1 : Matrix m m ℝ) - Y).PosSemidef) : (η • Y - Y * Y).PosSemidef := by
  have e : η • Y - Y * Y =
      specFun hY.1 (fun j => hY.1.eigenvalues j * (η - hY.1.eigenvalues j)) := by
    have h1 : η • (1 : Matrix m m ℝ) - Y = specFun hY.1 (fun j => η - hY.1.eigenvalues j) := by
      have h0 : η • (1 : Matrix m m ℝ) = specFun hY.1 (fun _ => η) := by
        rw [← specFun_one hY.1]
        unfold specFun
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
        congr 2
        congr 1
        funext j
        simp
      rw [h0]
      conv_lhs => arg 2; rw [← specFun_eigen hY.1]
      rw [specFun_sub]
    rw [← specFun_mul, ← h1, specFun_eigen, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [e]
  exact specFun_psd _ fun j =>
    mul_nonneg (hY.eigenvalues_nonneg j) (sub_nonneg.2 (eigenvalues_le_of_le hY.1 h j))

lemma sq_sub_le {A B : Matrix m m ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((2 : ℝ) • (A * A + B * B) - (A - B) * (A - B)).PosSemidef := by
  have e : (2 : ℝ) • (A * A + B * B) - (A - B) * (A - B) = (A + B)ᴴ * (A + B) := by
    rw [conjTranspose_add, hA.eq, hB.eq, two_smul]
    noncomm_ring
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- Upper bound on `X` from the trace of a power. -/
lemma trace_pow_ge {X : Matrix m m ℝ} (hX : X.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (h : ¬ (s • (1 : Matrix m m ℝ) - X).PosSemidef) (q : ℕ) : s ^ q ≤ trace (X ^ q) := by
  have : ∃ i, s < hX.1.eigenvalues i := by
    by_contra hc
    push Not at hc
    apply h
    have h0 : s • (1 : Matrix m m ℝ) = specFun hX.1 (fun _ => s) := by
      rw [← specFun_one hX.1]
      unfold specFun
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 2
      congr 1
      funext j
      simp
    have e : s • (1 : Matrix m m ℝ) - X = specFun hX.1 (fun i => s - hX.1.eigenvalues i) := by
      rw [h0]
      conv_lhs => arg 2; rw [← specFun_eigen hX.1]
      rw [specFun_sub]
    rw [e]
    exact specFun_psd _ fun i => sub_nonneg.2 (hc i)
  obtain ⟨i, hi⟩ := this
  rw [specFun_pow hX.1 q, trace_specFun]
  exact (pow_le_pow_left₀ hs hi.le q).trans
    (single_le_sum (f := fun i => hX.1.eigenvalues i ^ q)
      (fun j _ => pow_nonneg (hX.eigenvalues_nonneg j) q) (mem_univ i))

/-! ## The one-coordinate resampling kernel -/

variable (P : FinProd)

/-- Resample one coordinate. -/
noncomputable def glauber (ω ω' : P.Outcome) : ℝ :=
  ∑ i, if ∀ j, j ≠ i → ω' j = ω j then P.p i (ω' i) else 0

lemma glauber_nonneg (ω ω' : P.Outcome) : 0 ≤ glauber P ω ω' :=
  sum_nonneg fun i _ => by split_ifs <;> first | exact P.p_nonneg _ _ | exact le_rfl

lemma sum_resample (i : P.ι) (ω : P.Outcome) (F : P.Outcome → ℝ) :
    ∑ ω', (if ∀ j, j ≠ i → ω' j = ω j then P.p i (ω' i) else 0) * F ω' =
      ∑ a, P.p i a * F (Function.update ω i a) := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => Function.update ω i a) (fun a _ => ?_) (fun a _ a' _ h => ?_)
    (fun ω' h => ?_) (fun a _ => ?_)
  · exact mem_filter.2 ⟨mem_univ _, fun j hj => Function.update_of_ne hj _ _⟩
  · simpa using congrFun h i
  · refine ⟨ω' i, mem_univ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      exact ((mem_filter.1 h).2 j hj).symm
  · simp

lemma glauber_rev (ω ω' : P.Outcome) :
    P.weight ω * glauber P ω ω' = P.weight ω' * glauber P ω' ω := by
  unfold glauber
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : ∀ j, j ≠ i → ω' j = ω j
  · rw [if_pos h, if_pos (fun j hj => (h j hj).symm)]
    unfold FinProd.weight
    rw [← mul_prod_erase univ (fun j => P.p j (ω j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => P.p j (ω' j)) (mem_univ i),
      prod_congr rfl (fun j hj => by rw [h j (ne_of_mem_erase hj)] :
        ∀ j ∈ univ.erase i, P.p j (ω' j) = P.p j (ω j))]
    ring
  · rw [if_neg h, if_neg (fun h' => h fun j hj => (h' j hj).symm), mul_zero, mul_zero]

/-! ## Sampling of positive forms -/

/-- `∑_i (Y_i(ω_i) - E Y_i)`. -/
noncomputable def centered (Y : (i : P.ι) → P.Ω i → Matrix m m ℝ) (ω : P.Outcome) : Matrix m m ℝ :=
  ∑ i, (Y i (ω i) - ∑ a, P.p i a • Y i a)

variable (Y : (i : P.ι) → P.Ω i → Matrix m m ℝ) (A : P.ι → Matrix m m ℝ) {η : ℝ}

lemma psd_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix m m ℝ) (h : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef :=
  posSemidef_sum s h

lemma upper_tail (hY : ∀ i a, (Y i a).PosSemidef) (hYA : ∀ i a, (A i - Y i a).PosSemidef)
    (hA : (1 - ∑ i, A i).PosSemidef) (hAη : ∀ i, (η • (1 : Matrix m m ℝ) - A i).PosSemidef)
    (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) (hq : 2 ≤ q) :
    P.prob (fun ω => ¬ (t • (1 : Matrix m m ℝ) - centered P Y ω).PosSemidef) ≤
      Fintype.card m * ((1 + 4 * q * η) / (1 + t)) ^ q := by
  classical
  set X : P.Outcome → Matrix m m ℝ := fun ω => 1 + centered P Y ω with hXdef
  set N : Matrix m m ℝ := ∑ i, ∑ a, P.p i a • Y i a with hN
  set S : P.Outcome → Matrix m m ℝ := fun ω => ∑ i, Y i (ω i) with hS
  have hXS : ∀ ω, X ω = (1 - N) + S ω := by
    intro ω
    simp only [hXdef, centered, sum_sub_distrib, hN, hS]
    abel
  have h1N : (1 - N).PosSemidef := by
    have e : 1 - N = (1 - ∑ i, A i) + ∑ i, ∑ a, P.p i a • (A i - Y i a) := by
      have : ∑ i, ∑ a, P.p i a • (A i - Y i a) = (∑ i, A i) - N := by
        rw [hN, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [smul_sub, sum_sub_distrib, ← sum_smul, P.p_sum, one_smul]
      rw [this]; abel
    rw [e]
    exact hA.add (psd_sum _ _ fun i _ => psd_sum _ _ fun a _ => (hYA i a).smul (P.p_nonneg i a))
  have hX : ∀ ω, (X ω).PosSemidef := fun ω => by
    rw [hXS]; exact h1N.add (psd_sum _ _ fun i _ => hY i (ω i))
  -- sum against the kernel
  have hker : ∀ (ω : P.Outcome) (F : P.Outcome → Matrix m m ℝ),
      ∑ ω', glauber P ω ω' • F ω' = ∑ i, ∑ a, P.p i a • F (Function.update ω i a) := by
    intro ω F
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, glauber, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_resample P i ω (fun ω' => F ω' x y)
  have hdiff : ∀ (ω : P.Outcome) (i : P.ι) (a : P.Ω i),
      X ω - X (Function.update ω i a) = Y i (ω i) - Y i a := by
    intro ω i a
    rw [hXS, hXS, add_sub_add_left_eq_sub]
    simp only [hS]
    rw [← sum_sub_distrib, sum_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj; rw [Function.update_of_ne hj, sub_self]
    · intro h; exact absurd (mem_univ i) h
  have hΔ : ∀ ω, ((∑ ω', glauber P ω ω' • (X ω - X ω')) - ((1 : ℝ) • X ω - (1 : ℝ) • 1)).PosSemidef := by
    intro ω
    have : ∑ ω', glauber P ω ω' • (X ω - X ω') = X ω - 1 := by
      rw [hker ω (fun ω' => X ω - X ω')]
      simp only [hdiff, smul_sub, sum_sub_distrib, ← sum_smul, P.p_sum, one_smul]
      simp only [hXdef, centered, sum_sub_distrib, add_sub_cancel_left]
    rw [this, one_smul, one_smul, sub_self]
    exact PosSemidef.zero
  have hV : ∀ ω, ((2 * η) • (X ω + 1) -
      ∑ ω', glauber P ω ω' • ((X ω - X ω') * (X ω - X ω'))).PosSemidef := by
    intro ω
    rw [hker ω (fun ω' => (X ω - X ω') * (X ω - X ω'))]
    simp only [hdiff]
    have hsq : ∀ i a, (η • Y i a - Y i a * Y i a).PosSemidef := fun i a => by
      refine sq_le_smul (hY i a) ?_
      have e : η • (1 : Matrix m m ℝ) - Y i a = (η • 1 - A i) + (A i - Y i a) := by abel
      rw [e]; exact (hAη i).add (hYA i a)
    have h2 : (((2 * η) • (S ω + N)) -
        ∑ i, ∑ a, P.p i a • ((Y i (ω i) - Y i a) * (Y i (ω i) - Y i a))).PosSemidef := by
      have e : (2 * η) • (S ω + N) = ∑ i, ∑ a, P.p i a • ((2 * η) • (Y i (ω i) + Y i a)) := by
        rw [hS, hN, ← sum_add_distrib, smul_sum]
        refine sum_congr rfl fun i _ => ?_
        have hc : ∀ a, P.p i a • ((2 * η) • (Y i (ω i) + Y i a)) =
            P.p i a • ((2 * η) • Y i (ω i)) + (2 * η) • (P.p i a • Y i a) := fun a => by
          rw [smul_add, smul_add, smul_comm (P.p i a) (2 * η) (Y i a)]
        rw [sum_congr rfl fun a _ => hc a, sum_add_distrib, ← sum_smul, P.p_sum, one_smul,
          ← smul_sum, smul_add]
      rw [e, ← sum_sub_distrib]
      refine psd_sum _ _ fun i _ => ?_
      rw [← sum_sub_distrib]
      refine psd_sum _ _ fun a _ => ?_
      rw [← smul_sub]
      refine PosSemidef.smul ?_ (P.p_nonneg i a)
      have e2 : (2 * η) • (Y i (ω i) + Y i a) - (Y i (ω i) - Y i a) * (Y i (ω i) - Y i a) =
          ((2 : ℝ) • (Y i (ω i) * Y i (ω i) + Y i a * Y i a) -
            (Y i (ω i) - Y i a) * (Y i (ω i) - Y i a)) +
          (2 : ℝ) • ((η • Y i (ω i) - Y i (ω i) * Y i (ω i)) + (η • Y i a - Y i a * Y i a)) := by
        rw [mul_smul]
        simp only [smul_add, smul_sub]
        abel
      rw [e2]
      exact (sq_sub_le (hY i (ω i)).1 (hY i a).1).add
        (((hsq i (ω i)).add (hsq i a)).smul zero_le_two)
    have e3 : (2 * η) • (X ω + 1) -
        ∑ i, ∑ a, P.p i a • ((Y i (ω i) - Y i a) * (Y i (ω i) - Y i a)) =
        ((2 * η) • (S ω + N) - ∑ i, ∑ a, P.p i a • ((Y i (ω i) - Y i a) * (Y i (ω i) - Y i a))) +
        (2 * η) • ((2 : ℝ) • (1 - N)) := by
      have : X ω + 1 = (S ω + N) + (2 : ℝ) • (1 - N) := by rw [hXS, two_smul]; abel
      rw [this, smul_add]; abel
    rw [e3]
    exact h2.add ((h1N.smul zero_le_two).smul (by positivity))
  have hmom := matrix_moment P.weight P.weight_nonneg P.sum_weight (glauber P) (glauber_nonneg P)
    (glauber_rev P) X hX (c := 1) (b := 1) (δ := 2 * η) one_pos zero_le_one (by positivity) hΔ hV q hq
  have hmax : max 1 ((1 + 2 * (q : ℝ) * (2 * η)) / 1) = 1 + 4 * q * η := by
    rw [div_one, max_eq_right]
    · ring
    · exact le_add_of_nonneg_right (by positivity)
  rw [hmax] at hmom
  have ht1 : (0 : ℝ) < 1 + t := by linarith
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos ht1 q)]
  refine le_trans ?_ hmom
  unfold FinProd.prob
  rw [sum_mul]
  refine sum_le_sum fun ω _ => ?_
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left (trace_pow_ge (hX ω) ht1.le ?_ q) (P.weight_nonneg ω)
    have e : (1 + t) • (1 : Matrix m m ℝ) - X ω = t • 1 - centered P Y ω := by
      simp only [hXdef, add_smul, one_smul]; abel
    rw [e]; exact h
  · rw [zero_mul]
    refine mul_nonneg (P.weight_nonneg ω) ?_
    have := trace_mul_nonneg (psd_pow (hX ω) q) PosSemidef.one
    simpa using this

/-- for independent summands. -/
theorem matrix_sampling (hY : ∀ i a, (Y i a).PosSemidef) (hYA : ∀ i a, (A i - Y i a).PosSemidef)
    (hA : (1 - ∑ i, A i).PosSemidef) (hAη : ∀ i, (η • (1 : Matrix m m ℝ) - A i).PosSemidef)
    (hη : 0 ≤ η) {t : ℝ} (ht : 0 ≤ t) (q : ℕ) (hq : 2 ≤ q) :
    P.prob (fun ω => ¬ ((t • (1 : Matrix m m ℝ) - centered P Y ω).PosSemidef ∧
        (t • (1 : Matrix m m ℝ) + centered P Y ω).PosSemidef)) ≤
      2 * Fintype.card m * ((1 + 4 * q * η) / (1 + t)) ^ q := by
  classical
  have h1 := upper_tail P Y A hY hYA hA hAη hη ht q hq
  have h2 := upper_tail P (fun i a => A i - Y i a) A hYA (fun i a => by
    rw [sub_sub_cancel]; exact hY i a) hA hAη hη ht q hq
  have e : ∀ ω, centered P (fun i a => A i - Y i a) ω = - centered P Y ω := by
    intro ω
    unfold centered
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, P.p_sum, one_smul]
    abel
  simp only [e, sub_neg_eq_add] at h2
  have hu : P.prob (fun ω => ¬ ((t • (1 : Matrix m m ℝ) - centered P Y ω).PosSemidef ∧
        (t • (1 : Matrix m m ℝ) + centered P Y ω).PosSemidef)) ≤
      P.prob (fun ω => ¬ (t • (1 : Matrix m m ℝ) - centered P Y ω).PosSemidef) +
      P.prob (fun ω => ¬ (t • (1 : Matrix m m ℝ) + centered P Y ω).PosSemidef) := by
    unfold FinProd.prob
    rw [← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have := P.weight_nonneg ω
    by_cases ha : (t • (1 : Matrix m m ℝ) - centered P Y ω).PosSemidef <;>
      by_cases hb : (t • (1 : Matrix m m ℝ) + centered P Y ω).PosSemidef <;>
      simp [ha, hb, this]
  linarith

end Realization.Slicing
