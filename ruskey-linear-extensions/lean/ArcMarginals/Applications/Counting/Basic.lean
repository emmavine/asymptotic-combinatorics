module

public import ArcMarginals.Realization.OneClassMain.Main
public import ArcMarginals.Realization.Families.Main

@[expose] public section

/-!
# Counting Hamiltonian circuits

A probability law of entropy `h` has a support of size at least `exp h`. Hence the realization theorem gives at least
`exp (matEntropy W - N - o(N))` Hamiltonian circuits in the support of an admissible matrix `W` on `N` vertices. For a
`d`-regular digraph this is `((1 - o(1)) d / e) ^ N`. A *circuit* is a permutation with a single orbit.
-/

set_option linter.unusedSectionVars false

namespace Applications.Counting

open Finset Filter Topology Realization

/-- The realization theorem (`Realization/Theorem.lean`). -/
theorem realizationTheorem : RealizationTheorem :=
  OneClassMain.realization_of_system Families.stepSystemAssembly

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The oriented Hamiltonian circuits of the support of `W`. -/
noncomputable def hamCircuits (W : V → V → ℝ) : Finset (Equiv.Perm V) :=
  univ.filter fun σ => IsCircuit σ ∧ OnSupport W σ

lemma mem_hamCircuits {W : V → V → ℝ} {σ : Equiv.Perm V} :
    σ ∈ hamCircuits W ↔ IsCircuit σ ∧ OnSupport W σ := by
  classical simp [hamCircuits]

/-- A law of entropy `h` is carried by at least `exp h` points (Jensen). -/
lemma exp_entropy_le_card (ν : Equiv.Perm V → ℝ) (S : Finset (Equiv.Perm V))
    (h0 : ∀ σ, 0 ≤ ν σ) (h1 : ∑ σ, ν σ = 1) (hS : ∀ σ, ν σ ≠ 0 → σ ∈ S) :
    Real.exp (entropy ν) ≤ (S.card : ℝ) := by
  have hsum : ∑ σ ∈ S, ν σ = 1 := by
    rw [← h1]
    exact sum_subset (subset_univ _) fun σ _ h => not_not.1 fun hc => h (hS σ hc)
  have hent : entropy ν = ∑ σ ∈ S, Real.negMulLog (ν σ) := by
    refine (sum_subset (subset_univ _) fun σ _ h => ?_).symm
    rw [not_not.1 fun hc => h (hS σ hc), Real.negMulLog_zero]
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hsum; exact absurd hsum zero_ne_one
    · exact h
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := ν)
    (fun _ _ => (inv_pos.2 hc).le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun σ _ => h0 σ)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  rw [hsum, mul_one, ← hent] at hJ
  have h2 : Real.negMulLog (S.card : ℝ)⁻¹ = (S.card : ℝ)⁻¹ * Real.log S.card := by
    unfold Real.negMulLog; rw [Real.log_inv]; ring
  rw [h2] at hJ
  have h3 : entropy ν ≤ Real.log S.card := le_of_mul_le_mul_left hJ (inv_pos.2 hc)
  exact (Real.exp_le_exp.2 h3).trans_eq (Real.exp_log hc)

/-- **Number of circuits.** An admissible matrix `W` has at least
`exp (matEntropy W - N - ε n * N)` Hamiltonian circuits in its support, where `N = card V`. -/
theorem card_hamCircuits_ge :
    ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ) (r : ℕ) (cls : V → ZMod r),
      Admissible a B D nn n W r cls →
      Real.exp (matEntropy W - Fintype.card V - ε n * Fintype.card V) ≤ ((hamCircuits W).card : ℝ) := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨C₀, h⟩ := realizationTheorem a B D ha ha1 hB hD
  obtain ⟨n₀, ε, hε, h⟩ := h nn
  refine ⟨n₀, ε, hε, fun n hn V _ _ W r cls hW => ?_⟩
  obtain ⟨ν, hν⟩ := h n hn V W r cls hW
  refine (Real.exp_le_exp.2 hν.ent).trans
    (exp_entropy_le_card ν _ hν.law.nonneg hν.law.sum_one fun σ hσ => ?_)
  exact mem_hamCircuits.2 (hν.law.supp σ hσ)

/-! ## Regular digraphs -/

/-- A loopless digraph with all out-degrees and in-degrees equal to `d`. -/
structure IsRegularDigraph (A : V → V → Prop) [DecidableRel A] (d : ℕ) : Prop where
  loopless : ∀ x, ¬ A x x
  outDeg : ∀ x, (univ.filter fun y => A x y).card = d
  inDeg : ∀ y, (univ.filter fun x => A x y).card = d

/-- The uniform walk: weight `1 / d` on every arc. -/
noncomputable def walkW (A : V → V → Prop) [DecidableRel A] (d : ℕ) : V → V → ℝ :=
  fun x y => if A x y then (d : ℝ)⁻¹ else 0

section Regular

variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

lemma walkW_nonneg (x y : V) : 0 ≤ walkW A d x y := by
  unfold walkW; split_ifs <;> positivity

lemma rel_of_walkW_ne {x y : V} (h : walkW A d x y ≠ 0) : A x y := by
  by_contra hc; exact h (if_neg hc)

lemma sum_walkW_row (hA : IsRegularDigraph A d) (hd : d ≠ 0) (x : V) : ∑ y, walkW A d x y = 1 := by
  unfold walkW
  rw [← sum_filter, sum_const, hA.outDeg, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hd)]

lemma sum_walkW_col (hA : IsRegularDigraph A d) (hd : d ≠ 0) (y : V) : ∑ x, walkW A d x y = 1 := by
  unfold walkW
  rw [← sum_filter, sum_const, hA.inDeg, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hd)]

lemma walkW_bistochastic (hA : IsRegularDigraph A d) (hd : d ≠ 0) : Bistochastic (walkW A d) :=
  ⟨walkW_nonneg, sum_walkW_row hA hd, sum_walkW_col hA hd⟩

lemma matEntropy_walkW (hA : IsRegularDigraph A d) (hd : d ≠ 0) :
    matEntropy (walkW A d) = Fintype.card V * Real.log d := by
  have h : ∀ x : V, ∑ y, Real.negMulLog (walkW A d x y) = Real.log d := by
    intro x
    have : ∀ y, Real.negMulLog (walkW A d x y) = walkW A d x y * Real.log d := by
      intro y
      unfold walkW
      split_ifs
      · unfold Real.negMulLog; rw [Real.log_inv]; ring
      · simp
    rw [sum_congr rfl fun y _ => this y, ← sum_mul, sum_walkW_row hA hd, one_mul]
  unfold matEntropy
  rw [sum_congr rfl fun x _ => h x, sum_const, card_univ, nsmul_eq_mul]

/-- **Regular digraphs.** If the uniform walk of a `d`-regular digraph on `N` vertices is admissible, the
digraph has at least `((1 - δ n) d / e) ^ N` Hamiltonian circuits, with `δ n → 0`. -/
theorem card_hamCircuits_regular :
    ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ,
    ∃ n₀ : ℕ, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] (d r : ℕ)
      (cls : V → ZMod r), IsRegularDigraph A d → Admissible a B D nn n (walkW A d) r cls →
      ((1 - δ n) * d / Real.exp 1) ^ Fintype.card V ≤ ((hamCircuits (walkW A d)).card : ℝ) := by
  intro a B D ha ha1 hB hD nn
  obtain ⟨n₀, ε, hε, h⟩ := card_hamCircuits_ge a B D ha ha1 hB hD nn
  refine ⟨n₀, fun n => 1 - Real.exp (-ε n), ?_, fun n hn V _ _ A _ d r cls hA hW => ?_⟩
  · have h1 : Tendsto (fun n => 1 - Real.exp (-ε n)) atTop (𝓝 (1 - Real.exp (-0))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hε.neg)
    simpa using h1
  have h2 := h n hn V _ r cls hW
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [Fintype.card_eq_zero, pow_zero]
    have : (1 : Equiv.Perm V) ∈ hamCircuits (walkW A d) :=
      mem_hamCircuits.2 ⟨fun x => (hV.false x).elim, fun x => (hV.false x).elim⟩
    exact_mod_cast card_pos.2 ⟨_, this⟩
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨x⟩ := hV
    have h3 := hW.bisto.row x
    simp [walkW] at h3
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  refine le_of_eq_of_le ?_ h2
  rw [matEntropy_walkW hA hd]
  have e : (1 - (1 - Real.exp (-ε n))) * d / Real.exp 1 = Real.exp (Real.log d - 1 - ε n) := by
    rw [sub_sub_cancel, Real.exp_sub, Real.exp_sub, Real.exp_log hd0, Real.exp_neg]
    ring
  rw [e, ← Real.exp_nat_mul]
  congr 1
  ring

end Regular

end Applications.Counting
