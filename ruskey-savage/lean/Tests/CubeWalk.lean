module

public import RuskeySavage.Tools.DispersionOfProducts
public import RuskeySavage.Crossing.SmallChange

@[expose] public section

/-!
# The walk of the cube satisfies the hypotheses of the tools

The example is the uniform weight `1/n` on all the edges of the cube, for every `n`. It is
bistochastic, its entries are `n^{-1}` and its spectral gap is at least `n^{-1}` (`cubeU_gap`).
* `cubeU_dispersion`: the dispersion lemma (i) applies to its walk; `cubeU_step`: so does the dispersion lemma (ii);
* `cubeU_diffusion`: the diffusion lemma applies, with a nonzero prescribed change of degrees;
* `removal_example`: the removal proposition, deleting two adjacent places and one more link;
* `small_example`: the small-change lemma, with a random change of degrees at two adjacent positions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

variable {n : ℕ}

/-- The uniform weight `1/n` on the edges of the cube. -/
noncomputable def cubeU (n : ℕ) : Sym2 (V n) → ℝ := fun e =>
  (n : ℝ)⁻¹ * indic (freeHor (∅ : Finset (Sym2 (V n))) none) e

lemma mem_freeHor_empty (i : Fin n) (x : V n) :
    s(x, fl i x) ∈ freeHor (∅ : Finset (Sym2 (V n))) none :=
  mem_freeHor_mk.2 ⟨mem_freeE.2 ⟨fl_mem_edge i x, by simp⟩, by simp⟩

lemma cubeU_fl (i : Fin n) (x : V n) : cubeU n s(x, fl i x) = (n : ℝ)⁻¹ := by
  unfold cubeU indic; rw [if_pos (mem_freeHor_empty i x), mul_one]

lemma cubeU_adj {u v : V n} (h : cubeU n s(u, v) ≠ 0) : (Q n).Adj u v := by
  classical
  have h1 : s(u, v) ∈ freeHor (∅ : Finset (Sym2 (V n))) none := by
    by_contra hne; exact h (by unfold cubeU indic; rw [if_neg hne, mul_zero])
  exact (mem_freeE.1 (mem_filter.1 h1).1).1

lemma cubeU_nonneg (e : Sym2 (V n)) : 0 ≤ cubeU n e := by
  unfold cubeU indic; split_ifs <;> positivity

lemma cubeU_le (e : Sym2 (V n)) : cubeU n e ≤ (n : ℝ)⁻¹ := by
  unfold cubeU indic
  have : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  split_ifs <;> simp [this]

lemma cubeU_weight : IsWeight (cubeHor (none : Option (Fin n))) (cubeU n) := by
  classical
  refine ⟨cubeU_nonneg, fun e he => ?_⟩
  induction e using Sym2.ind with
  | h u v =>
    by_contra hne
    exact he (mem_filter.2 ⟨mem_univ _, cubeU_adj hne, by simp⟩)

lemma cubeU_deg (hn : 1 ≤ n) (v : V n) : wdeg (cubeU n) v = 1 := by
  unfold wdeg
  rw [sum_nbr v (fun u => cubeU n s(v, u)) fun u hu => by_contra fun hne => hu (cubeU_adj hne)]
  simp only [cubeU_fl]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))

/-- The spectral gap of the uniform weight is at least `n^{-1}`, by the Poincaré inequality of the
cube. -/
theorem cubeU_gap (hn : 1 ≤ n) : HasGap (cubeU n) (n : ℝ)⁻¹ := by
  intro g
  refine ⟨regMean none false g, ?_⟩
  simp only [cubeU_deg hn, one_mul]
  have h1 := cube_poincare none false g
  have h2 : freeE2 (∅ : Finset (Sym2 (V n))) none false g = cubeE none false g := by
    unfold freeE2 cubeE; simp
  have h3 := two_mul_energy_free (∅ : Finset (Sym2 (V n))) none false g
  rw [region_none, restrictTo_univ] at h3
  rw [h2] at h3
  rw [region_none] at h1
  have h4 : energy (cubeU n) g =
      (n : ℝ)⁻¹ * energy (indic (freeHor (∅ : Finset (Sym2 (V n))) none)) g := by
    unfold energy cubeU; rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
  have h5 : 0 ≤ ∑ v, (g v - regMean none false g) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h4]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ## The dispersion lemma -/

/-- **Check for the dispersion lemma (i)**: the simple random walk of the cube. -/
theorem cubeU_dispersion (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) {j : ℕ} (hj : j = ⌊2 * (p + 1) / 1⌋₊ + 1)
    (hnj : (8 * j * 1 : ℝ) ^ ((j : ℝ) / 2) ≤ (n : ℝ)) (u w : V n) :
    iterP (walkOf (cubeU n)) j (fun v => if v = w then 1 else 0) u ≤ (n : ℝ) ^ (-p) := by
  classical
  have h := dispersion_explicit (n := n) (a := 1) (c₀ := 1) one_pos hp le_rfl hj hnj
    (pos := fun v : V n => v) (P := walkOf (cubeU n)) (walkOf_nonneg cubeU_weight)
    (sum_walkOf_le cubeU_weight) (fun u v huv => cubeU_adj fun h0 => huv (by
      unfold walkOf; rw [h0, zero_div])) (fun u x => by
      rw [filter_eq' univ x, if_pos (mem_univ x), sum_singleton, one_mul, Real.rpow_neg_one]
      unfold walkOf
      rw [cubeU_deg hn, div_one]; exact cubeU_le _) le_rfl u w
  convert h

/-- **Check for the dispersion lemma (ii)**: the hypotheses on a step hold with `c₀ = 1`, `a = 1`. -/
theorem cubeU_step (hn : 1 ≤ n) :
    StepHyp n 1 ((n : ℝ)⁻¹) (walkOf (cubeU n)) (fun v => v) (fun v => v) := by
  have hw : ∀ u v, walkOf (cubeU n) u v = cubeU n s(u, v) := fun u v => by
    unfold walkOf; rw [cubeU_deg hn, div_one]
  refine ⟨walkOf_nonneg cubeU_weight, fun u v => by rw [hw]; exact cubeU_le _,
    sum_walkOf_le cubeU_weight, fun v => ?_, fun u v h => cubeU_adj (by rwa [hw] at h),
    fun x => ?_, fun x => ?_⟩
  · simp only [hw]
    refine le_of_eq ((sum_congr rfl fun u _ => ?_).trans (cubeU_deg hn v))
    rw [Sym2.eq_swap]
  · rw [filter_eq' univ x]; simp
  · rw [filter_eq' univ x]; simp

/-! ## The diffusion lemma -/

/-- **Check for the diffusion lemma**: the uniform weight can absorb an increase of the degrees at two adjacent
positions. -/
theorem cubeU_diffusion (hn : 1 ≤ n) (x : V n) (i : Fin n) (j : ℕ) :
    ∃ L : Sym2 (V n) → ℝ, (∀ e, cubeU n e = 0 → L e = 0) ∧
      ∀ v, ∑ u, L s(v, u) = if v = x ∨ v = fl i x then 1 else 0 := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : x ≠ fl i x := (RuskeySavage.flip_ne i x).symm
  obtain ⟨L, h1, h2, -⟩ := toolDiffusion n 1 1 j hn zero_le_one le_rfl (V n) inferInstance
    inferInstance (cubeHor none) (cubeU n) sgn (fun v => if v = x ∨ v = fl i x then 1 else 0)
    cubeU_weight sgn_eq (fun u v he => sgn_adj (mem_cubeHor he).1)
    (fun v => by rw [cubeU_deg hn]; exact one_pos)
    (by rw [Real.rpow_neg_one]; exact cubeU_gap hn) (fun v => by
      simp only [cubeU_deg hn]
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_one, one_mul]
      have d1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have d2 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
      rw [d2]; push_cast
      exact pow_le_pow_left₀ (by norm_num) d1 n) (by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      have : (univ.filter fun v => v = x ∨ v = fl i x) = {x, fl i x} := by ext v; simp
      rw [this, sum_pair hne, sgn_fl, add_neg_cancel])
  exact ⟨L, h1, h2⟩

/-! ## The removal proposition -/

/-- **Check for the removal proposition**: two adjacent places and one more link are deleted from the uniform weight.
All the
hypotheses hold with `a = B = 1`, `C₅ = 0`, `c₀ = 2`, for every radius `H₀`. -/
theorem removal_example (hn : 1 ≤ n) (H₀ : ℕ) (x : V n) (i : Fin n) (e₂ : Sym2 (V n)) :
    RemovalHyp n 1 0 2 H₀ (fun v : V n => v) (cubeHor none) (cubeU n) {x, fl i x} ∅ {e₂} ∧
      HasGap (cubeU n) ((n : ℝ) ^ (-(1 : ℝ))) := by
  classical
  have hne : x ≠ fl i x := (RuskeySavage.flip_ne i x).symm
  refine ⟨⟨fun y => ?_, fun p q h => (mem_cubeHor h).1, cubeU_weight, cubeU_deg hn, fun e => ?_, ?_,
    fun p => ?_, ?_, fun p => ?_⟩, by rw [Real.rpow_neg_one]; exact cubeU_gap hn⟩
  · rw [filter_eq' univ y]; simp
  · rw [Real.rpow_neg_one]; exact cubeU_le e
  · rw [sum_pair hne, sgn_fl, add_neg_cancel]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (univ.filter fun q => (q ∈ ({x, fl i x} : Finset (V n)) ∨
        ∃ e ∈ (∅ : Finset (Sym2 (V n))), q ∈ e) ∧
        ∃ w : (edgeGraph (wsupp (cubeU n))).Walk p q, w.length ≤ H₀) ⊆ {x, fl i x} := by
      intro q hq
      rcases (mem_filter.1 hq).2.1 with h | ⟨e, he, -⟩
      · exact h
      · simp at he
    have h2 := (card_le_card h1).trans card_le_two
    exact_mod_cast h2
  · rw [card_singleton, Real.rpow_zero]; norm_num
  · have : deg ({e₂} : Finset (Sym2 (V n))) p ≤ 1 := by
      unfold deg; exact (card_filter_le _ _).trans_eq (card_singleton _)
    have h2 : (deg ({e₂} : Finset (Sym2 (V n))) p : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

/-! ## The small-change lemma -/

/-- One fair coin. -/
noncomputable def coin : FinProd where
  ι := Unit
  Ω := fun _ => Bool
  p := fun _ _ => 1 / 2
  p_nonneg := fun _ _ => by norm_num
  p_sum := fun _ => by simp

/-- `± h`, according to the coin. -/
noncomputable def coinSign (h : ℝ) (ω : coin.Outcome) : ℝ :=
  bif (show Bool from ω ()) then h else -h

lemma abs_coinSign {h : ℝ} (hh : 0 < h) (ω : coin.Outcome) : |coinSign h ω| = h := by
  unfold coinSign
  cases (show Bool from ω ()) <;> simp [abs_of_pos hh]

/-- **Check for the small-change lemma**: a coin decides the sign of a change `± h` of the degrees at two adjacent
positions. All the hypotheses hold with `a = B = C = C₀ = 1`, for `n ≥ 2` and every `h > 0`. -/
theorem small_example (hn : 2 ≤ n) {h : ℝ} (hh : 0 < h) (x : V n) (i : Fin n) :
    SmallHyp 1 1 1 1 h (none : Option (Fin n)) univ (cubeU n) coin
      (fun v => if v = x ∨ v = fl i x then (univ : Finset coin.ι) else ∅)
      (fun v ω => if v = x ∨ v = fl i x then coinSign h ω else 0) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : x ≠ fl i x := (RuskeySavage.flip_ne i x).symm
  have hpair : (univ.filter fun v => v = x ∨ v = fl i x) = {x, fl i x} := by ext v; simp
  constructor
  · intro _ _; change (0 : ℝ) < 1 / 2; norm_num
  · exact cubeU_weight
  · exact fun u v _ => ⟨mem_univ _, mem_univ _⟩
  · intro v _; rw [cubeU_deg hn1]; norm_num
  · intro v _; rw [cubeU_deg hn1]; norm_num
  · intro u v; rw [cubeU_deg hn1, Real.rpow_neg_one, mul_one]; exact cubeU_le _
  · intro j; rw [region_none, restrictTo_univ, Real.rpow_neg_one]; exact cubeU_gap hn1
  · intro v _ ω η he
    by_cases hv : v = x ∨ v = fl i x
    · simp only [if_pos hv]
      unfold coinSign
      rw [he () (by rw [if_pos hv]; exact mem_coe.2 (mem_univ _))]
    · simp only [if_neg hv]
  · intro ω v _
    split_ifs
    · rw [abs_coinSign hh, one_mul]
    · rw [abs_zero, one_mul]; exact hh.le
  · intro ω j
    rw [region_none, univ_inter]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, hpair, sum_pair hne, sgn_fl]
    ring
  · intro v _
    rw [Real.rpow_one]
    split_ifs
    · have : (univ : Finset coin.ι).card = 1 := rfl
      rw [this]; push_cast; linarith
    · simp
  · intro k
    rw [Real.rpow_one]
    have h1 : (univ.filter fun v => k ∈ (if v = x ∨ v = fl i x then (univ : Finset coin.ι) else ∅)) ⊆
        {x, fl i x} := by
      intro v hv
      by_contra hcon
      have hv' := (mem_filter.1 hv).2
      rw [if_neg (by simpa using hcon)] at hv'
      simp at hv'
    have h2 := (card_le_card h1).trans card_le_two
    have h3 : ((univ.filter fun v => k ∈ (if v = x ∨ v = fl i x then (univ : Finset coin.ι)
        else ∅)).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith
  · rw [Real.rpow_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (univ.filter fun v => v ∈ (univ : Finset (V n)) ∧ coin.expect (fun ω =>
        if v = x ∨ v = fl i x then coinSign h ω else 0) ≠ 0) ⊆ {x, fl i x} := by
      intro v hv
      by_contra hcon
      refine (mem_filter.1 hv).2.2 ?_
      have : ¬ (v = x ∨ v = fl i x) := by simpa using hcon
      simp only [if_neg this]
      exact coin.expect_const 0
    have h2 := (card_le_card h1).trans card_le_two
    refine le_trans ?_ hn2
    exact_mod_cast h2

end Combined.Proofs
