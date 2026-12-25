module

public import Mathlib

/-!
# Counting lemmas copied from the project `random-assignment`

Sauer–Shelah count of the sign patterns of linear functions (this replaces Lemma 5.2 of the
article), counting integer vectors of small `ℓ¹` norm, and rounding towards zero.
-/

@[expose] public section

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace HyperTours

/-- Sets of the form `{x | t x ≤ φ x f}`, with `φ x` linear on a space of dimension `k`,
shatter no set of more than `k` points. -/
lemma card_le_of_shatters {X W : Type*} [Fintype X] [DecidableEq X] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (φ : X → W →ₗ[ℝ] ℝ) (t : X → ℝ)
    (A : Finset (Finset X))
    (hA : ∀ B ∈ A, ∃ f : W, ∀ x, x ∈ B ↔ t x ≤ φ x f)
    (s : Finset X) (hs : A.Shatters s) : s.card ≤ Module.finrank ℝ W := by
  classical
  by_contra hlt
  have hnli : ¬ LinearIndependent ℝ fun x : s => φ x := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe, show Module.finrank ℝ (W →ₗ[ℝ] ℝ) = Module.finrank ℝ W from
      Subspace.dual_finrank_eq] at this
    exact hlt this
  obtain ⟨g, hg, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have key : ∀ g : s → ℝ, ∑ x : s, g x • φ x = 0 → (∃ x, g x < 0) → False := by
    intro g hg ⟨y, hy⟩
    have pattern : ∀ P : X → Prop, ∃ f : W, ∀ x : s, (P x → t x ≤ φ x f) ∧
        (¬ P x → φ x f < t x) := by
      intro P
      obtain ⟨B, hB, hsB⟩ := hs (filter_subset P s)
      obtain ⟨f, hf⟩ := hA B hB
      refine ⟨f, fun x => ?_⟩
      have h1 : (x:X) ∈ B ↔ P x := by
        have h2 : (x:X) ∈ s ∩ B ↔ (x:X) ∈ s.filter P := by rw [hsB]
        rw [Finset.mem_inter, Finset.mem_filter] at h2
        simpa [x.2] using h2
      rw [← h1, hf]
      exact ⟨id, not_le.1⟩
    have hzero : ∀ f : W, ∑ x : s, g x * φ x f = 0 := by
      intro f
      have := LinearMap.congr_fun hg f
      simpa using this
    have hg' : ∀ x : X, True := fun _ => trivial
    set pos : X → Prop := fun x => ∃ h : x ∈ s, 0 < g ⟨x, h⟩ with hpos
    set neg : X → Prop := fun x => ∃ h : x ∈ s, g ⟨x, h⟩ < 0 with hneg
    obtain ⟨f₁, h₁⟩ := pattern pos
    obtain ⟨f₂, h₂⟩ := pattern neg
    have hp : ∀ x : s, pos x ↔ 0 < g x := fun x =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
    have hn : ∀ x : s, neg x ↔ g x < 0 := fun x =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
    have a : ∑ x : s, g x * t x < ∑ x : s, g x * φ x f₁ := by
      refine sum_lt_sum (fun x _ => ?_) ⟨y, mem_univ _, ?_⟩
      · rcases lt_trichotomy (g x) 0 with h | h | h
        · have := (h₁ x).2 (by rw [hp]; exact not_lt.2 h.le)
          exact (mul_le_mul_of_nonpos_left this.le h.le)
        · rw [h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left ((h₁ x).1 ((hp x).2 h)) h.le
      · have := (h₁ y).2 (by rw [hp]; exact not_lt.2 hy.le)
        exact mul_lt_mul_of_neg_left this hy
    have b : ∑ x : s, g x * φ x f₂ ≤ ∑ x : s, g x * t x := by
      refine sum_le_sum fun x _ => ?_
      rcases lt_trichotomy (g x) 0 with h | h | h
      · exact mul_le_mul_of_nonpos_left ((h₂ x).1 ((hn x).2 h)) h.le
      · rw [h, zero_mul, zero_mul]
      · have := (h₂ x).2 (by rw [hn]; exact not_lt.2 h.le)
        exact mul_le_mul_of_nonneg_left this.le h.le
    rw [hzero] at a b
    linarith
  rcases lt_or_gt_of_ne hx₀ with h | h
  · exact key g hg ⟨x₀, h⟩
  · refine key (fun x => -g x) ?_ ⟨x₀, neg_lt_zero.2 h⟩
    have hneg : ∑ x : s, (-g x) • φ x.1 = -∑ x : s, g x • φ x.1 := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_congr _ _ fun x => by module
    rw [hneg, hg, neg_zero]

lemma sum_choose_le (M k : ℕ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∑ j ∈ Finset.Iic k, (M.choose j : ℝ) ≤ rexp (k * -Real.log x + M * x) := by
  have h1 : (∑ j ∈ Finset.Iic k, (M.choose j : ℝ)) * x ^ k ≤ (x + 1) ^ M := by
    rw [sum_mul, add_pow]
    have h2 : ∀ j ∈ Finset.Iic k, (M.choose j : ℝ) * x ^ k
        ≤ x ^ j * 1 ^ (M - j) * M.choose j := by
      intro j hj
      rw [one_pow, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hx1 (Finset.mem_Iic.1 hj))
        (Nat.cast_nonneg _)
    refine (sum_le_sum h2).trans ?_
    have h3 : ∀ j ∈ Finset.Iic k, j ∉ range (M+1) → x ^ j * 1 ^ (M - j) * (M.choose j : ℝ) = 0 := by
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [← sum_filter_of_ne (p := fun j => j ∈ range (M+1)) fun j hj h => by
      by_contra hc; exact h (h3 j hj hc)]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2)
      fun j _ _ => by positivity
  have h4 : (x + 1) ^ M ≤ rexp (M * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) M
  have h5 : x ^ k = rexp (-(k * -Real.log x)) := by
    rw [show -(k * -Real.log x) = k * Real.log x by ring, Real.exp_nat_mul, Real.exp_log hx]
  have h6 := h1.trans h4
  rw [h5, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at h6
  rwa [add_comm] at h6


/-- Counting integer vectors with small `ℓ¹` norm. -/
lemma sum_geom_Icc (r : ℝ) (hr : r < 1) (hr0 : 0 ≤ r) (K : ℕ) :
    ∑ z ∈ Finset.Icc (-(K:ℤ)) K, r ^ z.natAbs ≤ (1 + r) / (1 - r) := by
  have key : (1 - r) * ∑ z ∈ Finset.Icc (-(K:ℤ)) K, r ^ z.natAbs = 1 + r - 2 * r ^ (K+1) := by
    induction K with
    | zero => simp; ring
    | succ K ih =>
      have h1 : Finset.Icc (-((K+1 : ℕ):ℤ)) ((K+1 : ℕ):ℤ)
          = insert (-((K+1 : ℕ):ℤ)) (insert (((K+1 : ℕ)):ℤ) (Finset.Icc (-(K:ℤ)) K)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast; omega
      have h2 : (-((K+1 : ℕ):ℤ)) ∉ insert (((K+1 : ℕ)):ℤ) (Finset.Icc (-(K:ℤ)) K) := by
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast; omega
      have h3 : (((K+1 : ℕ)):ℤ) ∉ Finset.Icc (-(K:ℤ)) K := by
        simp only [Finset.mem_Icc]
        push_cast; omega
      rw [h1, sum_insert h2, sum_insert h3, Int.natAbs_neg, Int.natAbs_natCast, mul_add, mul_add,
        ih]
      ring
  rw [le_div_iff₀ (by linarith), mul_comm, key]
  linarith [pow_nonneg hr0 (K+1)]

lemma card_small_vectors {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr : r < 1)
    (hr0 : 0 < r) (K : ℕ) (t : ℝ) (ht : r = rexp (-t)) (M : ℝ) :
    (((Fintype.piFinset fun _ : ι => Finset.Icc (-(K:ℤ)) K).filter
        fun ν => ∑ i, ((ν i).natAbs : ℝ) ≤ M).card : ℝ)
      ≤ rexp (t * M) * ((1 + r) / (1 - r)) ^ Fintype.card ι := by
  have ht0 : 0 ≤ t := by
    have := hr.le
    rw [ht, Real.exp_le_one_iff] at this
    linarith
  set box := Fintype.piFinset fun _ : ι => Finset.Icc (-(K:ℤ)) K
  have h1 : ∀ ν ∈ box.filter (fun ν => ∑ i, ((ν i).natAbs : ℝ) ≤ M),
      (1:ℝ) ≤ rexp (t * M) * ∏ i, r ^ (ν i).natAbs := by
    intro ν hν
    have h2 := (mem_filter.1 hν).2
    have h3 : ∏ i, r ^ (ν i).natAbs = rexp (-(t * ∑ i, ((ν i).natAbs : ℝ))) := by
      rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun i _ => ?_
      rw [ht, ← Real.exp_nat_mul]; congr 1; ring
    rw [h3, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have := mul_le_mul_of_nonneg_left h2 ht0
    linarith
  have h4 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ box) fun ν _ _ =>
    prod_nonneg fun i _ => pow_nonneg hr0.le _).trans ?_
  rw [sum_prod_piFinset (Finset.Icc (-(K:ℤ)) K) fun _ (z : ℤ) => r ^ z.natAbs, prod_const,
    card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr0.le _)
    (sum_geom_Icc r hr hr0.le K) _

/-- Truncation towards zero. -/
noncomputable def trunc0 (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

lemma trunc0_spec (x : ℝ) : |x - trunc0 x| ≤ 1 ∧ ((trunc0 x).natAbs : ℝ) ≤ |x| := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  unfold trunc0
  split_ifs with h
  · have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.2 h
    rw [abs_of_nonneg h3, abs_of_nonneg h, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, h1⟩
  · have h0 : x < 0 := not_le.1 h
    have h1 := Int.le_ceil x
    have h2 := Int.ceil_lt_add_one x
    have h3 : (⌈x⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.2 (by simpa using h0.le)
    rw [abs_of_nonpos h3, abs_of_neg h0, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The number of sets `{x | t x ≤ φ x f}` obtained when `f` runs through a space of dimension
`k` is at most `∑_{j ≤ k} binom(M, j)`. -/
lemma card_patterns_le {X W : Type*} [Fintype X] [DecidableEq X] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (φ : X → W →ₗ[ℝ] ℝ) (t : X → ℝ)
    (A : Finset (Finset X)) (hA : ∀ B ∈ A, ∃ f : W, ∀ x, x ∈ B ↔ t x ≤ φ x f) :
    A.card ≤ ∑ j ∈ Finset.Iic (Module.finrank ℝ W), (Fintype.card X).choose j := by
  refine (Finset.card_le_card_shatterer A).trans ?_
  have h : A.shatterer ⊆ (Finset.Iic (Module.finrank ℝ W)).biUnion
      fun j => Finset.univ.powersetCard j := by
    intro s hs
    rw [Finset.mem_shatterer] at hs
    rw [Finset.mem_biUnion]
    exact ⟨s.card, Finset.mem_Iic.2 (card_le_of_shatters φ t A hA s hs),
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun j _ => by rw [Finset.card_powersetCard, Finset.card_univ]

end HyperTours
