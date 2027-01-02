module

public import Duplex.Words.Size

@[expose] public section

/-!
# The sum over pairings of a product, with marked constant terms

`gain N c X` is the weighted sum of the coefficients of `c` at the radius `X`, up to the degree `N`.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {A : Type} [CommRing A] {N : A → ℝ} {r : ℝ} {σ : Type} [Fintype σ] [Algebra ℚ A] {M : ℕ}

/-- The sum of the norms of the coefficients of degree at most `M`, weighted by the powers of `X`. -/
def gain (N : A → ℝ) (M : ℕ) (c : PowerSeries A) (X : ℝ) : ℝ := ∑ l ∈ range (M + 1), N (PowerSeries.coeff l c) * X ^ l

lemma gain_nonneg (hN : Size N) (c : PowerSeries A) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ gain N M c X :=
  sum_nonneg fun _ _ => mul_nonneg (hN.nonneg _) (pow_nonneg hX _)

lemma gain_zero (c : PowerSeries A) : gain N M c 0 = N (PowerSeries.coeff 0 c) := by
  rw [gain, sum_range_succ']; simp

/-- The product of the gains is a sum over monomials. -/
lemma prod_gain (c : σ → PowerSeries A) (X : ℝ) : ∏ v, gain N M (c v) X =
    ∑ s ∈ Fintype.piFinset fun _ : σ => range (M + 1), (∏ v, N (PowerSeries.coeff (s v) (c v))) * X ^ (∑ v, s v) := by
  simp only [gain]
  rw [prod_univ_sum]
  exact sum_congr rfl fun s _ => by rw [prod_mul_distrib, prod_pow_eq_pow_sum]

/-- The terms of degree `2 p` of a product of series. -/
def slice (M p : ℕ) (σ : Type) [Fintype σ] : Finset (σ → ℕ) :=
  {s ∈ Fintype.piFinset fun _ : σ => range (M + 1) | ∑ v, s v = 2 * p}

lemma slice_bound (hN : Size N) (c : σ → PowerSeries A) {X : ℝ} (hX : 0 ≤ X) (p : ℕ) (hp : p ≠ 0) :
    (∑ s ∈ slice M p σ, ∏ v, N (PowerSeries.coeff (s v) (c v))) * X ^ (2 * p) ≤
      ∏ v, gain N M (c v) X - ∏ v, gain N M (c v) 0 := by
  have t (s : σ → ℕ) : 0 ≤ ∏ v, N (PowerSeries.coeff (s v) (c v)) := prod_nonneg fun _ _ => hN.nonneg _
  have z : ∏ v, gain N M (c v) 0 = ∑ s ∈ ({fun _ => 0} : Finset (σ → ℕ)),
      (∏ v, N (PowerSeries.coeff (s v) (c v))) * X ^ (∑ v, s v) := by
    simp [gain_zero]
  rw [le_sub_iff_add_le, z, prod_gain, sum_mul]
  have e : ∑ s ∈ slice M p σ, (∏ v, N (PowerSeries.coeff (s v) (c v))) * X ^ (2 * p) =
      ∑ s ∈ slice M p σ, (∏ v, N (PowerSeries.coeff (s v) (c v))) * X ^ (∑ v, s v) :=
    sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
  rw [e, ← sum_union]
  · refine sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) ?_) fun s _ _ =>
      mul_nonneg (t s) (pow_nonneg hX _)
    rw [singleton_subset_iff, Fintype.mem_piFinset]
    intro v; simp
  · rw [disjoint_singleton_right, slice, mem_filter]
    rintro ⟨_, h⟩
    simp at h
    omega

/-- The value with `p` pairs of a product of series. -/
theorem wick_product (hN : Size N) (hr : 0 ≤ r) (H : Matrix σ σ (PowerSeries A)) (hH : H.IsSymm) {κ : ℝ}
    (hκ : ∀ v w, Below N r (H v w) κ) (c : σ → PowerSeries A) (p : ℕ) :
    Below N r (level H p (MvPolynomial.map PowerSeries.C (prodPoly M c)))
      (places p * κ ^ p * ∑ s ∈ slice M p σ, ∏ v, N (PowerSeries.coeff (s v) (c v))) := by
  rw [prodPoly_eq, map_sum, map_sum, slice, mul_sum, sum_filter]
  refine Below.sum hN hr _ fun s _ => ?_
  have d : (Finsupp.equivFunOnFinite.symm s).degree = ∑ v, s v := by rw [Finsupp.degree_eq_sum]; rfl
  rw [MvPolynomial.map_monomial]
  by_cases h : ∑ v, s v = 2 * p
  · rw [if_pos h]
    refine (wick_monomial hN hr H hH hκ p _ _ (d.trans h)).mono ?_
    rcases isEmpty_or_nonempty σ with e | ⟨⟨i⟩⟩
    · have hp : p = 0 := by simp at h; omega
      subst hp
      simpa [places] using hN.one.le
    · exact mul_le_mul_of_nonneg_left (hN.prod _ _) (mul_nonneg (places_nonneg p) (pow_nonneg (hκ i i).nonneg p))
  · rw [if_neg h, level_monomial H hH p _ _ (by rwa [d])]
    exact below_zero hN

/-! ### Marked constant terms -/

/-- The series without its constant term. -/
def tail (c : PowerSeries A) : PowerSeries A := c - PowerSeries.C (PowerSeries.coeff 0 c)

lemma coeff_tail_zero (c : PowerSeries A) : PowerSeries.coeff 0 (tail c) = 0 := by simp [tail]
lemma coeff_tail (c : PowerSeries A) {l : ℕ} (h : l ≠ 0) : PowerSeries.coeff l (tail c) = PowerSeries.coeff l c := by
  simp [tail, PowerSeries.coeff_C, h]

/-- Marked letters: `1` on `S`, the tail on the other letters of `T`, the series elsewhere. -/
def marked (c : σ → PowerSeries A) (T S : Finset σ) (v : σ) : PowerSeries A :=
  if v ∈ S then 1 else if v ∈ T then tail (c v) else c v

lemma single_one (v : σ) : single M v (1 : PowerSeries A) = 1 := by
  rw [single, sum_eq_single 0]
  · simp
  · intro l _ hl; rw [PowerSeries.coeff_one, if_neg hl]; simp
  · simp

lemma single_split (v : σ) (c : PowerSeries A) :
    single M v c = MvPolynomial.C (PowerSeries.coeff 0 c) + single M v (tail c) := by
  rw [single, single, sum_range_succ', sum_range_succ' (fun l => MvPolynomial.C (PowerSeries.coeff l (tail c)) * _),
    coeff_tail_zero, pow_zero, mul_one, map_zero, zero_mul, add_zero, add_comm]
  congr 1
  exact sum_congr rfl fun l _ => by rw [coeff_tail _ (Nat.succ_ne_zero l)]

/-- Expansion over the set of the letters which take their constant term. -/
theorem prodPoly_split (c : σ → PowerSeries A) (T : Finset σ) :
    prodPoly M c = ∑ S ∈ T.powerset, MvPolynomial.C (∏ v ∈ S, PowerSeries.coeff 0 (c v)) * prodPoly M (marked c T S) := by
  have a : prodPoly M c = (∏ v ∈ T, single M v (c v)) * ∏ v ∈ univ \ T, single M v (c v) := by
    rw [prodPoly, ← prod_sdiff (subset_univ T), mul_comm]
  have b : ∏ v ∈ T, single M v (c v) = ∑ S ∈ T.powerset,
      (∏ v ∈ S, MvPolynomial.C (PowerSeries.coeff 0 (c v))) * ∏ v ∈ T \ S, single M v (tail (c v)) := by
    rw [← prod_add]
    exact prod_congr rfl fun v _ => single_split v (c v)
  rw [a, b, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.1 hS
  rw [map_prod, mul_assoc]
  congr 1
  rw [prodPoly, ← prod_sdiff (subset_univ T), ← prod_sdiff hS, mul_comm]
  have e1 : ∏ v ∈ S, single M v (marked c T S v) = 1 := prod_eq_one fun v hv => by
    rw [marked, if_pos hv, single_one]
  have e2 : ∏ v ∈ T \ S, single M v (marked c T S v) = ∏ v ∈ T \ S, single M v (tail (c v)) :=
    prod_congr rfl fun v hv => by
      rw [marked, if_neg (mem_sdiff.1 hv).2, if_pos (mem_sdiff.1 hv).1]
  have e3 : ∏ v ∈ univ \ T, single M v (marked c T S v) = ∏ v ∈ univ \ T, single M v (c v) :=
    prod_congr rfl fun v hv => by
      have := (mem_sdiff.1 hv).2
      rw [marked, if_neg fun h => this (hS h), if_neg this]
  rw [e1, e2, e3, mul_one]

end

end Duplex.Words
