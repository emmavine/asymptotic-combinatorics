module

public import Duplex.Pairs.Application

@[expose] public section

/-!
# Weighted sums of coefficients

`Size N` says that `N` is a submultiplicative seminorm. `Below N r F c` says that the norms of the coefficients of the
series `F`, weighted by the powers of `r`, have sum at most `c`.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {A : Type} [CommRing A]

structure Size (N : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ N a
  zero : N 0 = 0
  one : N 1 = 1
  neg : ∀ a, N (-a) = N a
  add : ∀ a b, N (a + b) ≤ N a + N b
  mul : ∀ a b, N (a * b) ≤ N a * N b

variable {N : A → ℝ}

lemma Size.sum (h : Size N) {ι : Type} (s : Finset ι) (f : ι → A) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (h.add _ _).trans (by linarith)

lemma Size.prod (h : Size N) {ι : Type} (s : Finset ι) (f : ι → A) : N (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.one.le
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h.mul _ _).trans (mul_le_mul_of_nonneg_left ih (h.nonneg _))

lemma Size.pow (h : Size N) (a : A) (k : ℕ) : N (a ^ k) ≤ N a ^ k := by
  simpa using h.prod (range k) fun _ => a

lemma Size.nat (h : Size N) (a : A) (k : ℕ) : N (a * k) ≤ N a * k := by
  induction k with
  | zero => simp [h.zero]
  | succ k ih =>
    push_cast
    rw [mul_add, mul_one, mul_add, mul_one]
    exact (h.add _ _).trans (by linarith)

/-- The weighted sum of the coefficients is at most `c`. -/
def Below (N : A → ℝ) (r : ℝ) (F : PowerSeries A) (c : ℝ) : Prop :=
  ∀ n, ∑ h ∈ range n, N (PowerSeries.coeff h F) * r ^ h ≤ c

variable {r : ℝ}

lemma Below.nonneg {F : PowerSeries A} {c : ℝ} (h : Below N r F c) : 0 ≤ c := by simpa using h 0

lemma Below.mono {F : PowerSeries A} {c d : ℝ} (h : Below N r F c) (hc : c ≤ d) : Below N r F d := fun n => (h n).trans hc

lemma Below.coeff {F : PowerSeries A} {c : ℝ} (h : Below N r F c) (hN : Size N) (hr : 0 ≤ r) (k : ℕ) :
    N (PowerSeries.coeff k F) * r ^ k ≤ c :=
  (single_le_sum (f := fun k => N (PowerSeries.coeff k F) * r ^ k)
    (fun _ _ => mul_nonneg (hN.nonneg _) (pow_nonneg hr _)) (self_mem_range_succ k)).trans (h (k + 1))

lemma Below.add (hN : Size N) (hr : 0 ≤ r) {F G : PowerSeries A} {c d : ℝ} (hF : Below N r F c) (hG : Below N r G d) :
    Below N r (F + G) (c + d) := fun n => by
  refine le_trans ?_ (add_le_add (hF n) (hG n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (hN.add _ _) (pow_nonneg hr _)

lemma Below.neg (hN : Size N) {F : PowerSeries A} {c : ℝ} (hF : Below N r F c) : Below N r (-F) c := fun n => by
  simpa only [map_neg, hN.neg] using hF n

lemma below_zero (hN : Size N) : Below N r (0 : PowerSeries A) 0 := fun n => by simp [hN.zero]

lemma Below.sum (hN : Size N) (hr : 0 ≤ r) {ι : Type} (s : Finset ι) {F : ι → PowerSeries A} {c : ι → ℝ}
    (h : ∀ i ∈ s, Below N r (F i) (c i)) : Below N r (∑ i ∈ s, F i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => exact below_zero hN
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add hN hr (ih fun i hi => h i (mem_insert_of_mem hi))

lemma Below.mul (hN : Size N) (hr : 0 ≤ r) {F G : PowerSeries A} {c d : ℝ} (hF : Below N r F c) (hG : Below N r G d) :
    Below N r (F * G) (c * d) := fun n => by
  have t (F : PowerSeries A) (k : ℕ) : 0 ≤ N (PowerSeries.coeff k F) * r ^ k := mul_nonneg (hN.nonneg _) (pow_nonneg hr _)
  calc ∑ h ∈ range n, N (PowerSeries.coeff h (F * G)) * r ^ h
      ≤ ∑ h ∈ range n, ∑ k ∈ range (h + 1), (N (PowerSeries.coeff k F) * r ^ k) *
          (N (PowerSeries.coeff (h - k) G) * r ^ (h - k)) := by
        refine sum_le_sum fun h _ => ?_
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G]
        refine (mul_le_mul_of_nonneg_right (hN.sum _ _) (pow_nonneg hr _)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun k hk => ?_
        have e : r ^ h = r ^ k * r ^ (h - k) := by rw [← pow_add]; congr 1; have := mem_range.1 hk; omega
        refine (mul_le_mul_of_nonneg_right (hN.mul _ _) (pow_nonneg hr _)).trans_eq ?_
        rw [e]; ring
    _ ≤ ∑ k ∈ range n, (N (PowerSeries.coeff k F) * r ^ k) * d := by
        rw [sum_range_diag_flip n fun k i => (N (PowerSeries.coeff k F) * r ^ k) * (N (PowerSeries.coeff i G) * r ^ i)]
        refine sum_le_sum fun k _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hG _) (t F k)
    _ ≤ c * d := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hF n) hG.nonneg

lemma below_C (hN : Size N) (hr : 0 ≤ r) (a : A) : Below N r (PowerSeries.C a) (N a) := fun n => by
  rcases n with _ | n
  · simpa using hN.nonneg a
  · rw [sum_range_succ', sum_eq_zero fun k _ => ?_]
    · simp
    · rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k), hN.zero, zero_mul]

/-! ### The sum over pairings of one monomial -/

/-- The number of pairings of `2 p` places. -/
def places (p : ℕ) : ℝ := ∏ i ∈ range p, (2 * (i : ℝ) + 1)

lemma places_nonneg (p : ℕ) : 0 ≤ places p := prod_nonneg fun _ _ => by positivity

lemma places_le (p : ℕ) : places p ≤ (2 * (p : ℝ)) ^ p := by
  have h : places p ≤ ∏ _i ∈ range p, (2 * (p : ℝ)) := by
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    have : (i : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hi
    linarith
  simpa using h

variable {σ : Type} [Fintype σ] [Algebra ℚ A]

/-- If all entries are below `κ`, a monomial of degree `2 p` costs at most `places p * κ ^ p`. -/
theorem wick_monomial (hN : Size N) (hr : 0 ≤ r) (H : Matrix σ σ (PowerSeries A)) (hH : H.IsSymm) {κ : ℝ}
    (hκ : ∀ v w, Below N r (H v w) κ) (p : ℕ) : ∀ (s : σ →₀ ℕ) (a : A), s.degree = 2 * p →
    Below N r (level H p (MvPolynomial.monomial s (PowerSeries.C a))) (places p * κ ^ p * N a) := by
  induction p with
  | zero =>
    intro s a h
    rw [(Finsupp.degree_eq_zero_iff s).1 (by omega), level_zero]
    simpa [places] using below_C hN hr a
  | succ p ih =>
    intro s a h
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra! c
      rw [show s = 0 from Finsupp.ext c] at h
      simp at h
    have κ0 : 0 ≤ κ := (hκ i i).nonneg
    rw [monomial_split hi, level_X H hH]
    have ds : (s - Finsupp.single i 1).degree = 2 * p + 1 := by have := degree_sub hi; omega
    set s' := s - Finsupp.single i 1 with hs'
    have b (j : σ) : Below N r (H i j * level H p (MvPolynomial.pderiv j (MvPolynomial.monomial s' (PowerSeries.C a))))
        (κ * (places p * κ ^ p * (N a * s' j))) := by
      refine (hκ i j).mul hN hr ?_
      rw [MvPolynomial.pderiv_monomial, ← map_natCast (PowerSeries.C (R := A)), ← map_mul]
      by_cases c : s' j = 0
      · rw [c]; simpa using below_zero hN
      · exact (ih _ _ (by have := degree_sub c; omega)).mono (mul_le_mul_of_nonneg_left (hN.nat _ _)
          (mul_nonneg (places_nonneg p) (pow_nonneg κ0 p)))
    refine (Below.sum hN hr univ fun j _ => b j).mono (le_of_eq ?_)
    have c : ∑ j, (s' j : ℝ) = 2 * p + 1 := by
      have := ds
      rw [Finsupp.degree_eq_sum] at this
      exact_mod_cast this
    simp only [← mul_sum, c]
    rw [places, places, prod_range_succ]; ring

end

end Duplex.Words
