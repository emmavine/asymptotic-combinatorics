module

public import Duplex.Words.Split

@[expose] public section

/-!
# The part with at least one pair

The constant terms of the letters of `T` are kept apart. They are measured together by a linear functional, the other
coefficients by the seminorm.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {A : Type} [CommRing A] {N : A → ℝ} {r : ℝ} {σ : Type} [Fintype σ] [Algebra ℚ A] {M : ℕ}

/-- With `p` pairs there are at least `p` factors `τ`. -/
lemma level_dvd (H : Matrix σ σ (PowerSeries A)) (hH : H.IsSymm) (h0 : ∀ v w, PowerSeries.coeff 0 (H v w) = 0) (p : ℕ) :
    ∀ f : MvPolynomial σ (PowerSeries A), (PowerSeries.X : PowerSeries A) ^ p ∣ level H p f := by
  have d (v w : σ) : (PowerSeries.X : PowerSeries A) ∣ H v w := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  have mono : ∀ (s : σ →₀ ℕ) (a : PowerSeries A), (PowerSeries.X : PowerSeries A) ^ p ∣ level H p (MvPolynomial.monomial s a) := by
    induction p with
    | zero => simp
    | succ p ih =>
      intro s a
      by_cases z : ∃ i, s i ≠ 0
      · obtain ⟨i, hi⟩ := z
        rw [monomial_split hi, level_X H hH]
        refine dvd_sum fun j _ => ?_
        rw [pow_succ', MvPolynomial.pderiv_monomial]
        exact mul_dvd_mul (d i j) (ih _ _)
      · push Not at z
        rw [show s = 0 from Finsupp.ext z]
        have := level_C H p a
        rw [show MvPolynomial.monomial (0 : σ →₀ ℕ) a = MvPolynomial.C a from rfl, this]
        exact dvd_zero _
  intro f
  rw [f.as_sum, map_sum]
  exact dvd_sum fun s _ => mono s _

/-- The coefficient of `τ ^ h` of `D * pairings H f`, by the number of pairs of the new matrix. -/
lemma coeff_pairings (H : Matrix σ σ (PowerSeries A)) (hH : H.IsSymm) (h0 : ∀ v w, PowerSeries.coeff 0 (H v w) = 0)
    (D : PowerSeries A) (f : MvPolynomial σ (PowerSeries A)) (h : ℕ) :
    PowerSeries.coeff h (D * pairings H f) = ∑ p ∈ range (h + 1), PowerSeries.coeff h (D * level H p f) := by
  rw [pairings_eq H hH f (n := f.totalDegree + 1 + (h + 1)) (by omega), mul_sum, map_sum]
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun p _ hp => ?_
  obtain ⟨w, hw⟩ := level_dvd H hH h0 p f
  rw [mem_range] at hp
  rw [hw, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-- The cost of one letter at the radius `X`. -/
def cost (N : A → ℝ) (M : ℕ) (c : σ → PowerSeries A) (T : Finset σ) (t : σ → ℝ) (X : ℝ) (v : σ) : ℝ :=
  if v ∈ T then t v + gain N M (tail (c v)) X else gain N M (c v) X

lemma sum_marked (hN : Size N) (c : σ → PowerSeries A) (T : Finset σ) (t : σ → ℝ) (X : ℝ) :
    ∑ S ∈ T.powerset, (∏ v ∈ S, t v) * ∏ v, gain N M (marked c T S v) X = ∏ v, cost N M c T t X v := by
  have a : ∏ v, cost N M c T t X v =
      (∏ v ∈ T, (t v + gain N M (tail (c v)) X)) * ∏ v ∈ univ \ T, gain N M (c v) X := by
    rw [← prod_sdiff (subset_univ T), mul_comm]
    congr 1
    · exact prod_congr rfl fun v hv => by rw [cost, if_pos hv]
    · exact prod_congr rfl fun v hv => by rw [cost, if_neg (mem_sdiff.1 hv).2]
  rw [a, prod_add, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hS := mem_powerset.1 hS
  rw [mul_assoc]
  congr 1
  rw [← prod_sdiff (subset_univ T), ← prod_sdiff hS, mul_comm]
  have g1 : gain N M (1 : PowerSeries A) X = 1 := by
    rw [gain, sum_range_succ', sum_eq_zero fun l _ => by rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero l), hN.zero, zero_mul]]
    simp [hN.one]
  have e1 : ∏ v ∈ S, gain N M (marked c T S v) X = 1 := prod_eq_one fun v hv => by rw [marked, if_pos hv, g1]
  have e2 : ∏ v ∈ T \ S, gain N M (marked c T S v) X = ∏ v ∈ T \ S, gain N M (tail (c v)) X :=
    prod_congr rfl fun v hv => by rw [marked, if_neg (mem_sdiff.1 hv).2, if_pos (mem_sdiff.1 hv).1]
  have e3 : ∏ v ∈ univ \ T, gain N M (marked c T S v) X = ∏ v ∈ univ \ T, gain N M (c v) X :=
    prod_congr rfl fun v hv => by
      have := (mem_sdiff.1 hv).2
      rw [marked, if_neg fun h => this (hS h), if_neg this]
  rw [e1, e2, e3, mul_one]

/-- The contribution of `p ≥ 1` pairs. -/
lemma pair_part (hN : Size N) (hr : 0 ≤ r) (H : Matrix σ σ (PowerSeries A)) (hH : H.IsSymm) {κ : ℝ}
    (hκ : ∀ v w, Below N r (H v w) κ) {D : PowerSeries A} {d : ℝ} (hD : Below N r D d) (c : σ → PowerSeries A)
    (T : Finset σ) (Φ : A →+ ℂ) (t : σ → ℝ) (ht : ∀ v ∈ T, 0 ≤ t v)
    (hΦ : ∀ S ⊆ T, ∀ Q, ‖Φ ((∏ v ∈ S, PowerSeries.coeff 0 (c v)) * Q)‖ ≤ (∏ v ∈ S, t v) * N Q)
    (p h : ℕ) (hp : p ≠ 0) {X : ℝ} (hX : 0 ≤ X) (hk : 8 * p * κ ≤ X ^ 2) :
    ‖Φ (PowerSeries.coeff h (D * level H p (MvPolynomial.map PowerSeries.C (prodPoly M c))))‖ * r ^ h ≤
      d * ((1 / 4) ^ p * (∏ v, cost N M c T t X v - ∏ v, cost N M c T t 0 v)) := by
  have rp : 0 ≤ r ^ h := pow_nonneg hr h
  have e : Φ (PowerSeries.coeff h (D * level H p (MvPolynomial.map PowerSeries.C (prodPoly M c)))) =
      ∑ S ∈ T.powerset, Φ ((∏ v ∈ S, PowerSeries.coeff 0 (c v)) *
        PowerSeries.coeff h (D * level H p (MvPolynomial.map PowerSeries.C (prodPoly M (marked c T S))))) := by
    rw [prodPoly_split c T, map_sum, map_sum, mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [map_mul (MvPolynomial.map (PowerSeries.C (R := A))), MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_left_comm,
      PowerSeries.coeff_C_mul]
  rcases isEmpty_or_nonempty σ with em | ⟨⟨i⟩⟩
  · have z : level H p (MvPolynomial.map PowerSeries.C (prodPoly M c)) = 0 := by
      refine level_eq_zero H hH p _ fun s _ hs => hp ?_
      rw [Finsupp.degree_eq_sum] at hs
      simp at hs; exact hs
    rw [z]; simp
  have κ0 : 0 ≤ κ := (hκ i i).nonneg
  have q : places p * κ ^ p ≤ (1 / 4) ^ p * X ^ (2 * p) := by
    calc places p * κ ^ p ≤ (2 * (p : ℝ)) ^ p * κ ^ p := mul_le_mul_of_nonneg_right (places_le p) (pow_nonneg κ0 p)
      _ = (2 * p * κ) ^ p := by rw [← mul_pow]
      _ ≤ (1 / 4 * X ^ 2) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ = _ := by rw [mul_pow, ← pow_mul]
  have b (S : Finset σ) (hS : S ∈ T.powerset) : ‖Φ ((∏ v ∈ S, PowerSeries.coeff 0 (c v)) *
      PowerSeries.coeff h (D * level H p (MvPolynomial.map PowerSeries.C (prodPoly M (marked c T S)))))‖ * r ^ h ≤
      d * ((1 / 4) ^ p * ((∏ v ∈ S, t v) * ∏ v, gain N M (marked c T S v) X -
        (∏ v ∈ S, t v) * ∏ v, gain N M (marked c T S v) 0)) := by
    have hS := mem_powerset.1 hS
    have t0 : 0 ≤ ∏ v ∈ S, t v := prod_nonneg fun v hv => ht v (hS hv)
    have u := (hD.mul hN hr (wick_product (M := M) hN hr H hH hκ (marked c T S) p)).coeff hN hr h
    have w := slice_bound (M := M) hN (marked c T S) hX p hp
    refine (mul_le_mul_of_nonneg_right (hΦ S hS _) rp).trans ?_
    rw [mul_assoc, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left u t0).trans ?_
    set W := ∑ s ∈ slice M p σ, ∏ v, N (PowerSeries.coeff (s v) (marked c T S v)) with hW
    have W0 : 0 ≤ W := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hN.nonneg _
    have k : places p * κ ^ p * W ≤ (1 / 4) ^ p *
        (∏ v, gain N M (marked c T S v) X - ∏ v, gain N M (marked c T S v) 0) :=
      calc _ ≤ (1 / 4) ^ p * X ^ (2 * p) * W := mul_le_mul_of_nonneg_right q W0
        _ = (1 / 4) ^ p * (W * X ^ (2 * p)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left w (by positivity)
    calc _ ≤ (∏ v ∈ S, t v) * (d * ((1 / 4) ^ p *
        (∏ v, gain N M (marked c T S v) X - ∏ v, gain N M (marked c T S v) 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k hD.nonneg) t0
      _ = _ := by ring
  rw [e, ← sum_marked (M := M) hN c T t X, ← sum_marked (M := M) hN c T t 0, ← sum_sub_distrib, mul_sum, mul_sum]
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) rp).trans ((sum_mul _ _ _).le.trans (sum_le_sum b))

/-- The value with the Gaussian factor is its main term, up to the contribution of the pairs of the new matrix. -/
theorem core (hN : Size N) (hr : 0 ≤ r) (H : Matrix σ σ (PowerSeries A)) (hH : H.IsSymm)
    (h0 : ∀ v w, PowerSeries.coeff 0 (H v w) = 0) {κ : ℝ}
    (hκ : ∀ v w, Below N r (H v w) κ) {D : PowerSeries A} {d : ℝ} (hD : Below N r D d) (c : σ → PowerSeries A)
    (T : Finset σ) (Φ : A →+ ℂ) (t : σ → ℝ) (ht : ∀ v ∈ T, 0 ≤ t v)
    (hΦ : ∀ S ⊆ T, ∀ Q, ‖Φ ((∏ v ∈ S, PowerSeries.coeff 0 (c v)) * Q)‖ ≤ (∏ v ∈ S, t v) * N Q)
    (X : ℕ → ℝ) (hX : ∀ p, 0 ≤ X p) (hk : ∀ p : ℕ, 8 * p * κ ≤ X p ^ 2) (h : ℕ) :
    ‖Φ (PowerSeries.coeff h (D * pairings H (MvPolynomial.map PowerSeries.C (prodPoly M c)))) -
        Φ (PowerSeries.coeff h D * ∏ v, PowerSeries.coeff 0 (c v))‖ * r ^ h ≤
      d * ∑ p ∈ range h, (1 / 4) ^ (p + 1) * (∏ v, cost N M c T t (X (p + 1)) v - ∏ v, cost N M c T t 0 v) := by
  have z : PowerSeries.coeff h (D * level H 0 (MvPolynomial.map PowerSeries.C (prodPoly M c))) =
      PowerSeries.coeff h D * ∏ v, PowerSeries.coeff 0 (c v) := by
    have k := coeff_prodPoly (N := M) c 0 (by simp)
    have l : MvPolynomial.eval 0 (MvPolynomial.map (PowerSeries.C (R := A)) (prodPoly M c)) =
        PowerSeries.C (MvPolynomial.eval 0 (prodPoly M c)) := by
      rw [MvPolynomial.map_eval]; congr 2; ext; simp
    rw [level_zero, l, PowerSeries.coeff_mul_C]
    congr 1
    have e : MvPolynomial.eval (0 : σ → A) (prodPoly M c) = (prodPoly M c).coeff 0 := by
      rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    rw [e, k]; simp
  rw [coeff_pairings H hH h0, sum_range_succ', z, map_add, add_sub_cancel_right, map_sum, mul_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr h)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun p _ => pair_part hN hr H hH hκ hD c T Φ t ht hΦ (p + 1) h (Nat.succ_ne_zero p) (hX _) (hk (p + 1))

end

end Duplex.Words
