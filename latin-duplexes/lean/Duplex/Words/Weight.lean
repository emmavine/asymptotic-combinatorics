module

public import Duplex.Words.LetterBound
public import NearTransversals.MomentBounds

@[expose] public section

/-!
# The functional of the moments and its two norms

The ring is the ring of polynomials in three variables `y_i`. The functional sends the product of the powers to the product of
the centred moments, and kills the degrees larger than `K`.
-/

namespace Duplex.Words
open Finset Duplex.Pairs NearTransversals
open scoped BigOperators Classical

noncomputable section

abbrev Ring3 := MvPolynomial (Fin 3) ℂ

/-- The sum of the moduli of the coefficients, weighted by the powers of `ρ`. -/
def wt (ρ : ℝ) (f : Ring3) : ℝ := ∑ s ∈ f.support, ‖f.coeff s‖ * ρ ^ s.degree

variable {ρ : ℝ}

lemma wt_eq (ρ : ℝ) (f : Ring3) {S : Finset (Fin 3 →₀ ℕ)} (h : f.support ⊆ S) :
    wt ρ f = ∑ s ∈ S, ‖f.coeff s‖ * ρ ^ s.degree :=
  sum_subset h fun s _ hs => by rw [MvPolynomial.notMem_support_iff.1 hs, norm_zero, zero_mul]

lemma wt_add (hρ : 0 ≤ ρ) (f g : Ring3) : wt ρ (f + g) ≤ wt ρ f + wt ρ g := by
  rw [wt_eq ρ f (subset_union_left (s₂ := g.support)), wt_eq ρ g (subset_union_right (s₁ := f.support)),
    wt_eq ρ (f + g) MvPolynomial.support_add, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [MvPolynomial.coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ _)

lemma wt_monomial (hρ : 0 ≤ ρ) (s : Fin 3 →₀ ℕ) (a : ℂ) : wt ρ (MvPolynomial.monomial s a) = ‖a‖ * ρ ^ s.degree := by
  rw [wt_eq ρ _ (MvPolynomial.support_monomial_subset), sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

lemma wt_sum (hρ : 0 ≤ ρ) {κ : Type} (S : Finset κ) (f : κ → Ring3) : wt ρ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, wt ρ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [wt]
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha]; exact (wt_add hρ _ _).trans (by linarith)

lemma wt_mul (hρ : 0 ≤ ρ) (f g : Ring3) : wt ρ (f * g) ≤ wt ρ f * wt ρ g := by
  have e : f * g = ∑ s ∈ f.support, ∑ t ∈ g.support, MvPolynomial.monomial (s + t) (f.coeff s * g.coeff t) := by
    conv_lhs => rw [f.as_sum, g.as_sum, sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  refine (wt_sum hρ _ _).trans ?_
  rw [wt, wt, sum_mul_sum]
  refine sum_le_sum fun s _ => (wt_sum hρ _ _).trans_eq (sum_congr rfl fun t _ => ?_)
  rw [wt_monomial hρ, norm_mul, map_add, pow_add]; ring

lemma wt_size (hρ : 0 ≤ ρ) : Size (wt ρ) where
  nonneg f := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)
  zero := by simp [wt]
  one := by
    have := wt_monomial hρ 0 1
    rw [show (MvPolynomial.monomial 0 1 : Ring3) = 1 from rfl] at this
    simpa using this
  neg f := by simp [wt, MvPolynomial.support_neg]
  add := wt_add hρ
  mul := wt_mul hρ

lemma wt_C (hρ : 0 ≤ ρ) (z : ℂ) : wt ρ (MvPolynomial.C z) = ‖z‖ := by
  have := wt_monomial hρ 0 z
  rw [show (MvPolynomial.monomial 0 z : Ring3) = MvPolynomial.C z from rfl] at this
  simpa using this

lemma wt_X (hρ : 0 ≤ ρ) (i : Fin 3) : wt ρ (MvPolynomial.X i) = ρ := by
  have := wt_monomial hρ (Finsupp.single i 1) 1
  rw [show (MvPolynomial.monomial (Finsupp.single i 1) 1 : Ring3) = MvPolynomial.X i from rfl] at this
  simpa using this

/-- The ring satisfies the hypotheses made for the letters. -/
lemma setting (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) (i : Fin 3) : Setting (wt ρ) MvPolynomial.C ρ (MvPolynomial.X i) :=
  ⟨wt_size hρ, fun z => (wt_C hρ z).le, (wt_X hρ i).le, hρ, h1⟩

/-! ### The functional -/

/-- The value of a monomial. -/
def value3 (m K : ℕ) (s : Fin 3 →₀ ℕ) : ℂ := if s.degree ≤ K then ∏ i, Moments.centered m (s i) else 0

def moment (m K : ℕ) : Ring3 →ₗ[ℂ] ℂ := (MvPolynomial.basisMonomials (Fin 3) ℂ).constr ℂ (value3 m K)

lemma moment_monomial (m K : ℕ) (s : Fin 3 →₀ ℕ) (a : ℂ) : moment m K (MvPolynomial.monomial s a) = a * value3 m K s := by
  have h : moment m K (MvPolynomial.monomial s 1) = value3 m K s := by
    have := (MvPolynomial.basisMonomials (Fin 3) ℂ).constr_basis ℂ (value3 m K) s
    simpa [moment] using this
  rw [show MvPolynomial.monomial s a = a • MvPolynomial.monomial s (1 : ℂ) by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    map_smul, h, smul_eq_mul]

/-- Two radii: `5 β` for at most `J` of the factors, `δ` for the others. -/
theorem centered_two {m J K : ℕ} {β δ : ℝ} (hm : 0 < m) (hJ : 0 < J) (hJK : J ≤ K) (hβ : β = √(J / m))
    (hδ : 10 * √(K / m) ≤ δ) (hK : 256 * K ≤ m) {a b : ℕ} (hb : b ≤ J) (hab : a + b ≤ K) :
    ‖Moments.centered m (a + b)‖ ≤ δ ^ a * (5 * β) ^ b := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have J0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have β0 : 0 < β := by rw [hβ]; positivity
  set L := max J (a + b) with hL
  have LK : L ≤ K := max_le hJK hab
  have L0 : 0 < L := hJ.trans_le (le_max_left _ _)
  have Lr : (0 : ℝ) < L := by exact_mod_cast L0
  have KL : √(L / m) ≤ √(K / m) := Real.sqrt_le_sqrt (by gcongr)
  have JL : β ≤ √(L / m) := by rw [hβ]; exact Real.sqrt_le_sqrt (by gcongr; exact le_max_left _ _)
  have s : SmallScale m L (√(L / m)) := by
    refine ⟨hm, L0, by positivity, ?_, ?_⟩
    · rw [show (1 / 16 : ℝ) = √(1 / 256) by rw [show (1 / 256 : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ m0]
      have : (256 : ℝ) * L ≤ m := by exact_mod_cast (Nat.mul_le_mul_left 256 LK).trans hK
      linarith
    · rw [Real.sq_sqrt (by positivity)]; field_simp
  have g := Moments.geometric s (show a + b ≤ 3 * L by have := le_max_right J (a + b); omega)
  refine g.trans ?_
  rw [pow_add]
  by_cases c : a + b ≤ J
  · have e : L = J := max_eq_left c
    rw [e, ← hβ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) a) (by positivity)
  · have e : L = a + b := max_eq_right (by omega)
    have q : √(L / m) = β * √(L / J) := by
      rw [hβ, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have r : √((L : ℝ) / J) ^ b ≤ 2 ^ a := by
      have t : ((L : ℝ) / J) ^ b ≤ 4 ^ a := by
        rcases Nat.eq_zero_or_pos b with z | z
        · rw [z, pow_zero]; exact one_le_pow₀ (by norm_num)
        · have b0 : (0 : ℝ) < b := by exact_mod_cast z
          have u : (L : ℝ) / J ≤ Real.exp (a / b) := by
            have v : (L : ℝ) / J ≤ L / b := by gcongr
            have w : (L : ℝ) / b = a / b + 1 := by rw [e]; push_cast; field_simp
            exact v.trans (w.le.trans (Real.add_one_le_exp _))
          refine (pow_le_pow_left₀ (by positivity) u b).trans ?_
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ b0.ne', ← Real.exp_one_pow]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) a
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      calc _ = ((L : ℝ) / J) ^ b := by rw [← pow_mul, mul_comm b 2, pow_mul, Real.sq_sqrt (by positivity)]
        _ ≤ 4 ^ a := t
        _ = _ := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
    calc (5 * √(L / m)) ^ a * (5 * √(L / m)) ^ b = (5 * √(L / m)) ^ a * (5 * β) ^ b * √((L : ℝ) / J) ^ b := by
          rw [mul_assoc, ← mul_pow (5 * β)]; congr 2; rw [q]; ring
      _ ≤ (5 * √(L / m)) ^ a * (5 * β) ^ b * 2 ^ a := mul_le_mul_of_nonneg_left r (by positivity)
      _ = (10 * √(L / m)) ^ a * (5 * β) ^ b := by rw [show 10 * √(L / m) = 5 * √(L / m) * 2 by ring, mul_pow _ 2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) a) (by positivity)

/-- The functional on a product: one factor has degree at most `J` in each variable. -/
theorem moment_mul {m J K : ℕ} {β δ : ℝ} (hm : 0 < m) (hJ : 0 < J) (hJK : J ≤ K) (hβ : β = √(J / m))
    (hδ : 10 * √(K / m) ≤ δ) (hK : 256 * K ≤ m) (T Q : Ring3) (hT : ∀ i, T.degreeOf i ≤ J) :
    ‖moment m K (T * Q)‖ ≤ wt (5 * β) T * wt δ Q := by
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  have v (t : Fin 3 →₀ ℕ) (ht : t ∈ T.support) (s : Fin 3 →₀ ℕ) :
      ‖value3 m K (t + s)‖ ≤ (5 * β) ^ t.degree * δ ^ s.degree := by
    rw [value3]
    split_ifs with c
    · rw [norm_prod, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
        ← prod_mul_distrib]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have l := (Finsupp.le_degree i (t + s)).trans c
      rw [Finsupp.add_apply] at l ⊢
      rw [add_comm, mul_comm]
      exact centered_two hm hJ hJK hβ hδ hK ((MvPolynomial.monomial_le_degreeOf i ht).trans (hT i)) (by omega)
    · rw [norm_zero]; positivity
  have e : T * Q = ∑ t ∈ T.support, ∑ s ∈ Q.support, MvPolynomial.monomial (t + s) (T.coeff t * Q.coeff s) := by
    conv_lhs => rw [T.as_sum, Q.as_sum, sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e, map_sum, wt, wt, sum_mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [moment_monomial, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (v t ht s) (by positivity)).trans_eq (by ring)

/-- The constant term of a letter of multiplicity one. -/
lemma letter_one (a : ℝ) (i : Fin 3) : PowerSeries.coeff 0 (letter (MvPolynomial.C (bias a : ℂ)) (MvPolynomial.C (a : ℂ))
    (1 + MvPolynomial.X i) 1 : PowerSeries Ring3) =
    MvPolynomial.C (bias a : ℂ) * (MvPolynomial.C ((a ^ 2 - 1 : ℝ) : ℂ) + MvPolynomial.C (-1) * MvPolynomial.X i) := by
  rw [letter_zero]
  congr 1
  simp only [power]
  simp; ring

/-- The marked constant terms, measured together. -/
theorem moment_marked {σ : Type} [Fintype σ] {m J K : ℕ} {β δ : ℝ} (hm : 0 < m) (hJ : 0 < J) (hJK : J ≤ K)
    (hβ : β = √(J / m)) (hδ : 10 * √(K / m) ≤ δ) (hK : 256 * K ≤ m) (a : σ → ℝ) (b : σ → Fin 3) (S : Finset σ)
    (hS : ∀ i, #{v ∈ S | b v = i} ≤ J) (Q : Ring3) :
    ‖moment m K ((∏ v ∈ S, PowerSeries.coeff 0 (letter (MvPolynomial.C (bias (a v) : ℂ)) (MvPolynomial.C (a v : ℂ))
      (1 + MvPolynomial.X (b v)) 1 : PowerSeries Ring3)) * Q)‖ ≤
      (∏ v ∈ S, 2 * (|a v ^ 2 - 1| + 5 * β)) * wt δ Q := by
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have h5 : 0 ≤ 5 * β := by positivity
  have δ0 : 0 ≤ δ := le_trans (by positivity) hδ
  refine (moment_mul hm hJ hJK hβ hδ hK _ Q fun i => ?_).trans
    (mul_le_mul_of_nonneg_right ?_ ((wt_size δ0).nonneg _))
  · refine (MvPolynomial.degreeOf_prod_le i S _).trans (le_trans ?_ (hS i))
    rw [card_filter]
    refine sum_le_sum fun v _ => ?_
    rw [letter_one]
    refine (MvPolynomial.degreeOf_C_mul_le _ i _).trans ((MvPolynomial.degreeOf_add_le i _ _).trans ?_)
    refine max_le (by rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le _) ((MvPolynomial.degreeOf_C_mul_le _ i _).trans ?_)
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> omega
  · refine ((wt_size h5).prod S _).trans (prod_le_prod₀ (fun _ _ => (wt_size h5).nonneg _) fun v _ => ?_)
    rw [letter_one]
    refine (wt_mul h5 _ _).trans (mul_le_mul ?_ ?_ ((wt_size h5).nonneg _) (by norm_num))
    · rw [wt_C h5, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bias_pos _)]; exact bias_le _
    · refine (wt_add h5 _ _).trans (add_le_add ?_ ?_)
      · rw [wt_C h5, Complex.norm_real, Real.norm_eq_abs]
      · refine (wt_mul h5 _ _).trans_eq ?_
        rw [wt_C h5, wt_X h5]; simp

end

end Duplex.Words
