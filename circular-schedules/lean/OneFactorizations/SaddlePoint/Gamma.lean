module

public import OneFactorizations.SaddlePoint.Rook

@[expose] public section

/-!
# The Gamma identity `W(t) = E R_B(t / X)`
-/

namespace OneFactorizations

open Finset Filter Equiv Polynomial MeasureTheory Set OneFactorizations.Common
open scoped Classical Topology

noncomputable section

/-- `N ^ k (N - 2k - 1)!! / (N - 1)!!` with `N = 2 n`: the `k`-th moment of `1 / X`. -/
def mom (n k : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) ^ k * ((2 * n - 2 * k - 1).doubleFactorial : ℝ) /
    ((2 * n - 1).doubleFactorial : ℝ)

lemma card_eq_two_mul {N : ℕ} {T : Finset (Fin N)} {σ : Perm (Fin N)} (hσ : σ ∈ mOn T) :
    T.card = 2 * (T.filter fun v => v < σ v).card := by
  have h := (mem_mOn.1 hσ).1
  set F := T.filter fun v => v < σ v with hF
  have hd : Disjoint F (F.image σ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv'
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 hv).2
    rw [h] at h2
    exact lt_asymm h1 h2
  have e : F ∪ F.image σ = T := verts_filter hσ
  conv_lhs => rw [← e]
  rw [card_union_of_disjoint hd, Finset.card_image_of_injective _ σ.injective, two_mul]

lemma rookTerm_eq {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) (T : Finset (Fin N))
    (σ : Perm (Fin N)) :
    rookTerm G p T σ = C (∏ v ∈ T.filter (fun v => v < σ v), Ymat G p v (σ v) / N) *
      X ^ (T.filter fun v => v < σ v).card := by
  unfold rookTerm
  rw [prod_mul_distrib, prod_const, map_prod]

lemma wTerm_eq {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin (2 * n))) (p : ℝ)
    (T : Finset (Fin (2 * n))) (σ : Perm (Fin (2 * n))) (hσ : σ ∈ mOn T) :
    C ((matchings (2 * n)).card : ℝ)⁻¹ *
        (C ((mOn Tᶜ).card : ℝ) *
          ∏ v ∈ T.filter (fun v => v < σ v), C (Ymat G p v (σ v)) * X) =
      C (mom n (T.filter fun v => v < σ v).card) * rookTerm G p T σ := by
  set k := (T.filter fun v => v < σ v).card with hk
  have hT : T.card = 2 * k := card_eq_two_mul hσ
  have hkn : k ≤ n := by
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  have hM : (matchings (2 * n)).card = (2 * n - 1).doubleFactorial := by
    rw [matchings_eq_mOn, card_mOn, card_univ, Fintype.card_fin, if_pos (even_two_mul n)]
  have hc : (mOn Tᶜ).card = (2 * n - 2 * k - 1).doubleFactorial := by
    rw [card_mOn, card_compl, Fintype.card_fin, hT, if_pos]
    exact ⟨n - k, by omega⟩
  have hN : ((2 * n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have e : ∏ v ∈ T.filter (fun v => v < σ v), Ymat G p v (σ v) =
      ((2 * n : ℕ) : ℝ) ^ k *
        ∏ v ∈ T.filter (fun v => v < σ v), Ymat G p v (σ v) / ((2 * n : ℕ) : ℝ) := by
    rw [prod_div_distrib, prod_const, ← hk, mul_div_cancel₀ _ (pow_ne_zero _ hN)]
  rw [rookTerm_eq, hM, hc, prod_mul_distrib, prod_const, ← map_prod, ← hk]
  simp only [← mul_assoc, ← map_mul]
  congr 2
  rw [e, mom]
  ring

lemma coeff_Wpoly {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin (2 * n))) (p : ℝ) (k : ℕ) :
    (Wpoly G p).coeff k = mom n k * (rookPoly G p).coeff k := by
  rw [Wpoly_eq, rookPoly, mul_sum, finsetSum_coeff, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum, finsetSum_coeff, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  rw [wTerm_eq hn G p T σ hσ, coeff_C_mul, rookTerm_eq, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [h]
  · simp

lemma natDegree_rookPoly_le {N : ℕ} (G : SimpleGraph (Fin N)) (p : ℝ) :
    (rookPoly G p).natDegree ≤ N / 2 := by
  unfold rookPoly
  refine natDegree_sum_le_of_forall_le _ _ fun T _ => ?_
  refine natDegree_sum_le_of_forall_le _ _ fun σ hσ => ?_
  rw [rookTerm_eq]
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have h1 := card_eq_two_mul hσ
  have h2 := card_le_univ T
  rw [Fintype.card_fin] at h2
  omega

/-- `∫ x^(n - 1/2 - k) e^(-n x)`. -/
def Jint (n k : ℕ) : ℝ := ∫ x in Ioi (0 : ℝ), x ^ ((n : ℝ) - 1 / 2 - k) * Real.exp (-(n * x))

lemma Jint_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    Jint n k = (1 / n) ^ ((n : ℝ) + 1 / 2 - k) * Real.Gamma ((n : ℝ) + 1 / 2 - k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1 / 2 - k) (r := n)
    (by linarith) hn0
  unfold Jint
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  congr 2
  ring

lemma Jint_integrable {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    IntegrableOn (fun x : ℝ => x ^ ((n : ℝ) - 1 / 2 - k) * Real.exp (-(n * x))) (Ioi 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ) - 1 / 2 - k) (b := n)
    (by linarith) zero_lt_one hn0
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma Jint_succ {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    Jint n (k + 1) = Jint n k * ((n : ℝ) / ((n : ℝ) - 1 / 2 - k)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  set a : ℝ := (n : ℝ) - 1 / 2 - k with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have e1 : (n : ℝ) + 1 / 2 - (k + 1 : ℕ) = a := by rw [ha]; push_cast; ring
  have e2 : (n : ℝ) + 1 / 2 - k = a + 1 := by rw [ha]; ring
  rw [Jint_eq hn hk, Jint_eq hn hk.le, e1, e2, Real.Gamma_add_one ha0.ne',
    Real.rpow_add_one (by positivity)]
  field_simp

lemma mom_succ {n k : ℕ} (hk : k < n) :
    mom n (k + 1) = mom n k * ((n : ℝ) / ((n : ℝ) - 1 / 2 - k)) := by
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  obtain ⟨r, hr⟩ : ∃ r, n = k + 1 + r := ⟨n - k - 1, by omega⟩
  have e1 : 2 * n - 2 * (k + 1) - 1 = 2 * r - 1 := by omega
  have e2 : 2 * n - 2 * k - 1 = 2 * r + 1 := by omega
  have e3 : (2 * r + 1).doubleFactorial = (2 * r + 1) * (2 * r - 1).doubleFactorial := by
    cases r with
    | zero => rfl
    | succ m =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.doubleFactorial_add_two,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have e4 : (n : ℝ) - 1 / 2 - k = (2 * r + 1) / 2 := by
    rw [hr]; push_cast; ring
  have hr0 : (0 : ℝ) < 2 * r + 1 := by positivity
  unfold mom
  rw [e1, e2, e3, e4, pow_succ]
  push_cast
  field_simp

lemma Jint_mom {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : Jint n k = Jint n 0 * mom n k := by
  induction k with
  | zero =>
    have h : ((2 * n - 1).doubleFactorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have e : mom n 0 = 1 := by
      unfold mom
      rw [mul_zero, Nat.sub_zero, pow_zero, one_mul, div_self h]
    rw [e, mul_one]
  | succ k ih =>
    rw [Jint_succ hn hk, mom_succ hk, ih (Nat.le_of_succ_le hk), mul_assoc]

/-- **The Gamma identity.** -/
theorem gamma_identity {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin (2 * n))) (p : ℝ) (t : ℂ) :
    IntegrableOn (fun x : ℝ => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) *
        aeval (t / x) (rookPoly G p)) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) *
        aeval (t / x) (rookPoly G p)) = (Jint n 0 : ℂ) * aeval t (Wpoly G p) := by
  set R := rookPoly G p with hR
  have hdR : R.natDegree < n + 1 := by
    have := natDegree_rookPoly_le G p
    rw [hR]; omega
  have hdW : (Wpoly G p).natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    rw [coeff_Wpoly hn, ← hR, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  set f : ℕ → ℝ → ℂ := fun k x => ((R.coeff k : ℂ) * t ^ k) *
    ((x ^ ((n : ℝ) - 1 / 2 - k) * Real.exp (-(n * x)) : ℝ) : ℂ) with hf
  have hpt : EqOn (fun x : ℝ => ((x ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n * x)) : ℝ) : ℂ) *
      aeval (t / x) R) (fun x => ∑ k ∈ range (n + 1), f k x) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    simp only
    rw [aeval_eq_sum_range' hdR, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e : x ^ ((n : ℝ) - 1 / 2 - k) = x ^ ((n : ℝ) - 1 / 2) / x ^ k := by
      rw [Real.rpow_sub hx0, Real.rpow_natCast]
    simp only [hf, e, Complex.real_smul, div_pow]
    push_cast
    ring
  have hint : ∀ k ∈ range (n + 1), IntegrableOn (f k) (Ioi 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact ((Jint_integrable hn (Nat.le_of_lt_succ hk)).ofReal (𝕜 := ℂ)).const_mul _
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun ?_ hpt.symm measurableSet_Ioi
    exact integrable_finsetSum _ hint
  · rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_finsetSum _ hint,
      aeval_eq_sum_range' hdW, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : (∫ x in Ioi (0 : ℝ), f k x) = (R.coeff k : ℂ) * t ^ k * (Jint n k : ℂ) := by
      simp only [hf]
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    rw [h1, Jint_mom hn (Nat.le_of_lt_succ hk), coeff_Wpoly hn, ← hR, Complex.real_smul]
    push_cast
    ring

end

end OneFactorizations
