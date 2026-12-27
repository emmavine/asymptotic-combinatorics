module

public import Mathlib

@[expose] public section

/-!
# Holomorphic Gaussian moments, defined algebraically

`haf W n` plays the role of `E[∏ ξ_a ^ n_a]` for a centred "Gaussian" of complex symmetric
covariance `W`.
-/

namespace OneFactorizations.ClusterExpansion

open Finset MvPolynomial
open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The quadratic form `tᵀ W t / 2`. -/
def Qf (W : Fin N → Fin N → ℂ) : MvPolynomial (Fin N) ℂ :=
  ∑ a, ∑ b, C (W a b / 2) * (X a * X b)

/-- Total degree of an exponent vector. -/
def sz (n : Fin N → ℕ) : ℕ := ∑ a, n a

/-- The exponent vector as a finitely supported function. -/
def ex (n : Fin N → ℕ) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm n

/-- `∏ n_a !`. -/
def fct (n : Fin N → ℕ) : ℂ := ∏ a, ((n a).factorial : ℂ)

/-- The moment of order `n`. -/
def haf (W : Fin N → Fin N → ℂ) (n : Fin N → ℕ) : ℂ :=
  if sz n % 2 = 0 then
    fct n * (Qf W ^ (sz n / 2)).coeff (ex n) / ((sz n / 2).factorial : ℂ)
  else 0

/-- Unit exponent vector. -/
abbrev e1 (c : Fin N) : Fin N → ℕ := Pi.single c 1

lemma sz_add (n m : Fin N → ℕ) : sz (n + m) = sz n + sz m := by
  simp [sz, sum_add_distrib]

lemma sz_e1 (c : Fin N) : sz (e1 c) = 1 := by
  simp [sz, e1]

lemma sub_add_e1 {n : Fin N → ℕ} {d : Fin N} (h : n d ≠ 0) : n - e1 d + e1 d = n := by
  funext a
  by_cases ha : a = d
  · subst ha; simp [e1]; omega
  · simp [e1, Pi.single_eq_of_ne ha]

lemma sz_sub_e1 {n : Fin N → ℕ} {d : Fin N} (h : n d ≠ 0) : sz (n - e1 d) + 1 = sz n := by
  have := congrArg sz (sub_add_e1 h)
  rwa [sz_add, sz_e1] at this

lemma ex_add (n m : Fin N → ℕ) : ex (n + m) = ex n + ex m := by
  ext a; simp [ex]

lemma ex_e1 (c : Fin N) : ex (e1 c) = Finsupp.single c 1 := by
  ext a; simp [ex, e1, Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma fct_add_e1 (n : Fin N → ℕ) (c : Fin N) : fct (n + e1 c) = fct n * (n c + 1) := by
  unfold fct
  rw [← mul_prod_erase _ _ (mem_univ c), ← mul_prod_erase (univ : Finset (Fin N))
    (fun a => ((n a).factorial : ℂ)) (mem_univ c)]
  have h : ∏ a ∈ univ.erase c, (((n + e1 c) a).factorial : ℂ) =
      ∏ a ∈ univ.erase c, ((n a).factorial : ℂ) :=
    prod_congr rfl fun a ha => by simp [e1, Pi.single_eq_of_ne (ne_of_mem_erase ha)]
  rw [h]
  simp [e1, Nat.factorial_succ]
  ring

lemma fct_eq_sub {n : Fin N → ℕ} {d : Fin N} (h : n d ≠ 0) : fct n = fct (n - e1 d) * n d := by
  conv_lhs => rw [← sub_add_e1 h]
  rw [fct_add_e1]
  congr 1
  have : (n - e1 d) d + 1 = n d := by simp [e1]; omega
  exact_mod_cast this

lemma coeff_pderiv' (p : MvPolynomial (Fin N) ℂ) (i : Fin N) (m : Fin N →₀ ℕ) :
    (pderiv i p).coeff m = p.coeff (m + Finsupp.single i 1) * (m i + 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases hs : s = m + Finsupp.single i 1
    · subst hs
      rw [if_pos (by simp), if_pos rfl]
      simp
    · rw [if_neg hs]
      split_ifs with h
      · have h0 : s i = 0 := by
          by_contra h0
          apply hs
          rw [← h]
          ext x
          by_cases hx : x = i
          · subst hx; simp; omega
          · simp [Finsupp.single_eq_of_ne hx]
        simp [h0]
      · simp
  | add p q hp hq => simp [hp, hq, add_mul]

lemma coeff_X_mul_ex (p : MvPolynomial (Fin N) ℂ) (d : Fin N) (n : Fin N → ℕ) :
    (X d * p).coeff (ex n) = if n d = 0 then 0 else p.coeff (ex (n - e1 d)) := by
  split_ifs with h
  · rw [coeff_X_mul', if_neg (by simp [ex, h])]
  · conv_lhs => rw [← sub_add_e1 h]
    rw [ex_add, ex_e1, add_comm, coeff_X_mul]

lemma pderiv_Qf (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (c : Fin N) :
    pderiv c (Qf W) = ∑ d, C (W c d) * X d := by
  have h : ∀ a b : Fin N, pderiv c (C (W a b / 2) * (X a * X b)) =
      (if a = c then C (W a b / 2) * X b else 0) + (if b = c then C (W a b / 2) * X a else 0) := by
    intro a b
    rw [pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X]
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha, hb, Pi.single_apply] <;> ring
  unfold Qf
  simp only [map_sum, h, sum_add_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [hW d c, ← add_mul, ← map_add, add_halves]

lemma haf_zero (W : Fin N → Fin N → ℂ) : haf W 0 = 1 := by
  have : ex (0 : Fin N → ℕ) = 0 := by ext a; simp [ex]
  simp [haf, sz, fct, this]

/-- Wick's recursion (integration by parts). -/
lemma haf_wick (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (n : Fin N → ℕ) (c : Fin N) :
    haf W (n + e1 c) = ∑ d, W c d * n d * haf W (n - e1 d) := by
  have hs : sz (n + e1 c) = sz n + 1 := by rw [sz_add, sz_e1]
  by_cases hpar : (sz n + 1) % 2 = 0
  swap
  · rw [haf, hs, if_neg hpar]
    symm
    refine sum_eq_zero fun d _ => ?_
    by_cases hd : n d = 0
    · simp [hd]
    · have := sz_sub_e1 hd
      rw [haf, if_neg (by omega), mul_zero]
  · obtain ⟨r, hr⟩ : ∃ r, sz n + 1 = 2 * (r + 1) := ⟨(sz n - 1) / 2, by omega⟩
    have h2 : (sz n + 1) / 2 = r + 1 := by omega
    have key : (Qf W ^ (r + 1)).coeff (ex (n + e1 c)) * (n c + 1) =
        (r + 1) * ∑ d, W c d * (if n d = 0 then 0 else (Qf W ^ r).coeff (ex (n - e1 d))) := by
      have h1 := coeff_pderiv' (Qf W ^ (r + 1)) c (ex n)
      rw [ex_add, ex_e1]
      have h3 : ((ex n) c : ℂ) = (n c : ℂ) := by simp [ex]
      rw [h3] at h1
      rw [← h1, pderiv_pow, pderiv_Qf W hW, Nat.add_sub_cancel, mul_sum, mul_sum, coeff_sum]
      refine sum_congr rfl fun d _ => ?_
      have e : ((r + 1 : ℕ) : MvPolynomial (Fin N) ℂ) * Qf W ^ r * (C (W c d) * X d) =
          C (((r : ℂ) + 1) * W c d) * (X d * Qf W ^ r) := by
        rw [map_mul, map_add, map_natCast, map_one]
        push_cast
        ring
      rw [e, coeff_C_mul, coeff_X_mul_ex]
      ring
    rw [haf, hs, if_pos hpar, h2, fct_add_e1]
    have e2 : fct n * (n c + 1) * (Qf W ^ (r + 1)).coeff (ex (n + e1 c)) =
        fct n * ((Qf W ^ (r + 1)).coeff (ex (n + e1 c)) * (n c + 1)) := by ring
    rw [e2, key, mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : n d = 0
    · simp [hd]
    · have hsz := sz_sub_e1 hd
      have h4 : sz (n - e1 d) / 2 = r := by omega
      have h5 : sz (n - e1 d) % 2 = 0 := by omega
      rw [haf, if_pos h5, h4, if_neg hd, fct_eq_sub hd, Nat.factorial_succ]
      have : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast r.succ_ne_zero
      push_cast
      field_simp

/-- Induction along Wick's recursion. -/
lemma exv_induction {P : (Fin N → ℕ) → Prop}
    (h : ∀ n, (∀ m, sz m < sz n → P m) → P n) (n : Fin N → ℕ) : P n := by
  induction hk : sz n using Nat.strong_induction_on generalizing n with
  | _ k ih => exact h n fun m hm => ih _ (hk ▸ hm) m rfl

lemma exists_add_e1 {n : Fin N → ℕ} (h : n ≠ 0) : ∃ c m, n = m + e1 c ∧ sz m < sz n := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h
  exact ⟨c, n - e1 c, (sub_add_e1 hc).symm, by have := sz_sub_e1 hc; omega⟩

lemma sz_sub_lt {m : Fin N → ℕ} {d c : Fin N} (hd : m d ≠ 0) : sz (m - e1 d) < sz (m + e1 c) := by
  have := sz_sub_e1 hd
  rw [sz_add, sz_e1]; omega

/-- The restriction of an exponent vector. -/
def rst (T : Finset (Fin N)) (n : Fin N → ℕ) : Fin N → ℕ := fun a => if a ∈ T then n a else 0

lemma haf_congr (W W' : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a)
    (hW' : ∀ a b, W' a b = W' b a) (T : Finset (Fin N)) (h : ∀ a ∈ T, ∀ b ∈ T, W a b = W' a b)
    (n : Fin N → ℕ) (hn : ∀ a ∉ T, n a = 0) : haf W n = haf W' n := by
  induction n using exv_induction with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | h0
    · rw [haf_zero, haf_zero]
    · obtain ⟨c, m, rfl, _⟩ := exists_add_e1 h0
      have hc : c ∈ T := by
        by_contra hc
        have := hn c hc
        simp [e1] at this
      have hm : ∀ a ∉ T, m a = 0 := fun a ha => by
        have := hn a ha
        simp only [Pi.add_apply, Nat.add_eq_zero_iff] at this
        exact this.1
      rw [haf_wick W hW, haf_wick W' hW']
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : m d = 0
      · simp [hd]
      · have hdT : d ∈ T := by_contra fun hdT => hd (hm d hdT)
        rw [h c hc d hdT, ih _ (sz_sub_lt hd) fun a ha => by simp [hm a ha]]

/-- A block diagonal covariance gives independent blocks. -/
lemma haf_factor (W : Fin N → Fin N → ℂ) (hW : ∀ a b, W a b = W b a) (T : Finset (Fin N))
    (h : ∀ a b, ¬(a ∈ T ↔ b ∈ T) → W a b = 0) (n : Fin N → ℕ) :
    haf W n = haf W (rst T n) * haf W (rst Tᶜ n) := by
  induction n using exv_induction with
  | _ n ih =>
    by_cases hc : ∃ c ∉ T, n c ≠ 0
    · obtain ⟨c, hcT, hcn⟩ := hc
      obtain ⟨m, rfl⟩ : ∃ m, n = m + e1 c := ⟨n - e1 c, (sub_add_e1 hcn).symm⟩
      have r1 : rst T (m + e1 c) = rst T m := by
        funext a
        unfold rst
        split_ifs with ha
        · have : a ≠ c := fun e => hcT (e ▸ ha)
          simp [e1, Pi.single_eq_of_ne this]
        · rfl
      have r2 : rst Tᶜ (m + e1 c) = rst Tᶜ m + e1 c := by
        funext a
        by_cases ha : a = c
        · subst ha; simp [rst, hcT]
        · simp [rst, e1, Pi.single_eq_of_ne ha]
      rw [r1, r2, haf_wick W hW, haf_wick W hW, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      by_cases hdT : d ∈ T
      · rw [h c d (by simp [hcT, hdT])]; simp
      have hr : rst Tᶜ m d = m d := by simp [rst, hdT]
      rw [hr]
      by_cases hd : m d = 0
      · simp [hd]
      have r3 : rst T (m - e1 d) = rst T m := by
        funext a
        unfold rst
        split_ifs with ha
        · have : a ≠ d := fun e => hdT (e ▸ ha)
          simp [e1, Pi.single_eq_of_ne this]
        · rfl
      have r4 : rst Tᶜ (m - e1 d) = rst Tᶜ m - e1 d := by
        funext a
        by_cases ha : a = d
        · subst ha; simp [rst, hdT]
        · simp [rst, e1, Pi.single_eq_of_ne ha]
      rw [ih _ (sz_sub_lt hd), r3, r4]
      ring
    · push Not at hc
      have r1 : rst T n = n := by
        funext a
        unfold rst
        split_ifs with ha
        · rfl
        · exact (hc a ha).symm
      have r2 : rst Tᶜ n = 0 := by
        funext a
        unfold rst
        split_ifs with ha
        · exact hc a (mem_compl.1 ha)
        · rfl
      rw [r1, r2, haf_zero, mul_one]

end

end OneFactorizations.ClusterExpansion
