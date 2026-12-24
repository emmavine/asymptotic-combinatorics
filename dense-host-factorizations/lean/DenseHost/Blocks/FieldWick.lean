module

public import DenseHost.Blocks.PermMain

@[expose] public section

/-!
# `FieldNear`, part 1: Wick moments for an arbitrary symmetric covariance as integrals over independent Gaussians
-/

namespace DenseHost.Blocks

open Finset Filter MeasureTheory Matrix MvPolynomial OneFactorizations OneFactorizations.ClusterExpansion OneFactorizations.GaussEstimate
open scoped Classical

noncomputable section

variable {M : ℕ} {I : Type} [Fintype I]

/-- The Wick functional of covariance `W`. -/
def Lw (W : Fin M → Fin M → ℂ) : MvPolynomial (Fin M) ℂ →ₗ[ℂ] ℂ :=
  (basisMonomials (Fin M) ℂ).constr ℂ fun n => haf W n

lemma Lw_monomial (W : Fin M → Fin M → ℂ) (n : Fin M →₀ ℕ) (a : ℂ) :
    Lw W (monomial n a) = a * haf W n := by
  have h : Lw W (monomial n 1) = haf W n := by
    have := (basisMonomials (Fin M) ℂ).constr_basis ℂ (fun n => haf W n) n
    simpa [Lw] using this
  rw [show monomial n a = a • monomial n (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, h, smul_eq_mul]

lemma Lw_one (W : Fin M → Fin M → ℂ) : Lw W 1 = 1 := by
  rw [show (1 : MvPolynomial (Fin M) ℂ) = monomial 0 1 from rfl, Lw_monomial, one_mul]
  exact haf_zero W

/-- Integration by parts. -/
lemma Lw_X_mul (W : Fin M → Fin M → ℂ) (hW : ∀ a b, W a b = W b a) (c : Fin M)
    (F : MvPolynomial (Fin M) ℂ) : Lw W (X c * F) = ∑ d, W c d * Lw W (pderiv d F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [show X c * monomial n a = monomial (n + Finsupp.single c 1) a by
      rw [X, monomial_mul, one_mul, add_comm], Lw_monomial]
    have e : ((n + Finsupp.single c 1 : Fin M →₀ ℕ) : Fin M → ℕ) = (n : Fin M → ℕ) + e1 c := by
      rw [Finsupp.coe_add, Finsupp.single_eq_pi_single]
    rw [e, haf_wick W hW, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [pderiv_monomial, Lw_monomial]
    have e2 : ((n - Finsupp.single d 1 : Fin M →₀ ℕ) : Fin M → ℕ) = (n : Fin M → ℕ) - e1 d := by
      rw [Finsupp.coe_tsub, Finsupp.single_eq_pi_single]
    rw [e2]; ring
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [map_add, map_add, mul_add]

/-- The linear substitution `x = B g`. -/
def sub (B : Fin M → Fin M → ℂ) : MvPolynomial (Fin M) ℂ →ₐ[ℂ] MvPolynomial (Fin M) ℂ :=
  aeval fun c => ∑ r, C (B c r) * X r

lemma pderiv_sub (B : Fin M → Fin M → ℂ) (r : Fin M) (F : MvPolynomial (Fin M) ℂ) :
    pderiv r (sub B F) = ∑ d, C (B d r) * sub B (pderiv d F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have h : sub B (C a) = C a := (sub B).commutes a
    rw [h, pderiv_C, sum_eq_zero]
    intro d _
    rw [pderiv_C, map_zero, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by rw [map_add, map_add, mul_add]
  | mul_X p n ih =>
    have hX : sub B (X n) = ∑ s, C (B n s) * X s := aeval_X _ _
    have dX : pderiv r (sub B (X n)) = C (B n r) := by
      rw [hX, map_sum, sum_eq_single r]
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
      · intro s _ hs
        rw [pderiv_C_mul, pderiv_X_of_ne hs, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    have rhs : ∀ d, C (B d r) * sub B (pderiv d (p * X n)) =
        C (B d r) * sub B (pderiv d p) * sub B (X n) + C (B d r) * (sub B p * sub B (pderiv d (X n))) := by
      intro d
      rw [pderiv_mul, map_add, map_mul, map_mul]; ring
    rw [map_mul, pderiv_mul, ih, dX, sum_congr rfl fun d _ => rhs d, sum_add_distrib, sum_mul]
    congr 1
    rw [sum_eq_single n]
    · rw [pderiv_X_self, map_one, mul_one, mul_comm]
    · intro d _ hd
      rw [pderiv_X_of_ne (Ne.symm hd), map_zero, mul_zero, mul_zero]
    · exact fun h => absurd (mem_univ _) h

/-- The identity covariance. -/
def Id : Fin M → Fin M → ℂ := fun a b => if a = b then 1 else 0

/-- A Wick moment of covariance `B Bᵀ` is a moment of independent standard variables. -/
lemma Lw_sub (W B : Fin M → Fin M → ℂ) (hW : ∀ c d, W c d = ∑ r, B c r * B d r)
    (F : MvPolynomial (Fin M) ℂ) : Lw W F = Lw Id (sub B F) := by
  have Ws : ∀ a b, W a b = W b a := fun a b => by
    rw [hW, hW]; exact sum_congr rfl fun r _ => mul_comm _ _
  have Is : ∀ a b : Fin M, Id a b = Id b a := fun a b => by simp only [Id, eq_comm]
  suffices h : ∀ (m : ℕ) (n : Fin M →₀ ℕ), n.sum (fun _ e => e) = m →
      Lw W (monomial n 1) = Lw Id (sub B (monomial n 1)) by
    induction F using MvPolynomial.induction_on' with
    | monomial n a =>
      have e : monomial n a = a • monomial n (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, map_smul, h _ n rfl]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      rw [show (monomial (0 : Fin M →₀ ℕ)) (1 : ℂ) = 1 from rfl, map_one (sub B), Lw_one, Lw_one]
    obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 h0
    rw [Finsupp.zero_apply] at hc
    set n' := n - Finsupp.single c 1 with hn'
    have en : n = n' + Finsupp.single c 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hc))).symm
    have sm : ∀ a b : Fin M →₀ ℕ, (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) :=
      fun a b => Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl
    have sn : n'.sum (fun _ e => e) + 1 = m := by
      rw [← hn, en, sm, Finsupp.sum_single_index rfl]
    have emono : monomial n (1 : ℂ) = X c * monomial n' 1 := by
      rw [X, monomial_mul, one_mul, add_comm, ← en]
    have low : ∀ d, Lw W (pderiv d (monomial n' 1)) = Lw Id (sub B (pderiv d (monomial n' 1))) := by
      intro d
      rw [pderiv_monomial, one_mul]
      by_cases hd : n' d = 0
      · rw [hd, Nat.cast_zero, monomial_zero, map_zero, map_zero, map_zero]
      have e : (monomial (n' - Finsupp.single d 1)) ((n' d : ℕ) : ℂ) =
          ((n' d : ℕ) : ℂ) • monomial (n' - Finsupp.single d 1) 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      have en' : n' = (n' - Finsupp.single d 1) + Finsupp.single d 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hd))).symm
      have s2 : (n' - Finsupp.single d 1).sum (fun _ e => e) < m := by
        have := congrArg (fun a : Fin M →₀ ℕ => a.sum (fun _ e => e)) en'
        simp only [sm, Finsupp.sum_single_index] at this
        omega
      rw [e, map_smul, map_smul, map_smul, ih _ s2 _ rfl]
    rw [emono, Lw_X_mul W Ws, map_mul]
    have hX : sub B (X c) = ∑ r, C (B c r) * X r := aeval_X _ _
    rw [hX, sum_mul, map_sum]
    have h1 : ∀ r, Lw Id (C (B c r) * X r * sub B (monomial n' 1)) =
        B c r * ∑ d, B d r * Lw Id (sub B (pderiv d (monomial n' 1))) := by
      intro r
      rw [mul_assoc, C_mul', map_smul, smul_eq_mul, Lw_X_mul Id Is]
      congr 1
      rw [sum_eq_single r]
      · rw [show Id r r = (1 : ℂ) from if_pos rfl, one_mul, pderiv_sub, map_sum]
        exact sum_congr rfl fun d _ => by rw [C_mul', map_smul, smul_eq_mul]
      · intro s _ hs
        rw [show Id r s = (0 : ℂ) from if_neg (Ne.symm hs), zero_mul]
      · exact fun h => absurd (mem_univ _) h
    rw [sum_congr rfl fun r _ => h1 r]
    simp only [mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [hW, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [low]; ring

/-! ## Independent standard variables -/

lemma haf_Id (n : Fin M → ℕ) : haf (Id (M := M)) n = ∏ a, ((GaussEstimate.mom (n a) : ℝ) : ℂ) := by
  have Is : ∀ a b : Fin M, Id a b = Id b a := fun a b => by simp only [Id, eq_comm]
  suffices h : ∀ (m : ℕ) (n : Fin M → ℕ), ∑ a, n a = m →
      haf (Id (M := M)) n = ∏ a, ((GaussEstimate.mom (n a) : ℝ) : ℂ) from h _ n rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      rw [haf_zero, prod_eq_one]
      intro a _
      simp [GaussEstimate.mom]
    obtain ⟨c, hc⟩ := Function.ne_iff.1 h0
    rw [Pi.zero_apply] at hc
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + e1 c := by
      refine ⟨n - e1 c, funext fun d => ?_⟩
      rw [Pi.add_apply, Pi.sub_apply]
      by_cases hd : d = c
      · subst hd; rw [e1, Pi.single_eq_same]; omega
      · rw [e1, Pi.single_eq_of_ne hd]; omega
    have s1 : ∀ d, ∑ a, (e1 (N := M) d) a = 1 := fun d => by
      rw [e1, sum_pi_single']; simp
    have sn : ∑ a, n' a + 1 = m := by
      rw [← hn]; simp only [Pi.add_apply, sum_add_distrib, s1]
    rw [haf_wick Id Is, sum_eq_single c]
    rotate_left
    · intro d _ hd
      rw [show Id c d = (0 : ℂ) from if_neg (Ne.symm hd), zero_mul, zero_mul]
    · exact fun h => absurd (mem_univ _) h
    rw [show Id c c = (1 : ℂ) from if_pos rfl, one_mul]
    by_cases hc0 : n' c = 0
    · rw [hc0, Nat.cast_zero, zero_mul]
      symm
      refine prod_eq_zero (mem_univ c) ?_
      rw [Pi.add_apply, hc0, e1, Pi.single_eq_same]
      simp [GaussEstimate.mom]
    have en : n' = (n' - e1 c) + e1 c := by
      funext d
      rw [Pi.add_apply, Pi.sub_apply]
      by_cases hd : d = c
      · subst hd; rw [e1, Pi.single_eq_same]; omega
      · rw [e1, Pi.single_eq_of_ne hd]; omega
    have s2 : ∑ a, (n' - e1 c) a < m := by
      have := congrArg (fun a : Fin M → ℕ => ∑ d, a d) en
      simp only [Pi.add_apply, sum_add_distrib, s1] at this
      omega
    rw [ih _ s2 _ rfl, ← mul_prod_erase _ _ (mem_univ c), ← mul_prod_erase _ _ (mem_univ c), ← mul_assoc]
    congr 1
    swap
    · refine prod_congr rfl fun d hd => ?_
      have hd' := (mem_erase.1 hd).1
      rw [Pi.sub_apply, Pi.add_apply, e1, Pi.single_eq_of_ne hd', Nat.sub_zero, add_zero]
    obtain ⟨j, hj⟩ : ∃ j, n' c = j + 1 := ⟨n' c - 1, by omega⟩
    have rec_ : GaussEstimate.mom (j + 2) = ((j : ℝ) + 1) * GaussEstimate.mom j := by
      unfold GaussEstimate.mom
      have : Even (j + 2) ↔ Even j := by simp [Nat.even_add]
      simp only [this]
      split_ifs with h
      · have h2 : (j + 2 - 1).doubleFactorial = (j + 1) * (j - 1).doubleFactorial := by
          rcases j with _ | i
          · rfl
          · rw [show i + 1 + 2 - 1 = i + 2 by omega, show i + 1 - 1 = i by omega, Nat.doubleFactorial_add_two]
        rw [h2]; push_cast; ring
      · rw [mul_zero]
    rw [Pi.add_apply, Pi.sub_apply, e1, Pi.single_eq_same, hj, Nat.add_sub_cancel, rec_]
    push_cast; ring

/-- The standard Gaussian integral over `I → ℝ`. -/
def gint (f : (I → ℝ) → ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi)) ^ Fintype.card I : ℝ)⁻¹ • ∫ g : I → ℝ, (∏ i, Real.exp (-(1 / 2) * g i ^ 2)) • f g

lemma integrable_gmono (n : I → ℕ) :
    Integrable fun g : I → ℝ => ∏ i, Real.exp (-(1 / 2) * g i ^ 2) * g i ^ n i := by
  refine Integrable.fintype_prod (f := fun i (t : ℝ) => Real.exp (-(1 / 2) * t ^ 2) * t ^ n i) fun i => ?_
  exact (integrable_pow_gauss (n i)).congr (Eventually.of_forall fun t => mul_comm _ _)

end

end DenseHost.Blocks
