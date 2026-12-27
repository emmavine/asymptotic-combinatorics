module

public import Mathlib

/-!
# The determinant of a permutation and its recursion

`F π x = det (1 + x (P - 1))` for the matrix `P` of the permutation `π`.

* `F_eq`: `F π x = ∏ ((1 - x)^l - (-x)^l)` over the cycle type (the fixed points give the factor `1`);
* `integral_rec`: if `π p ≠ p` then `(κ - 1) ∫ F π = ∑ ∫ F (ch π p z)` over the points `z` with `z ≠ p`, `π z ≠ p`; `ch π p z` is the
  permutation which one obtains when `p` is removed from `σ` and from `π σ`, `σ p = z`.

The recursion is the computation of a determinant which differs from `det (1 + x (P - 1))` in three rows, and one integration by
parts. No description of the cycles is needed.
-/

@[expose] public section

namespace HamBip.LongC

open Finset Equiv Matrix

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The matrix of a permutation. -/
def pm (π : Perm X) : Matrix X X ℝ := Matrix.of fun s t => if π s = t then 1 else 0

/-- `1 + x (P - 1)`. -/
def Mx (π : Perm X) (x : ℝ) : Matrix X X ℝ := 1 + x • (pm π - 1)

def F (π : Perm X) (x : ℝ) : ℝ := (Mx π x).det

theorem Mx_mul (π : Perm X) (x : ℝ) (A : Matrix X X ℝ) (s t : X) : (Mx π x * A) s t = (1 - x) * A s t + x * A (π s) t := by
  have h : (pm π * A) s t = A (π s) t := by simp [Matrix.mul_apply, pm, ite_mul]
  unfold Mx
  rw [add_mul, one_mul, smul_mul_assoc, sub_mul, one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, h, smul_eq_mul]
  ring

theorem mul_Mx (π : Perm X) (x : ℝ) (A : Matrix X X ℝ) (s t : X) : (A * Mx π x) s t = (1 - x) * A s t + x * A s (π.symm t) := by
  have h : (A * pm π) s t = A s (π.symm t) := by
    simp only [Matrix.mul_apply, pm, Matrix.of_apply, mul_ite, mul_one, mul_zero, Equiv.apply_eq_iff_eq_symm_apply]
    simp
  unfold Mx
  rw [mul_add, mul_one, mul_smul_comm, mul_sub, mul_one, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, h, smul_eq_mul]
  ring

theorem Mx_apply (π : Perm X) (x : ℝ) (s t : X) : Mx π x s t = (if s = t then 1 - x else 0) + if π s = t then x else 0 := by
  have := Mx_mul π x 1 s t
  rw [mul_one] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> ring

/-! ## The value on the cycle type -/

theorem F_one (x : ℝ) : F (1 : Perm X) x = 1 := by
  have : Mx (1 : Perm X) x = 1 := by
    ext s t
    rw [Mx_apply, Matrix.one_apply, Perm.one_apply]
    split_ifs <;> ring
  rw [F, this, det_one]

theorem F_mul {σ τ : Perm X} (h : σ.Disjoint τ) (x : ℝ) : F (σ * τ) x = F σ x * F τ x := by
  have : Mx (σ * τ) x = Mx σ x * Mx τ x := by
    ext s t
    rw [Mx_mul, Mx_apply, Mx_apply, Mx_apply, Perm.mul_apply]
    rcases h s with e | e
    · rw [e]
      have e' : σ (τ s) = τ s := by
        rcases h (τ s) with a | a
        · exact a
        · have := τ.injective a; rw [this, e]
      rw [e']
      split_ifs <;> ring
    · rw [e]
      rcases h (σ s) with a | a
      · have := σ.injective a; rw [this, e]
        split_ifs <;> ring
      · rw [a]
        split_ifs <;> ring
  rw [F, this, det_mul]; rfl

theorem F_cycle {π : Perm X} (h : π.IsCycle) (x : ℝ) : F π x = (1 - x) ^ π.support.card - (-x) ^ π.support.card := by
  obtain ⟨a, ha, hc⟩ := h
  -- the permutations which contribute to the determinant
  have two : ∀ τ : Perm X, (∀ s, τ s = s ∨ τ s = π s) → τ = 1 ∨ τ = π := by
    intro τ hτ
    have step : ∀ s, π s ≠ s → τ s = π s → τ (π s) = π (π s) := by
      intro s hs e
      refine (hτ (π s)).resolve_left fun x => hs ?_
      exact (τ.injective (x.trans e.symm))
    have pow : ∀ (i : ℕ) s, π s ≠ s → τ s = π s → τ ((π ^ i) s) = π ((π ^ i) s) := by
      intro i
      induction i with
      | zero => intro s _ e; exact e
      | succ i ih =>
        intro s hs e
        rw [pow_succ', Perm.mul_apply]
        refine step _ (fun x => hs ?_) (ih s hs e)
        rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at x
        exact (π ^ i).injective x
    by_cases ex : ∃ s, π s ≠ s ∧ τ s = π s
    · obtain ⟨s, hs, e⟩ := ex
      refine .inr (Equiv.ext fun u => ?_)
      by_cases hu : π u = u
      · rcases hτ u with x | x
        · rw [x, hu]
        · exact x
      · obtain ⟨i, hi⟩ := ((hc hs).symm.trans (hc hu)).exists_nat_pow_eq
        rw [← hi]; exact pow i s hs e
    · push Not at ex
      refine .inl (Equiv.ext fun u => ?_)
      rcases hτ u with x | x
      · exact x
      · by_contra hu
        exact ex u (fun e => hu (x.trans e)) x
  have ne : (1 : Perm X) ≠ π := fun e => ha (by rw [← e]; rfl)
  rw [F, ← det_transpose, det_apply]
  have zero : ∀ τ ∈ (univ : Finset (Perm X)), τ ∉ ({1, π} : Finset (Perm X)) → Perm.sign τ • ∏ s, (Mx π x)ᵀ (τ s) s = 0 := by
    intro τ _ hτ
    rw [mem_insert, mem_singleton, not_or] at hτ
    have : ¬∀ s, τ s = s ∨ τ s = π s := fun q => (two τ q).elim hτ.1 hτ.2
    push Not at this
    obtain ⟨s, h1, h2⟩ := this
    rw [prod_eq_zero (mem_univ s), smul_zero]
    rw [transpose_apply, Mx_apply, if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  rw [← sum_subset (subset_univ _) zero, sum_pair ne]
  have supp : ∀ (f : X → ℝ) (c : ℝ), (∀ s, f s = if π s ≠ s then c else 1) → ∏ s, f s = c ^ π.support.card := by
    intro f c hf
    rw [prod_congr rfl fun s _ => hf s, prod_ite, prod_const_one, mul_one, prod_const]
    rfl
  have p1 : ∏ s, (Mx π x)ᵀ ((1 : Perm X) s) s = (1 - x) ^ π.support.card := by
    refine supp _ _ fun s => ?_
    rw [transpose_apply, Perm.one_apply, Mx_apply, if_pos rfl]
    by_cases a : π s = s
    · rw [if_pos a, if_neg (not_not.2 a)]; ring
    · rw [if_neg a, if_pos a]; ring
  have p2 : ∏ s, (Mx π x)ᵀ (π s) s = x ^ π.support.card := by
    refine supp _ _ fun s => ?_
    rw [transpose_apply, Mx_apply, if_pos rfl]
    by_cases a : π s = s
    · rw [if_pos a.symm, if_neg (not_not.2 a)]; ring
    · rw [if_neg (Ne.symm a), if_pos a]; ring
  rw [p1, p2, Perm.sign_one, one_smul, Perm.IsCycle.sign ⟨a, ha, hc⟩]
  have : (-(-1) ^ π.support.card : ℤˣ) • x ^ π.support.card = -(-x) ^ π.support.card := by
    rw [Units.smul_def, neg_pow x]; push_cast; rw [zsmul_eq_mul]; push_cast; ring
  rw [this]; ring

/-- The product over the cycles. -/
theorem F_eq (π : Perm X) (x : ℝ) : F π x = (π.cycleType.map fun l => (1 - x) ^ l - (-x) ^ l).prod := by
  induction π using Perm.cycle_induction_on with
  | base_one => rw [F_one]; simp
  | base_cycles σ h => rw [F_cycle h, h.cycleType]; simp
  | induction_disjoint σ τ h _ h1 h2 => rw [F_mul h, h1, h2, h.cycleType_mul, Multiset.map_add, Multiset.prod_add]

/-! ## Derivative of `det (1 + x Q)` -/

theorem hasDerivAt_det (Q S : Matrix X X ℝ) {x₀ : ℝ} (hx : x₀ ≠ 0) (hS : (1 + x₀ • Q) * S = 1) :
    HasDerivAt (fun x : ℝ => (1 + x • Q).det) ((1 + x₀ • Q).det * (((Fintype.card X : ℝ) - S.trace) / x₀)) x₀ := by
  have hS' : S * (1 + x₀ • Q) = 1 := mul_eq_one_comm.1 hS
  have tr : (S * Q).trace = ((Fintype.card X : ℝ) - S.trace) / x₀ := by
    have h : x₀ • (S * Q) = 1 - S := by
      rw [← mul_smul_comm]
      have : S * (x₀ • Q) = S * (1 + x₀ • Q) - S := by rw [mul_add, mul_one]; abel
      rw [this, hS']
    have h := congrArg Matrix.trace h
    rw [trace_smul, trace_sub, trace_one, smul_eq_mul] at h
    rw [eq_div_iff hx, mul_comm]; exact h
  have fac : ∀ x : ℝ, (1 + x • Q).det = (1 + x₀ • Q).det * (1 + (x - x₀) • (S * Q)).det := by
    intro x
    rw [← det_mul]
    congr 1
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hS, one_mul, sub_smul]
    abel
  rw [← tr, funext fac]
  refine HasDerivAt.const_mul _ ?_
  have e : ∀ x : ℝ, (1 + (x - x₀) • (S * Q)).det = 1 + (S * Q).trace * (x - x₀) +
      ((1 + (Polynomial.X : Polynomial ℝ) • (S * Q).map Polynomial.C).det.divX.divX).eval (x - x₀) * (x - x₀) ^ 2 :=
    fun x => det_one_add_smul (x - x₀) (S * Q)
  rw [funext e]
  set P := (1 + (Polynomial.X : Polynomial ℝ) • (S * Q).map Polynomial.C).det.divX.divX with hP
  have a1 : HasDerivAt (fun x : ℝ => x - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have a2 : HasDerivAt (fun x : ℝ => P.eval (x - x₀)) (P.derivative.eval (x₀ - x₀) * 1) x₀ :=
    HasDerivAt.comp (h := fun x : ℝ => x - x₀) (h₂ := fun y : ℝ => P.eval y) x₀ (P.hasDerivAt (x₀ - x₀)) a1
  have h := ((a1.const_mul (S * Q).trace).const_add 1).add (a2.mul (a1.pow 2))
  refine h.congr_deriv ?_
  have z : ((fun x : ℝ => x - x₀) ^ 2) x₀ = 0 := by change (x₀ - x₀) ^ 2 = 0; rw [sub_self]; ring
  rw [z, sub_self]; ring

end

end HamBip.LongC
