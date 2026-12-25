module

public import Marginals.Factor.Common

@[expose] public section

/-!
# Random balanced bipartitions

A sign vector `ε : Fin h → Bool` gives the rows `(i, ε i)` and the columns `(j, !ε j)`.
-/

namespace Marginals.Factor
open Finset Marginals.Full

variable {h : ℕ}

/-! ## Signs -/

def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- Sum of `d` with the signs `ε`. -/
def signSum (ε : Fin h → Bool) (d : Fin h → ℝ) : ℝ := ∑ j, sgn (ε j) * d j

theorem sum_exp_signSum (d : Fin h → ℝ) (t : ℝ) :
    ∑ ε : Fin h → Bool, Real.exp (t * signSum ε d) ≤ 2 ^ h * Real.exp (t ^ 2 * (∑ j, d j ^ 2) / 2) := by
  have h1 : ∀ ε : Fin h → Bool, Real.exp (t * signSum ε d) = ∏ j, Real.exp (t * (sgn (ε j) * d j)) := by
    intro ε; rw [signSum, mul_sum, Real.exp_sum]
  have h2 := Finset.prod_univ_sum (fun _ : Fin h => (univ : Finset Bool)) (fun j b => Real.exp (t * (sgn b * d j)))
  rw [Fintype.piFinset_univ] at h2
  simp only [h1, ← h2, Fintype.sum_bool]
  have h3 : ∀ j, Real.exp (t * (sgn true * d j)) + Real.exp (t * (sgn false * d j)) ≤ 2 * Real.exp (t ^ 2 * d j ^ 2 / 2) := by
    intro j
    have := Real.cosh_le_exp_half_sq (t * d j)
    rw [Real.cosh_eq] at this
    have e1 : t * (sgn true * d j) = -(t * d j) := by simp [sgn]
    have e2 : t * (sgn false * d j) = t * d j := by simp [sgn]
    have e3 : (t * d j) ^ 2 / 2 = t ^ 2 * d j ^ 2 / 2 := by ring
    rw [e1, e2]; rw [e3] at this; linarith
  calc _ ≤ ∏ j : Fin h, 2 * Real.exp (t ^ 2 * d j ^ 2 / 2) :=
        by gcongr with j _; exact h3 j
    _ = _ := by
        rw [prod_mul_distrib, ← Real.exp_sum]
        simp only [prod_const, card_univ, Fintype.card_fin, ← sum_div, ← mul_sum]

/-- Few sign vectors give a large sum. -/
theorem card_large_signSum (d : Fin h → ℝ) {V t a : ℝ} (ht : 0 ≤ t) (hV : ∑ j, d j ^ 2 ≤ V) :
    ((univ.filter fun ε : Fin h → Bool => a < |signSum ε d|).card : ℝ) ≤
      2 * 2 ^ h * Real.exp (-(t * a) + t ^ 2 * V / 2) := by
  have h1 := sum_exp_signSum d t
  have h2 := sum_exp_signSum d (-t)
  have h3 : ∑ ε : Fin h → Bool, (Real.exp (t * signSum ε d) + Real.exp (-t * signSum ε d)) ≤
      2 * 2 ^ h * Real.exp (t ^ 2 * V / 2) := by
    have h4 : Real.exp (t ^ 2 * (∑ j, d j ^ 2) / 2) ≤ Real.exp (t ^ 2 * V / 2) := by gcongr
    have h5 : (0 : ℝ) < 2 ^ h := by positivity
    rw [sum_add_distrib]
    rw [neg_sq] at h2
    nlinarith
  have h6 : ((univ.filter fun ε : Fin h → Bool => a < |signSum ε d|).card : ℝ) * Real.exp (t * a) ≤
      ∑ ε : Fin h → Bool, (Real.exp (t * signSum ε d) + Real.exp (-t * signSum ε d)) := by
    rw [card_filter]; push_cast; rw [sum_mul]
    refine sum_le_sum fun ε _ => ?_
    split_ifs with hε
    · rw [one_mul]
      rcases le_total 0 (signSum ε d) with h0 | h0
      · rw [abs_of_nonneg h0] at hε
        have : Real.exp (t * a) ≤ Real.exp (t * signSum ε d) := by gcongr
        have := Real.exp_pos (-t * signSum ε d)
        linarith
      · rw [abs_of_nonpos h0] at hε
        have : Real.exp (t * a) ≤ Real.exp (-t * signSum ε d) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith
        have := Real.exp_pos (t * signSum ε d)
        linarith
    · rw [zero_mul]; positivity
  have h7 : Real.exp (-(t * a) + t ^ 2 * V / 2) * Real.exp (t * a) = Real.exp (t ^ 2 * V / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (t * a))
  calc _ ≤ _ := h6
    _ ≤ _ := h3
    _ = _ := by rw [mul_assoc (2 * 2 ^ h), h7]

/-- `x` and `u` are on different sides of the bipartition `ε`. -/
def Sep (ε : Fin h → Bool) (x u : Vtx h) : Prop := (x.2 = ε x.1) ≠ (u.2 = ε u.1)

instance (ε : Fin h → Bool) (x u : Vtx h) : Decidable (Sep ε x u) := by unfold Sep; infer_instance

/-- Two vertices which are neither equal nor twins are separated by exactly half of the sign vectors. -/
theorem card_sep {x u : Vtx h} (hx : x.1 ≠ u.1) :
    2 * (univ.filter fun ε : Fin h → Bool => Sep ε x u).card = 2 ^ h := by
  let F : (Fin h → Bool) → (Fin h → Bool) := fun ε => Function.update ε x.1 (!ε x.1)
  have hF : Function.Involutive F := by
    intro ε; ext i
    by_cases hi : i = x.1
    · subst hi; simp [F]
    · simp [F, hi]
  have hS : ∀ ε, Sep (F ε) x u ↔ ¬ Sep ε x u := by
    intro ε
    have e1 : F ε x.1 = !ε x.1 := by simp [F]
    have e2 : F ε u.1 = ε u.1 := by simp [F, hx.symm]
    unfold Sep
    rw [e1, e2]
    cases x.2 <;> cases ε x.1 <;> cases u.2 <;> cases ε u.1 <;> simp
  have h1 : (univ.filter fun ε : Fin h → Bool => Sep ε x u).card =
      (univ.filter fun ε : Fin h → Bool => ¬ Sep ε x u).card := by
    refine card_bij (fun ε _ => F ε) (fun ε hε => ?_) (fun ε _ ε' _ e => hF.injective e) fun ε hε => ⟨F ε, ?_, hF ε⟩
    · simp only [mem_filter, mem_univ, true_and] at hε ⊢
      exact fun h' => (hS ε).1 h' hε
    · simp only [mem_filter, mem_univ, true_and] at hε ⊢
      exact (hS ε).2 hε
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin h → Bool))) (fun ε => Sep ε x u)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  omega

/-! ## The perfect matching of a permutation -/

/-- `(i, ε i) ↔ (π i, !ε (π i))`. -/
def matchFun (ε : Fin h → Bool) (π : Equiv.Perm (Fin h)) (x : Vtx h) : Vtx h :=
  if x.2 = ε x.1 then (π x.1, !ε (π x.1)) else (π.symm x.1, ε (π.symm x.1))

theorem matchFun_invol (ε : Fin h → Bool) (π : Equiv.Perm (Fin h)) : Function.Involutive (matchFun ε π) := by
  rintro ⟨i, s⟩
  by_cases hs : s = ε i
  · subst hs; simp [matchFun]
  · have : s = !ε i := by cases s <;> cases h' : ε i <;> simp_all
    subst this; simp [matchFun]

def matchPerm (ε : Fin h → Bool) (π : Equiv.Perm (Fin h)) : Equiv.Perm (Vtx h) := (matchFun_invol ε π).toPerm

theorem matchPerm_isMatching (ε : Fin h → Bool) (π : Equiv.Perm (Fin h)) : IsMatching (matchPerm ε π) := by
  intro x
  refine ⟨fun e => ?_, matchFun_invol ε π x⟩
  obtain ⟨i, s⟩ := x
  change matchFun ε π (i, s) = (i, s) at e
  by_cases hs : s = ε i
  · simp only [matchFun, hs, if_true, Prod.mk.injEq] at e
    rw [e.1] at e; simp at e
  · simp only [matchFun, hs, if_false, Prod.mk.injEq] at e
    rw [e.1] at e; exact hs e.2.symm

theorem matchPerm_row (ε : Fin h → Bool) (π : Equiv.Perm (Fin h)) (i : Fin h) :
    matchPerm ε π (i, ε i) = (π i, !ε (π i)) := by
  change matchFun ε π (i, ε i) = _; simp [matchFun]

theorem matchPerm_col (ε : Fin h → Bool) (π : Equiv.Perm (Fin h)) (j : Fin h) :
    matchPerm ε π (j, !ε j) = (π.symm j, ε (π.symm j)) := by
  change matchFun ε π (j, !ε j) = _; simp [matchFun]

end Marginals.Factor
