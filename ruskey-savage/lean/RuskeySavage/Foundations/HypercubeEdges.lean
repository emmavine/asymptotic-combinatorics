module

public import RuskeySavage.Foundations.Hypercube

@[expose] public section

/-!
# Edges of the hypercube
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gray3

open Equiv SimpleGraph

lemma hammingDist_eq_sum {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  unfold hammingDist
  rw [Finset.card_filter]

lemma hammingDist_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      (if a ≠ b then 1 else 0) + hammingDist x y := by
  rw [hammingDist_eq_sum, hammingDist_eq_sum, Fin.sum_univ_succ]
  simp

/-- The neighbors of `x` are obtained by flipping one bit. -/
lemma Q_adj_iff {n : ℕ} (x y : Fin n → Bool) :
    (Q n).Adj x y ↔ ∃ i, y = Function.update x i (!x i) := by
  change hammingDist x y = 1 ↔ _
  unfold hammingDist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j => ?_⟩
    have hj := congrArg (j ∈ ·) hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      eq_iff_iff] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have := hj.2 rfl
      cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [Function.update_of_ne hji]
      by_contra hne
      exact hji (hj.1 (Ne.symm hne))
  · rintro ⟨i, rfl⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hji]

/-- The word `x` preceded by the bit `b`. -/
def cb {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b x

lemma Q_adj_cb {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    (Q (n + 1)).Adj (cb a x) (cb b y) ↔ (if a ≠ b then 1 else 0) + hammingDist x y = 1 := by
  change hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) = 1 ↔ _
  rw [hammingDist_cons]

end Gray3
