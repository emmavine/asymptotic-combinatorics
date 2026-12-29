module

public import Mathlib

@[expose] public section

/-!
# The hypercube `Q_n`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Hypercube

open SimpleGraph

/-- The hypercube `Q_n`: two binary words are adjacent if they differ in exactly one bit. -/
def Q (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

instance (n : ℕ) : DecidableRel (Q n).Adj :=
  fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

lemma hammingDist_eq_sum {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  unfold hammingDist
  rw [Finset.card_filter]

lemma hammingDist_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      (if a ≠ b then 1 else 0) + hammingDist x y := by
  rw [hammingDist_eq_sum, hammingDist_eq_sum, Fin.sum_univ_succ]
  simp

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

/-- Adding a first bit. -/
def cb {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons b x

lemma Q_adj_cb {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    (Q (n + 1)).Adj (cb a x) (cb b y) ↔ (if a ≠ b then 1 else 0) + hammingDist x y = 1 := by
  change hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) = 1 ↔ _
  rw [hammingDist_cons]

end Hypercube

namespace ArcMarginals

open Finset SimpleGraph

variable {n : ℕ}

/-- The vertices of `Q_n`. -/
abbrev V (n : ℕ) := Fin n → Bool

/-- The hypercube `Q_n`. -/
abbrev Q (n : ℕ) : SimpleGraph (V n) := Hypercube.Q n

/-- `flip j v`: the bit `j` of `v` is flipped. -/
def flip (j : Fin n) (v : V n) : V n := Function.update v j (!v j)

@[simp] lemma flip_flip (j : Fin n) (v : V n) : flip j (flip j v) = v := by
  unfold flip
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flip_apply_self (j : Fin n) (v : V n) : flip j v j = !v j := by
  simp [flip]

lemma flip_apply_ne {j i : Fin n} (h : i ≠ j) (v : V n) : flip j v i = v i := by
  simp [flip, Function.update_of_ne h]

lemma adj_iff_flip {v w : V n} : (Q n).Adj v w ↔ ∃ j, w = flip j v :=
  Hypercube.Q_adj_iff v w

end ArcMarginals
