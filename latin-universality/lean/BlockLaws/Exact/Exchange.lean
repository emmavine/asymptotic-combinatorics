module

public import BlockLaws.Exact.Profiles
public import BlockLaws.Exposure.Moments

/-!
# Exchangeability under the uniform law of a profile
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n i : ℕ} {s : Sizes i}

theorem reindex_count (σ : Equiv.Perm (Fin n)) (X : Paint n i) :
    countColour (X ∘ σ) = countColour X := by
  funext a
  apply Nat.cast_injective (R := ℝ)
  rw [← Model.hit_count, ← Model.hit_count]
  exact Equiv.sum_comp σ (fun x => hit (X x) a)

theorem reindex_weight (s : Sizes i) (σ : Equiv.Perm (Fin n)) (X : Paint n i) :
    uniform n s (X ∘ σ) = uniform n s X := by
  simp [uniform, Fits, reindex_count]

/-- Every permutation of the positions preserves the entire law. -/
theorem reindex (s : Sizes i) (σ : Equiv.Perm (Fin n)) (f : Paint n i → ℝ) :
    avg (uniform n s) (fun X => f (X ∘ σ)) = avg (uniform n s) f := by
  let e : Equiv.Perm (Paint n i) := {
    toFun := fun X => X ∘ σ
    invFun := fun X => X ∘ σ.symm
    left_inv := fun X => by funext a; simp
    right_inv := fun X => by funext a; simp
  }
  refine Eq.trans ?_ (Equiv.sum_comp e (fun X => uniform n s X * f X))
  refine sum_congr rfl fun X _ => ?_
  change uniform n s X * f (X ∘ σ) = uniform n s (X ∘ σ) * f (X ∘ σ)
  rw [reindex_weight]

/-- Every position has color law given by the profile divided by the order. -/
theorem one_site (hn : 0 < n) (hs : (∑ a, s a) = n) (x : Fin n) (f : Colour i → ℝ) :
    avg (uniform n s) (fun X => f (X x)) = avg (prob n s) f := by
  have he (y : Fin n) :
      avg (uniform n s) (fun X => f (X y)) = avg (uniform n s) (fun X => f (X x)) := by
    simpa only [Function.comp_apply, Equiv.swap_apply_left] using
      reindex s (Equiv.swap x y) (fun X => f (X x))
  apply mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0)
  calc
    _ = ∑ _y : Fin n, avg (uniform n s) (fun X => f (X x)) := by simp
    _ = ∑ y, avg (uniform n s) (fun X => f (X y)) :=
      sum_congr rfl fun y _ => (he y).symm
    _ = avg (uniform n s) (fun X => ∑ y, f (X y)) :=
      (avg_sum (uniform n s) univ (fun X y => f (X y))).symm
    _ = avg (uniform n s) (fun _ => (n : ℝ) * avg (prob n s) f) :=
      avg_uniform_congr fun _ hx => profile_sum hn hx f
    _ = _ := avg_const (uniform_law hs) _

/-- Two deviation coordinates measured at the same position. -/
theorem same_site (hn : 0 < n) (hs : (∑ a, s a) = n) (x : Fin n) (a b : Fin i) :
    avg (uniform n s) (fun X => dev (prob n s) (X x) a * dev (prob n s) (X x) b) =
    cov (prob n s) a b :=
  (one_site hn hs x (fun c => dev (prob n s) c a * dev (prob n s) c b)).trans
    (avg_dev_pair (prob_law hn hs) a b)

end
end BlockLaws.Exact
