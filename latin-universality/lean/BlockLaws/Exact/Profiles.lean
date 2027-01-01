module

public import BlockLaws.Exact.Skeleton
public import BlockLaws.Model.Uncentre
public import Mathlib.Data.Fintype.Sigma

/-!
# Exact profiles, including classes of size zero

A profile whose entries sum to the order has a nonempty fiber. Thus the
uniform measure on that fiber is a law without any asymptotic size condition.
-/

@[expose] public section

namespace BlockLaws.Exact
open Finset Exposure
noncomputable section

variable {n i j k : ℕ} {s : Sizes i} {t : Sizes j} {u : Sizes k}

theorem exists_fit (hs : (∑ a, s a) = n) : ∃ X : Paint n i, Fits s X := by
  let e : Fin n ≃ (Σ c : Colour i, Fin (s c)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hs])
  refine ⟨fun x => (e x).1, ?_⟩
  unfold Fits
  funext a
  apply Nat.cast_injective (R := ℝ)
  rw [← Model.hit_count, e.sum_comp (fun b => hit b.1 a)]
  rw [Fintype.sum_sigma]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  simp only [hit, mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos (mem_univ _)]

theorem uniform_law (hs : (∑ a, s a) = n) : IsLaw (uniform n s) := by
  obtain ⟨X, hx⟩ := exists_fit hs
  have hc : 0 < (assignments n s).card :=
    card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  constructor
  · intro Y
    unfold uniform
    split <;> positivity
  · unfold uniform
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((assignments n s).card : ℝ) * (1 / (assignments n s).card) = 1
    rw [one_div, mul_inv_cancel₀ (by positivity)]

theorem prob_law (hn : 0 < n) (hs : (∑ a, s a) = n) : IsLaw (prob n s) := by
  refine ⟨fun _ => by unfold prob; positivity, ?_⟩
  simp only [prob, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hs]
  exact mul_inv_cancel₀ (by positivity)

/-- Identities on a fiber suffice inside the corresponding expectation. -/
theorem avg_uniform_congr {f g : Paint n i → ℝ}
    (h : ∀ X, Fits s X → f X = g X) :
    avg (uniform n s) f = avg (uniform n s) g := by
  refine sum_congr rfl fun X _ => ?_
  by_cases hx : Fits s X
  · rw [h X hx]
  · simp [uniform, hx]

theorem expect_congr {f g : Paint n i → Paint n j → Paint n k → ℝ}
    (h : ∀ X Y Z, Fits s X → Fits t Y → Fits u Z → f X Y Z = g X Y Z) :
    expect n s t u f = expect n s t u g := by
  refine avg_uniform_congr fun X hx => avg_uniform_congr fun Y hy =>
    avg_uniform_congr fun Z hz => ?_
  exact h X Y Z hx hy hz

theorem profile_sum (hn : 0 < n) {X : Paint n i} (hx : Fits s X) (f : Colour i → ℝ) :
    (∑ x, f (X x)) = (n : ℝ) * avg (prob n s) f := by
  calc
    _ = ∑ x, ∑ a, hit (X x) a * f a := by simp [hit, ite_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← Finset.sum_mul, Model.hit_sum hn hx]
      rw [avg, Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _

end
end BlockLaws.Exact
