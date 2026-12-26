module

public import Intercalates.Defs

@[expose] public section

/-!
# Exact tests of the definitions for `n = 2, 3, 4`

* `n = 2`: 2 squares, each with one intercalate; `n = 3`: 12 squares, no intercalate;
* `n = 4`: 576 squares, 144 with 12 intercalates (the group `(Z/2)²`) and 432 with 4; mean 6, variance 12.
-/

namespace Intercalates

open Finset Equiv

variable {n : ℕ}

/-- Two rows which agree nowhere. -/
def Far (σ τ : Perm (Fin n)) : Prop := ∀ c, σ c ≠ τ c

instance : DecidableRel (Far (n := n)) := fun σ τ => by unfold Far; infer_instance

theorem mem_latinSquares {F : Fin n → Perm (Fin n)} : F ∈ latinSquares n ↔ ∀ i j, i ≠ j → Far (F i) (F j) := by
  classical
  unfold latinSquares
  rw [mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h i j hij c e
    exact hij ((h c (F i c)).unique rfl e.symm)
  · intro h c s
    have inj : Function.Injective fun i => F i c := fun i j e => by
      by_contra q
      exact h i j q c e
    exact (Function.bijective_iff_existsUnique _).1 (Finite.injective_iff_bijective.1 inj) s

theorem numIntercalates_eq (F : Fin n → Perm (Fin n)) :
    numIntercalates F = ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), rowX (F p.1) (F p.2) := by
  unfold numIntercalates rowX
  rw [card_filter, ← univ_product_univ, sum_product, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with h
  · rw [card_filter]
    exact sum_congr rfl fun q _ => if_congr (by simp [h]) rfl rfl
  · exact sum_eq_zero fun q _ => if_neg fun q' => h q'.1

/-- Sum over tuples, one row at a time. -/
theorem sum_cons {α : Type*} [Fintype α] {k : ℕ} (f : (Fin (k + 1) → α) → ℕ) :
    ∑ F, f F = ∑ a, ∑ g : Fin k → α, f (Matrix.vecCons a g) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_zero {α : Type*} [Fintype α] (f : (Fin 0 → α) → ℕ) : ∑ F, f F = f ![] := by
  rw [Fintype.sum_unique]; congr 1

/-- Any sum over the Latin squares of order 4, computed row by row. -/
theorem sum_four (g : ℕ → ℕ) : ∑ F ∈ latinSquares 4, g (numIntercalates F) =
    ∑ a : Perm (Fin 4), ∑ b ∈ univ.filter (Far a), ∑ c ∈ univ.filter (fun c => Far a c ∧ Far b c),
      ∑ d ∈ univ.filter (fun d => Far a d ∧ Far b d ∧ Far c d),
        g (rowX a b + rowX a c + rowX a d + rowX b c + rowX b d + rowX c d) := by
  classical
  have e : latinSquares 4 = univ.filter fun F : Fin 4 → Perm (Fin 4) => Far (F 0) (F 1) ∧
      (Far (F 0) (F 2) ∧ Far (F 1) (F 2)) ∧ Far (F 0) (F 3) ∧ Far (F 1) (F 3) ∧ Far (F 2) (F 3) := by
    ext F
    rw [mem_latinSquares, mem_filter, and_iff_right (mem_univ _)]
    have sy : ∀ i j, Far (F i) (F j) → Far (F j) (F i) := fun i j h c q => h c q.symm
    constructor
    · intro h
      exact ⟨h 0 1 (by decide), ⟨h 0 2 (by decide), h 1 2 (by decide)⟩, h 0 3 (by decide), h 1 3 (by decide),
        h 2 3 (by decide)⟩
    · rintro ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | assumption | exact sy _ _ (by assumption)
  have x : ∀ F : Fin 4 → Perm (Fin 4), numIntercalates F = rowX (F 0) (F 1) + rowX (F 0) (F 2) + rowX (F 0) (F 3) +
      rowX (F 1) (F 2) + rowX (F 1) (F 3) + rowX (F 2) (F 3) := by
    intro F
    rw [numIntercalates_eq, show (univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} by decide]
    simp [sum_insert, add_assoc]
  rw [e, sum_filter, sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_cons, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_cons]
  split_ifs with hab
  · rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_cons]
    split_ifs with hc
    · rw [sum_filter]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_zero]
      refine (if_congr ?_ (by rw [x]; rfl) rfl)
      exact ⟨fun q => q.2.2, fun q => ⟨hab, hc, q⟩⟩
    · refine sum_eq_zero fun d _ => ?_
      rw [sum_zero]
      exact if_neg fun q => hc q.2.1
  · refine sum_eq_zero fun c _ => ?_
    rw [sum_cons]
    refine sum_eq_zero fun d _ => ?_
    rw [sum_zero]
    exact if_neg fun q => hab q.1

/-- Renaming the symbols: one may suppose that the first row is the identity. -/
theorem sum_four' (g : ℕ → ℕ) : ∑ F ∈ latinSquares 4, g (numIntercalates F) =
    24 * ∑ b ∈ univ.filter (Far (1 : Perm (Fin 4))), ∑ c ∈ univ.filter (fun c => Far 1 c ∧ Far b c),
      ∑ d ∈ univ.filter (fun d => Far 1 d ∧ Far b d ∧ Far c d),
        g (rowX 1 b + rowX 1 c + rowX 1 d + rowX b c + rowX b d + rowX c d) := by
  have far : ∀ a σ τ : Perm (Fin 4), Far (a * σ) (a * τ) ↔ Far σ τ := fun a σ τ => by simp [Far]
  have rx : ∀ a σ τ : Perm (Fin 4), rowX (a * σ) (a * τ) = rowX σ τ := fun a σ τ => by simp [rowX]
  rw [sum_four, show 24 = (univ : Finset (Perm (Fin 4))).card by rw [card_univ, Fintype.card_perm]; rfl, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun a _ => ?_
  have shift : ∀ φ : Perm (Fin 4) → ℕ, ∑ c, φ c = ∑ c, φ (a * c) := fun φ => (Equiv.sum_comp (Equiv.mulLeft a) φ).symm
  simp only [sum_filter]
  rw [shift]
  refine sum_congr rfl fun b _ => ?_
  rw [shift]
  conv_lhs => enter [2, 2, c, 2]; rw [shift]
  simp only [far, rx]
  have f1 : ∀ σ, Far a (a * σ) ↔ Far 1 σ := fun σ => by rw [← far a 1 σ, mul_one]
  have r1 : ∀ σ, rowX a (a * σ) = rowX 1 σ := fun σ => by rw [← rx a 1 σ, mul_one]
  simp only [f1, r1]

/-- 576 squares; `X = 12` for 144 of them and `X = 4` for the other 432. -/
theorem distribution_four : (latinSquares 4).card = 576 ∧
    ((latinSquares 4).filter fun F => numIntercalates F = 12).card = 144 ∧
    ((latinSquares 4).filter fun F => numIntercalates F = 4).card = 432 := by
  have h1 := sum_four' fun _ => 1
  have h2 := sum_four' fun x => if x = 12 then 1 else 0
  have h3 := sum_four' fun x => if x = 4 then 1 else 0
  rw [card_eq_sum_ones, card_filter, card_filter]
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> decide +kernel

theorem mean_four : mean 4 (fun F => (numIntercalates F : ℝ)) = 6 := by
  have h : ∑ F ∈ latinSquares 4, numIntercalates F = 3456 := (sum_four' fun x => x).trans (by decide +kernel)
  unfold mean
  rw [distribution_four.1, ← Nat.cast_sum, h]
  norm_num

theorem variance_four : mean 4 (fun F => ((numIntercalates F : ℝ) - 6) ^ 2) = 12 := by
  have h1 : ∑ F ∈ latinSquares 4, numIntercalates F = 3456 := (sum_four' fun x => x).trans (by decide +kernel)
  have h2 : ∑ F ∈ latinSquares 4, numIntercalates F ^ 2 = 27648 := (sum_four' fun x => x ^ 2).trans (by decide +kernel)
  have h1' : (∑ F ∈ latinSquares 4, (numIntercalates F : ℝ)) = 3456 := by exact_mod_cast h1
  have h2' : (∑ F ∈ latinSquares 4, (numIntercalates F : ℝ) ^ 2) = 27648 := by exact_mod_cast h2
  have e : ∀ F : Fin 4 → Perm (Fin 4), ((numIntercalates F : ℝ) - 6) ^ 2 =
      (numIntercalates F : ℝ) ^ 2 - 12 * numIntercalates F + 36 := fun F => by ring
  unfold mean
  simp only [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1', h2', sum_const, distribution_four.1]
  norm_num

/-- `n = 2`: 2 squares, one intercalate each. -/
theorem distribution_two : (latinSquares 2).card = 2 ∧ ∀ F ∈ latinSquares 2, numIntercalates F = 1 := by
  have e : latinSquares 2 = univ.filter fun F : Fin 2 → Perm (Fin 2) => ∀ i j, i ≠ j → Far (F i) (F j) := by
    ext F; rw [mem_latinSquares, mem_filter, and_iff_right (mem_univ _)]
  rw [e]
  constructor <;> decide +kernel

/-- `n = 3`: 12 squares, no intercalate. -/
theorem distribution_three : (latinSquares 3).card = 12 ∧ ∀ F ∈ latinSquares 3, numIntercalates F = 0 := by
  classical
  have e : ∀ f : (Fin 3 → Perm (Fin 3)) → ℕ, ∑ F ∈ latinSquares 3, f F = ∑ a : Perm (Fin 3), ∑ b, ∑ c,
      if Far a b ∧ Far a c ∧ Far b c then f ![a, b, c] else 0 := by
    intro f
    have q : latinSquares 3 = univ.filter fun F : Fin 3 → Perm (Fin 3) => Far (F 0) (F 1) ∧ Far (F 0) (F 2) ∧
        Far (F 1) (F 2) := by
      ext F
      rw [mem_latinSquares, mem_filter, and_iff_right (mem_univ _)]
      have sy : ∀ i j, Far (F i) (F j) → Far (F j) (F i) := fun i j h c q => h c q.symm
      constructor
      · exact fun h => ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
      · rintro ⟨h1, h2, h3⟩ i j hij
        fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | assumption | exact sy _ _ (by assumption)
    rw [q, sum_filter]
    simp only [sum_cons, sum_zero]
    rfl
  constructor
  · rw [card_eq_sum_ones, e]; decide +kernel
  · rw [← sum_eq_zero_iff, e]; decide +kernel

theorem mean_two : mean 2 (fun F => (numIntercalates F : ℝ)) = 1 := by
  have h : ∑ F ∈ latinSquares 2, numIntercalates F = 2 := by
    rw [sum_congr rfl distribution_two.2, sum_const, distribution_two.1]; rfl
  unfold mean
  rw [← Nat.cast_sum, h, distribution_two.1]
  norm_num

theorem mean_three : mean 3 (fun F => (numIntercalates F : ℝ)) = 0 := by
  have h : ∑ F ∈ latinSquares 3, numIntercalates F = 0 := sum_eq_zero distribution_three.2
  unfold mean
  rw [← Nat.cast_sum, h, Nat.cast_zero, zero_div]

/-- The uniform law is never empty: the addition table of `Z/n`. -/
theorem latinSquares_nonempty (n : ℕ) : (latinSquares n).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, mem_latinSquares.2 fun i => i.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨fun i => Equiv.addLeft i, mem_latinSquares.2 fun i j hij c e => hij ?_⟩
  exact add_right_cancel (b := c) e

theorem prob_true (n : ℕ) : prob n (fun _ => True) = 1 := by
  unfold prob
  rw [div_eq_one_iff_eq (by exact_mod_cast (card_pos.2 (latinSquares_nonempty n)).ne')]
  congr 2
  ext F
  simp

end Intercalates
