module

public import Resolutions.Weights.Basic
public import Groups.Typical.Prob

/-!
# The random sets. Laws, the draw, and the probability of one test

`Groups.Typ.count_conc` (step 1 of `Groups/`) is used without change: all the variables take their values in `Fin 6`.
A block takes `0` (not reserved) or `j + 1` (the designated point is its point number `j`); a pair `(i, v)` takes `0` (nothing),
`1` (`T`), `2` (`R¹`) or `3` (`R²`).
-/

@[expose] public section

namespace Resolutions.Typ

open Finset
open scoped Classical
open Groups.Typ (space fail count_conc)

variable {W ι : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]
variable (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W)

abbrev Var := {e // e ∈ E} ⊕ (ι × W)

noncomputable def law (t p : ℝ) : Var (ι := ι) E → Fin 6 → ℝ
  | .inl _ => ![1 - p, p / 3, p / 3, p / 3, 0, 0]
  | .inr x => if x.2 ∈ V \ U x.1 then ![1 - (2 * t + p), t, (t + p) / 2, (t + p) / 2, 0, 0]
      else fun a => if a = 0 then 1 else 0

theorem law_nonneg {t p : ℝ} (t0 : 0 ≤ t) (p0 : 0 ≤ p) (h : 2 * t + p ≤ 1) (k : Var (ι := ι) E) (a : Fin 6) :
    0 ≤ law V E U t p k a := by
  rcases k with e | x
  · have : 0 ≤ 1 - p := by linarith
    fin_cases a <;> simp [law] <;> linarith
  · simp only [law]
    split_ifs
    · have : 0 ≤ 1 - (2 * t + p) := by linarith
      fin_cases a <;> simp <;> linarith
    all_goals (show (0 : ℝ) ≤ if a = 0 then 1 else 0); split_ifs <;> norm_num

theorem law_sum (t p : ℝ) (k : Var (ι := ι) E) : ∑ a, law V E U t p k a = 1 := by
  rcases k with e | x
  · simp [law, Fin.sum_univ_six]; ring
  · simp only [law]
    split_ifs
    · simp [Fin.sum_univ_six]; ring
    · simp [Fin.sum_univ_six]

/-- A positive weight forbids values at the non-admissible pairs. -/
theorem law_zero {t p : ℝ} {x : ι × W} {a : Fin 6} (h : 0 < law V E U t p (.inr x) a) (ha : a ≠ 0) : x.2 ∈ V \ U x.1 := by
  by_contra c
  simp only [law, if_neg c, if_neg ha, lt_irrefl] at h

/-- The numbers of the points of a block. -/
noncomputable def en (e : Finset W) (j : Fin 3) : W := if h : e.card = 3 then (e.equivFin.symm (Fin.cast h.symm j)).1 else 0

theorem en_mem {e : Finset W} (h : e.card = 3) (j : Fin 3) : en e j ∈ e := by
  unfold en; rw [dif_pos h]; exact (e.equivFin.symm _).2

theorem en_inj {e : Finset W} (h : e.card = 3) : Function.Injective (en e) := by
  intro a b q
  unfold en at q
  rw [dif_pos h, dif_pos h] at q
  have := e.equivFin.symm.injective (Subtype.ext q)
  exact Fin.cast_injective _ this

theorem en_image {e : Finset W} (h : e.card = 3) : univ.image (en e) = e := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hx; exact en_mem h j
  · rw [card_image_of_injective _ (en_inj h), h, card_univ, Fintype.card_fin]

/-! ## The draw -/

noncomputable def draw (ω : Var (ι := ι) E → Fin 6) : Draw W ι where
  E₀ := (univ.filter fun e : {e // e ∈ E} => ω (.inl e) ∈ ({1, 2, 3} : Finset (Fin 6))).image Subtype.val
  R i := univ.filter fun v => ω (.inr (i, v)) ∈ ({2, 3} : Finset (Fin 6))
  T i := univ.filter fun v => ω (.inr (i, v)) = 1

noncomputable def R1 (ω : Var (ι := ι) E → Fin 6) (i : ι) : Finset W := univ.filter fun v => ω (.inr (i, v)) = 2

/-- The designated point. -/
noncomputable def pt (ω : Var (ι := ι) E → Fin 6) (e : Finset W) : W :=
  if h : e ∈ E then
    (if ω (.inl ⟨e, h⟩) = 1 then en e 0 else if ω (.inl ⟨e, h⟩) = 2 then en e 1 else en e 2)
  else 0

theorem pt_eq {ω : Var (ι := ι) E → Fin 6} {e : Finset W} (h : e ∈ E) {j : Fin 3}
    (q : ω (.inl ⟨e, h⟩) = ![1, 2, 3] j) : pt E ω e = en e j := by
  unfold pt
  rw [dif_pos h, q]
  fin_cases j <;> simp [show (2 : Fin 6) ≠ 1 by decide, show (3 : Fin 6) ≠ 1 by decide,
    show (3 : Fin 6) ≠ 2 by decide]

/-! ## One test -/

theorem conc {q : Var (ι := ι) E → Fin 6 → ℝ} {h0 : ∀ k a, 0 ≤ q k a} {h1 : ∀ k, ∑ a, q k a = 1} {μ : Type} {d : ℕ}
    (T : Finset μ) (c : μ → Fin d → Var (ι := ι) E) (B : Fin d → Finset (Fin 6))
    (inj : ∀ m ∈ T, ∀ m' ∈ T, ∀ j j', c m j = c m' j' → m = m' ∧ j = j') (hd : 0 < d) (d3 : d ≤ 3) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : T.card ≤ n) (w : ℝ) (prob : ∀ m ∈ T, ∏ j, ∑ a ∈ B j, q (c m j) a = w) :
    fail (space q h0 h1) (fun ω => |((T.filter fun m => ∀ j, ω (c m j) ∈ B j).card : ℝ) - T.card * w| ≤ x) ≤
      2 * Real.exp (-2 * x ^ 2 / (3 * n)) := by
  have s : ∑ m ∈ T, ∏ j, ∑ a ∈ B j, q (c m j) a = T.card * w := by
    rw [sum_congr rfl prob, sum_const, nsmul_eq_mul]
  rcases T.eq_empty_or_nonempty with e | ne
  · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-2 * x ^ 2 / (3 * n)))
    unfold fail
    refine sum_eq_zero fun ω _ => if_neg (not_not.2 ?_)
    rw [e]; simp [hx.le]
  have h := count_conc (h0 := h0) (h1 := h1) T c B inj ne hd hx
  rw [s] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
  have a : (d : ℝ) * T.card ≤ 3 * n := by
    exact_mod_cast Nat.mul_le_mul d3 hn
  have b : (0 : ℝ) < (d : ℝ) * T.card := by
    have : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 ne
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) b a

end Resolutions.Typ
