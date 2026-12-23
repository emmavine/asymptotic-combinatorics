module

public import RuskeySavage.Statements.ChoiceAndCuts
public import RuskeySavage.Tools.RegionPoincare

@[expose] public section

/-!
# Elementary facts used by the assembly of the flow theorem

Degrees `d`, `r`, the ratio `ℓ = d / r`, and linear facts on weights.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `wdeg` of a linear combination. -/
lemma wdeg_add_mul (W Y : Sym2 α → ℝ) (c : ℝ) (v : α) :
    wdeg (fun e => W e + c * Y e) v = wdeg W v + c * wdeg Y v := by
  simp [wdeg, sum_add_distrib, mul_sum]

lemma massIn_eq (Y : Sym2 α → ℝ) (A : Finset α) : massIn Y A = ∑ e, restrictTo Y A e := by
  classical
  unfold massIn restrictTo
  rw [sum_filter]

lemma massIn_mono {Y Y' : Sym2 α → ℝ} (h : ∀ e, Y e ≤ Y' e) (A : Finset α) :
    massIn Y A ≤ massIn Y' A := by
  classical
  unfold massIn
  exact sum_le_sum fun e _ => h e

lemma massIn_nonneg {Y : Sym2 α → ℝ} (h : ∀ e, 0 ≤ Y e) (A : Finset α) : 0 ≤ massIn Y A := by
  classical
  unfold massIn
  exact sum_nonneg fun e _ => h e

lemma massIn_subset {Y : Sym2 α → ℝ} (h : ∀ e, 0 ≤ Y e) {A B : Finset α} (hAB : A ⊆ B) :
    massIn Y A ≤ massIn Y B := by
  classical
  unfold massIn
  refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => h e
  exact mem_filter.2 ⟨mem_univ _, fun v hv => hAB ((mem_filter.1 he).2 v hv)⟩

/-- `Y[A]` as half of a double sum, for a weight that vanishes on the diagonal. -/
lemma two_mul_massIn {Y : Sym2 α → ℝ} (hd : ∀ v, Y s(v, v) = 0) (A : Finset α) :
    2 * massIn Y A = ∑ u ∈ A, ∑ v ∈ A, Y s(u, v) := by
  have h1 := sum_sum_mk (f := restrictTo Y A) (fun v => by rw [restrictTo_mk]; simp [hd])
  rw [massIn_eq, ← h1]
  have : ∀ u v, restrictTo Y A s(u, v) = if u ∈ A then (if v ∈ A then Y s(u, v) else 0) else 0 :=
    fun u v => by rw [restrictTo_mk, ite_and]
  simp only [this]
  have h2 : ∀ u, (∑ v, if u ∈ A then (if v ∈ A then Y s(u, v) else 0) else 0) =
      if u ∈ A then ∑ v ∈ A, Y s(u, v) else 0 := by
    intro u
    split_ifs with hu
    · rw [sum_ite_mem, univ_inter]
    · simp
  simp only [h2]
  rw [sum_ite_mem, univ_inter]

/-- Removing one vertex from a set of vertices, for a weight that vanishes on the diagonal. -/
lemma massIn_erase {Y : Sym2 α → ℝ} (hd : ∀ v, Y s(v, v) = 0) {I : Finset α} {v : α} (hv : v ∈ I) :
    massIn Y I = massIn Y (I.erase v) + ∑ y ∈ I, Y s(v, y) := by
  have h1 := two_mul_massIn hd I
  have h2 := two_mul_massIn hd (I.erase v)
  have a : ∑ u ∈ I, ∑ w ∈ I, Y s(u, w) =
      ∑ u ∈ I.erase v, ∑ w ∈ I, Y s(u, w) + ∑ w ∈ I, Y s(v, w) :=
    (sum_erase_add I _ hv).symm
  have b : ∑ u ∈ I.erase v, ∑ w ∈ I, Y s(u, w) =
      ∑ u ∈ I.erase v, ∑ w ∈ I.erase v, Y s(u, w) + ∑ u ∈ I.erase v, Y s(u, v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => (sum_erase_add I _ hv).symm
  have c : ∑ u ∈ I.erase v, Y s(u, v) = ∑ w ∈ I, Y s(v, w) := by
    have := sum_erase_add I (fun u => Y s(u, v)) hv
    rw [hd, add_zero] at this
    rw [this]
    exact sum_congr rfl fun u _ => by rw [Sym2.eq_swap]
  linarith

end Generic

section Cube

variable {n : ℕ}

lemma adj_of_free {M : Finset (Sym2 (V n))} {u v : V n} (h : s(u, v) ∈ freeE M) : (Q n).Adj u v :=
  (mem_freeE.1 h).1

lemma parity_of_free {M : Finset (Sym2 (V n))} {u v : V n} (h : s(u, v) ∈ freeE M) :
    IsEvenV v ↔ ¬ IsEvenV u := CubeParity.even_of_adj (adj_of_free h)

lemma diag_not_free (M : Finset (Sym2 (V n))) (v : V n) : s(v, v) ∉ freeE M := fun h =>
  (adj_of_free h).ne rfl

lemma weight_diag {M : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight (freeE M) Y)
    (v : V n) : Y s(v, v) = 0 := hY.off _ (diag_not_free M v)

/-- For `u v` free, `Â u ≠ Â v` means that the edge is inside `A` or inside its complement. -/
lemma hatA_ne_iff {M : Finset (Sym2 (V n))} {u v : V n} (h : s(u, v) ∈ freeE M) (A : Finset (V n)) :
    hatA A u ≠ hatA A v ↔ (u ∈ A ↔ v ∈ A) := by
  have hp := parity_of_free h
  unfold hatA
  by_cases hu : IsEvenV u
  · have hv : ¬ IsEvenV v := fun h' => hp.1 h' hu
    by_cases a1 : u ∈ A <;> by_cases a2 : v ∈ A <;> simp [hu, hv, a1, a2]
  · have hv : IsEvenV v := hp.2 hu
    by_cases a1 : u ∈ A <;> by_cases a2 : v ∈ A <;> simp [hu, hv, a1, a2]

/-! ## The walk `P` -/

/-- One step of the walk, `(P f)_v`. -/
noncomputable def pw (Y : Sym2 (V n) → ℝ) (f : V n → ℝ) (v : V n) : ℝ := iterP (walkOf Y) 1 f v

lemma pw_apply (Y : Sym2 (V n) → ℝ) (f : V n → ℝ) (v : V n) :
    pw Y f v = ∑ u, walkOf Y v u * f u := rfl

lemma walkOf_nn {R : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight R Y) (u v : V n) :
    0 ≤ walkOf Y u v := div_nonneg (hY.nonneg _) (hY.wdeg_nonneg _)

lemma pw_add (Y : Sym2 (V n) → ℝ) (f g : V n → ℝ) (v : V n) :
    pw Y (fun u => f u + g u) v = pw Y f v + pw Y g v := by
  simp only [pw_apply, mul_add, sum_add_distrib]

lemma pw_sub (Y : Sym2 (V n) → ℝ) (f g : V n → ℝ) (v : V n) :
    pw Y (fun u => f u - g u) v = pw Y f v - pw Y g v := by
  simp only [pw_apply, mul_sub, sum_sub_distrib]

lemma pw_mono {R : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight R Y) {f g : V n → ℝ}
    (h : ∀ u, f u ≤ g u) (v : V n) : pw Y f v ≤ pw Y g v := by
  rw [pw_apply, pw_apply]
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (walkOf_nn hY v u)

lemma pw_one {Y : Sym2 (V n) → ℝ} {v : V n} (h : 0 < wdeg Y v) : pw Y (fun _ => 1) v = 1 := by
  simp only [pw_apply, mul_one, walkOf]
  rw [← sum_div]
  exact div_self h.ne'

/-- `P f` depends only on the values of `f` at the free neighbours. -/
lemma pw_congr {M : Finset (Sym2 (V n))} {Y : Sym2 (V n) → ℝ} (hY : IsWeight (freeE M) Y)
    {f g : V n → ℝ} {v : V n} (h : ∀ u, s(u, v) ∈ freeE M → f u = g u) : pw Y f v = pw Y g v := by
  rw [pw_apply, pw_apply]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : s(u, v) ∈ freeE M
  · rw [h u hu]
  · have : Y s(v, u) = 0 := hY.off _ (by rwa [Sym2.eq_swap])
    simp [walkOf, this]

end Cube

end Combined.Flow
