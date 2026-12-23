module

public import ArcMarginals.Toolbox.Pairs

@[expose] public section

/-!
# Poincaré inequality of the hypercube
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Toolbox.Proofs

open Finset SimpleGraph ArcMarginals

variable {n : ℕ}

/-- `(-1)^{x_i}`. -/
def sg (i : Fin n) (x : V n) : ℝ := if x i then -1 else 1

/-- `χ_S(x) = (-1)^{∑_{i ∈ S} x_i}`. -/
def chi (S : Finset (Fin n)) (x : V n) : ℝ := ∏ i ∈ S, sg i x

lemma sg_sq (i : Fin n) (x : V n) : sg i x * sg i x = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sg_fl_same (i : Fin n) (x : V n) : sg i (fl i x) = -sg i x := by
  unfold sg; rw [fl_same]; cases x i <;> simp

lemma sg_fl_other {i k : Fin n} (h : k ≠ i) (x : V n) : sg k (fl i x) = sg k x := by
  unfold sg; rw [fl_other h]

@[simp] lemma chi_empty (x : V n) : chi ∅ x = 1 := by simp [chi]

lemma chi_fl (S : Finset (Fin n)) (i : Fin n) (x : V n) :
    chi S (fl i x) = if i ∈ S then -chi S x else chi S x := by
  unfold chi
  split_ifs with h
  · rw [← mul_prod_erase S _ h, ← mul_prod_erase S (fun k => sg k x) h, sg_fl_same,
      prod_congr rfl fun k hk => sg_fl_other (ne_of_mem_erase hk) x]
    ring
  · exact prod_congr rfl fun k hk => sg_fl_other (fun h' => h (by rw [← h']; exact hk)) x

/-- Change of variable `x ↦ x^i` in a region. -/
lemma sum_region_fl {o : Option (Fin n)} {i : Fin n} (hi : i ∈ hdirs o) (j : Bool) (F : V n → ℝ) :
    ∑ x ∈ region o j, F (fl i x) = ∑ x ∈ region o j, F x :=
  sum_bij (fun x _ => fl i x) (fun _ hx => (fl_mem_region hi).2 hx)
    (fun _ _ _ _ h => fl_injective i h)
    (fun y hy => ⟨fl i y, (fl_mem_region hi).2 hy, fl_fl i y⟩) (fun _ _ => rfl)

/-- Kernel: `∑_S χ_S(x) χ_S(y)` is `L` if `x = y` and `0` otherwise. -/
lemma sum_chi_mul {o : Option (Fin n)} {j : Bool} {x y : V n} (hx : x ∈ region o j)
    (hy : y ∈ region o j) :
    ∑ S ∈ (hdirs o).powerset, chi S x * chi S y = if x = y then (regSize o : ℝ) else 0 := by
  have h1 : ∑ S ∈ (hdirs o).powerset, chi S x * chi S y =
      ∏ i ∈ hdirs o, (1 + sg i x * sg i y) := by
    rw [prod_one_add]
    exact sum_congr rfl fun S _ => by unfold chi; rw [prod_mul_distrib]
  rw [h1]
  split_ifs with h
  · subst h
    rw [prod_congr rfl fun i _ => by rw [sg_sq]]
    rw [prod_const]; unfold regSize; push_cast; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    have hih : i ∈ hdirs o := by
      rw [mem_hdirs]
      intro ho
      exact hi ((mem_region.1 hx i ho).trans (mem_region.1 hy i ho).symm)
    refine prod_eq_zero hih ?_
    unfold sg
    cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- Unnormalized coefficient `∑_{x ∈ Λ} f(x) χ_S(x)`. -/
def coef (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ region o j, f x * chi S x

/-- Parseval's identity. -/
lemma parseval (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) :
    ∑ S ∈ (hdirs o).powerset, coef o j f S ^ 2 = regSize o * ∑ x ∈ region o j, f x ^ 2 := by
  have h1 : ∀ S, coef o j f S ^ 2 =
      ∑ x ∈ region o j, ∑ y ∈ region o j, f x * f y * (chi S x * chi S y) := by
    intro S
    unfold coef
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have h2 : ∀ y ∈ region o j, ∑ S ∈ (hdirs o).powerset, f x * f y * (chi S x * chi S y) =
      if x = y then regSize o * f x ^ 2 else 0 := by
    intro y hy
    rw [← mul_sum, sum_chi_mul hx hy]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [sum_congr rfl h2, sum_ite_eq, if_pos hx]

/-- Coefficients of `x ↦ f x - f x^i`. -/
lemma coef_diff {o : Option (Fin n)} {i : Fin n} (hi : i ∈ hdirs o) (j : Bool) (f : V n → ℝ)
    (S : Finset (Fin n)) :
    coef o j (fun x => f x - f (fl i x)) S = if i ∈ S then 2 * coef o j f S else 0 := by
  unfold coef
  have h1 : ∑ x ∈ region o j, f (fl i x) * chi S x =
      ∑ x ∈ region o j, f x * chi S (fl i x) := by
    rw [← sum_region_fl hi j (fun x => f x * chi S (fl i x))]
    exact sum_congr rfl fun x _ => by rw [fl_fl]
  simp only [sub_mul, sum_sub_distrib]
  rw [h1]
  split_ifs with h
  · have : ∀ x, f x * chi S (fl i x) = -(f x * chi S x) := fun x => by
      rw [chi_fl, if_pos h]; ring
    simp only [this, sum_neg_distrib]; ring
  · have : ∀ x, f x * chi S (fl i x) = f x * chi S x := fun x => by rw [chi_fl, if_neg h]
    simp only [this]; ring

/-- Sum of the squared differences over all pairs of the region, each pair counted twice. -/
def cubeE (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) : ℝ :=
  ∑ i ∈ hdirs o, ∑ x ∈ region o j, (f x - f (fl i x)) ^ 2

/-- `L · cubeE = ∑_S 4 |S| f̂_S²`. -/
lemma cubeE_eq (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) :
    regSize o * cubeE o j f = ∑ S ∈ (hdirs o).powerset, 4 * (S.card : ℝ) * coef o j f S ^ 2 := by
  unfold cubeE
  rw [mul_sum]
  have h1 : ∀ i ∈ hdirs o, regSize o * ∑ x ∈ region o j, (f x - f (fl i x)) ^ 2 =
      ∑ S ∈ (hdirs o).powerset, if i ∈ S then 4 * coef o j f S ^ 2 else 0 := by
    intro i hi
    rw [← parseval o j (fun x => f x - f (fl i x))]
    refine sum_congr rfl fun S _ => ?_
    rw [coef_diff hi]
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (hdirs o).filter (fun i => i ∈ S) = S := by
    ext i; rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_powerset.1 hS h, h⟩⟩
  rw [this]; ring

lemma regSize_pos (o : Option (Fin n)) : (0 : ℝ) < regSize o := by
  unfold regSize; positivity

/-- **Poincaré inequality of the cube** for a centered function: `4 ‖h‖² ≤ cubeE h`. -/
theorem cube_poincare_centered (o : Option (Fin n)) (j : Bool) (h : V n → ℝ)
    (h0 : ∑ x ∈ region o j, h x = 0) : 4 * ∑ x ∈ region o j, h x ^ 2 ≤ cubeE o j h := by
  refine le_of_mul_le_mul_left ?_ (regSize_pos o)
  rw [cubeE_eq, mul_left_comm, ← parseval, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : coef o j h ∅ = 0 := by simpa [coef] using h0
    rw [this]; simp
  · have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
    nlinarith [sq_nonneg (coef o j h S)]

/-- The mean of a function over a region. -/
noncomputable def regMean (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) : ℝ :=
  (∑ x ∈ region o j, f x) / regSize o

lemma sum_sub_regMean (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) :
    ∑ x ∈ region o j, (f x - regMean o j f) = 0 := by
  rw [sum_sub_distrib, sum_const, card_region, nsmul_eq_mul, regMean,
    mul_div_cancel₀ _ (regSize_pos o).ne', sub_self]

/-- **Poincaré inequality of the cube**: `4 ∑ (f - mean)² ≤ ∑_i ∑_x (f x - f x^i)²`. -/
theorem cube_poincare (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) :
    4 * ∑ x ∈ region o j, (f x - regMean o j f) ^ 2 ≤ cubeE o j f := by
  have := cube_poincare_centered o j _ (sum_sub_regMean o j f)
  simpa [cubeE] using this

end Toolbox.Proofs
