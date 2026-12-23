module

public import RuskeySavage.Cases.Lists

@[expose] public section

/-!
# Poincaré inequality of the cube, and separation of degrees

Everything takes place in a region `Λ = region o j`, whose directions are `hdirs o`. There is no detour
through the cube of dimension `d`: the characters `chi S`, `S ⊆ hdirs o`, are orthogonal on `Λ`.

`cubeE o j f = ∑_i ∑_{x ∈ Λ} (f x - f x^i)²` counts every pair **twice**. With the energy of the article,
`E = cubeE / 2`, the results read:

* `cube_poincare`: `2 ‖f - mean‖² ≤ E(f)`, that is `4 Var ≤ cubeE`;
* `degree_split`: `f - mean = ∑ a_i χ_i + g''`, with `‖f - mean‖² = L ∑ a_i² + ‖g''‖²`,
  `2 ‖g''‖² ≤ E(f) - 2 ‖f - mean‖²` and `E(g'') ≤ 2 (E(f) - 2 ‖f - mean‖²)`.

`degree_split` is all that is taken from Fourier analysis: the identity
`E(f) = ∑_S 2|S| ‖f_S‖²` is used only through these three consequences.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs

open Finset SimpleGraph RuskeySavage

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

@[simp] lemma chi_singleton (i : Fin n) (x : V n) : chi {i} x = sg i x := by simp [chi]

lemma chi_sq (S : Finset (Fin n)) (x : V n) : chi S x * chi S x = 1 := by
  unfold chi; rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => sg_sq i x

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

/-- **The Fourier identity**: `L · cubeE = ∑_S 4 |S| f̂_S²`. -/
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

lemma cubeE_nonneg (o : Option (Fin n)) (j : Bool) (f : V n → ℝ) : 0 ≤ cubeE o j f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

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

/-- Orthogonality of the characters. -/
lemma sum_chi_chi {o : Option (Fin n)} (j : Bool) {S T : Finset (Fin n)} (hS : S ⊆ hdirs o)
    (hT : T ⊆ hdirs o) :
    ∑ x ∈ region o j, chi S x * chi T x = if S = T then (regSize o : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [sum_congr rfl fun x _ => chi_sq S x, sum_const, card_region, nsmul_eq_mul, mul_one]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hc; push Not at hc; exact h (Finset.ext hc)
    have hih : i ∈ hdirs o := by
      by_cases h1 : i ∈ S
      · exact hS h1
      · by_cases h2 : i ∈ T
        · exact hT h2
        · exact absurd (by simp [h1, h2]) hi
    have h1 := sum_region_fl hih j (fun x => chi S x * chi T x)
    have h2 : ∀ x, chi S (fl i x) * chi T (fl i x) = -(chi S x * chi T x) := by
      intro x
      rw [chi_fl, chi_fl]
      by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T
      · exact absurd (by simp [h1, h2]) hi
      · rw [if_pos h1, if_neg h2]; ring
      · rw [if_neg h1, if_pos h2]; ring
      · exact absurd (by simp [h1, h2]) hi
    simp only [h2, sum_neg_distrib] at h1
    linarith

/-- **Separation of degrees.** A centered function `h` on the region is `∑ a_i χ_i + g₂`, where `g₂`
gathers the degrees at least two. The last three facts replace the Fourier identity. -/
theorem degree_split (o : Option (Fin n)) (j : Bool) (h : V n → ℝ)
    (h0 : ∑ x ∈ region o j, h x = 0) :
    ∃ (a : Fin n → ℝ) (g₂ : V n → ℝ),
      (∀ x, h x = ∑ i ∈ hdirs o, a i * sg i x + g₂ x) ∧
      ∑ x ∈ region o j, h x ^ 2 =
        regSize o * ∑ i ∈ hdirs o, a i ^ 2 + ∑ x ∈ region o j, g₂ x ^ 2 ∧
      4 * ∑ x ∈ region o j, g₂ x ^ 2 ≤ cubeE o j h - 4 * ∑ x ∈ region o j, h x ^ 2 ∧
      cubeE o j g₂ ≤ 2 * (cubeE o j h - 4 * ∑ x ∈ region o j, h x ^ 2) := by
  have hL := regSize_pos o
  set L : ℝ := ((regSize o : ℕ) : ℝ) with hLdef
  set a : Fin n → ℝ := fun i => coef o j h {i} / L with ha
  set g₁ : V n → ℝ := fun x => ∑ i ∈ hdirs o, a i * sg i x with hg₁
  set g₂ : V n → ℝ := fun x => h x - g₁ x with hg₂
  have c1 : ∀ S ⊆ hdirs o, coef o j g₁ S = ∑ i ∈ hdirs o, a i * if {i} = S then L else 0 := by
    intro S hS
    unfold coef
    simp only [hg₁, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_chi_chi j (singleton_subset_iff.2 hi) hS, mul_sum]
    exact sum_congr rfl fun x _ => by rw [chi_singleton]; ring
  have c1s : ∀ i ∈ hdirs o, coef o j g₁ {i} = coef o j h {i} := by
    intro i hi
    rw [c1 _ (singleton_subset_iff.2 hi)]
    rw [sum_eq_single_of_mem i hi fun k _ hk => by
      rw [if_neg fun h' => hk (singleton_injective h'), mul_zero]]
    rw [if_pos rfl, ha]; field_simp
  have c1n : ∀ S ⊆ hdirs o, S.card ≠ 1 → coef o j g₁ S = 0 := by
    intro S hS hc
    rw [c1 S hS]
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg fun h' => hc (by rw [← h', card_singleton]), mul_zero]
  have c2 : ∀ S, coef o j g₂ S = coef o j h S - coef o j g₁ S := by
    intro S; unfold coef; rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by simp only [hg₂]; ring
  have cE : coef o j h ∅ = 0 := by simpa [coef] using h0
  -- termwise comparison
  have key : ∀ S ∈ (hdirs o).powerset,
      (S.card = 0 ∧ coef o j h S = 0 ∧ coef o j g₂ S = 0) ∨ (S.card = 1 ∧ coef o j g₂ S = 0) ∨
        (2 ≤ S.card ∧ coef o j g₂ S = coef o j h S) := by
    intro S hS
    have hS' := mem_powerset.1 hS
    rcases Nat.lt_or_ge S.card 2 with hc | hc
    · interval_cases hc' : S.card
      · left
        have hSe := card_eq_zero.1 hc'
        subst hSe
        refine ⟨rfl, cE, ?_⟩
        rw [c2, cE, c1n ∅ hS' (by simp), sub_zero]
      · right; left
        refine ⟨rfl, ?_⟩
        obtain ⟨i, rfl⟩ := card_eq_one.1 hc'
        rw [c2, c1s i (singleton_subset_iff.1 hS'), sub_self]
    · right; right
      exact ⟨hc, by rw [c2, c1n S hS' (by omega), sub_zero]⟩
  have hdiff : L * (cubeE o j h - 4 * ∑ x ∈ region o j, h x ^ 2) =
      ∑ S ∈ (hdirs o).powerset, (4 * (S.card : ℝ) - 4) * coef o j h S ^ 2 := by
    rw [mul_sub, cubeE_eq, mul_left_comm, ← parseval, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by ring
  refine ⟨a, g₂, fun x => by simp only [hg₂, hg₁]; ring, ?_, ?_, ?_⟩
  · -- orthogonality of `g₁` and `g₂`
    have h12 : ∑ x ∈ region o j, g₁ x * g₂ x = 0 := by
      have : ∀ x, g₁ x * g₂ x = ∑ i ∈ hdirs o, a i * (g₂ x * chi {i} x) := by
        intro x; simp only [hg₁, sum_mul]
        exact sum_congr rfl fun i _ => by rw [chi_singleton]; ring
      simp only [this]
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← mul_sum]
      have : ∑ x ∈ region o j, g₂ x * chi {i} x = coef o j g₂ {i} := rfl
      rw [this, c2, c1s i hi, sub_self, mul_zero]
    have h11 : ∑ x ∈ region o j, g₁ x ^ 2 = L * ∑ i ∈ hdirs o, a i ^ 2 := by
      have : ∀ x, g₁ x ^ 2 = ∑ i ∈ hdirs o, a i * (g₁ x * chi {i} x) := by
        intro x
        rw [sq]
        conv_lhs => rw [show g₁ x = ∑ i ∈ hdirs o, a i * sg i x from rfl]
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [chi_singleton]; simp only [hg₁]; ring
      simp only [this]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum]
      have : ∑ x ∈ region o j, g₁ x * chi {i} x = coef o j g₁ {i} := rfl
      rw [this, c1s i hi, ha]; field_simp
    have : ∀ x, h x ^ 2 = g₁ x ^ 2 + 2 * (g₁ x * g₂ x) + g₂ x ^ 2 := fun x => by
      simp only [hg₂]; ring
    simp only [this, sum_add_distrib]
    rw [← mul_sum, h12, h11]; ring
  · refine le_of_mul_le_mul_left ?_ hL
    rw [hdiff, mul_left_comm, ← parseval, mul_sum]
    refine sum_le_sum fun S hS => ?_
    rcases key S hS with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h3]; simp
    · rw [h2, h1]; simp
    · rw [h2]
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast h1
      nlinarith [sq_nonneg (coef o j h S)]
  · refine le_of_mul_le_mul_left ?_ hL
    rw [mul_left_comm, hdiff, cubeE_eq, mul_sum]
    refine sum_le_sum fun S hS => ?_
    rcases key S hS with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h3]; simp
    · rw [h2, h1]; simp
    · rw [h2]
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast h1
      nlinarith [sq_nonneg (coef o j h S)]

end Combined.Proofs
