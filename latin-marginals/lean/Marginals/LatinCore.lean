module

public import Marginals.Averaging
public import Marginals.Duality

@[expose] public section

/-!
# Latin squares of even order: the gain of independent intercalate switches

The base square of order `2m` on `ZMod m × Bool` is a union of `m²` disjoint intercalates, each of
which can be switched independently (`ε`).  Rows, columns and symbols get independent uniform names.
-/

namespace Marginals
open Finset

/-! ## Alternating sums over cubes -/

/-- Alternating sum of `l` over the cube `{i,i'} × {j,j'} × {k,k'}`. -/
def cube {J : Type*} (l : J → J → J → ℝ) (i i' j j' k k' : J) : ℝ :=
  l i j k - l i' j k - l i j' k - l i j k' + l i' j' k + l i' j k' + l i j' k' - l i' j' k'

section pairing
variable {J : Type*} [Fintype J] {G : J → J → J → ℝ}

theorem pair_zero₁ (h : ∀ j k, ∑ i, G i j k = 0) (f : J → J → ℝ) :
    ∑ i, ∑ j, ∑ k, G i j k * f j k = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [← sum_mul, h, zero_mul]

theorem pair_zero₂ (h : ∀ i k, ∑ j, G i j k = 0) (f : J → J → ℝ) :
    ∑ i, ∑ j, ∑ k, G i j k * f i k = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  exact sum_eq_zero fun k _ => by rw [← sum_mul, h, zero_mul]

theorem pair_zero₃ (h : ∀ i j, ∑ k, G i j k = 0) (f : J → J → ℝ) :
    ∑ i, ∑ j, ∑ k, G i j k * f i j = 0 :=
  sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [← sum_mul, h, zero_mul]

/-- Arrays with zero line sums do not see the seven other vertices of the cube. -/
theorem pair_cube (h1 : ∀ j k, ∑ i, G i j k = 0) (h2 : ∀ i k, ∑ j, G i j k = 0)
    (h3 : ∀ i j, ∑ k, G i j k = 0) (l : J → J → J → ℝ) (i' j' k' : J) :
    ∑ i, ∑ j, ∑ k, G i j k * cube l i i' j j' k k' = ∑ i, ∑ j, ∑ k, G i j k * l i j k := by
  have e : ∀ i j k, G i j k * cube l i i' j j' k k' =
      G i j k * l i j k - G i j k * l i' j k - G i j k * l i j' k - G i j k * l i j k'
      + G i j k * l i' j' k + G i j k * l i' j k' + G i j k * l i j' k' - G i j k * l i' j' k' := by
    intro i j k; unfold cube; ring
  simp only [e, sum_add_distrib, sum_sub_distrib]
  rw [pair_zero₁ h1 (fun j k => l i' j k), pair_zero₂ h2 (fun i k => l i j' k),
    pair_zero₃ h3 (fun i j => l i j k'), pair_zero₁ h1 (fun _ k => l i' j' k),
    pair_zero₁ h1 (fun j _ => l i' j k'), pair_zero₂ h2 (fun i _ => l i j' k'),
    pair_zero₁ h1 (fun _ _ => l i' j' k')]
  ring

/-- The total variation of `l` over all cubes. -/
def cubeSum (l : J → J → J → ℝ) : ℝ :=
  ∑ i, ∑ i', ∑ j, ∑ j', ∑ k, ∑ k', |cube l i i' j j' k k'|

theorem reorder₆ (F : J → J → J → J → J → J → ℝ) :
    ∑ i', ∑ j', ∑ k', ∑ i, ∑ j, ∑ k, F i i' j j' k k' =
      ∑ i, ∑ i', ∑ j, ∑ j', ∑ k, ∑ k', F i i' j j' k k' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.1, p.2.2.2.2.1, p.2.1, p.2.2.2.2.2, p.2.2.1),
    fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2.2, p.1, p.2.2.1, p.2.2.2.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

theorem pair_le_cubeSum (h1 : ∀ j k, ∑ i, G i j k = 0) (h2 : ∀ i k, ∑ j, G i j k = 0)
    (h3 : ∀ i j, ∑ k, G i j k = 0) (l : J → J → J → ℝ) {ρ : ℝ} (hG : ∀ i j k, |G i j k| ≤ ρ) :
    (Fintype.card J : ℝ) ^ 3 * ∑ i, ∑ j, ∑ k, G i j k * l i j k ≤ ρ * cubeSum l := by
  calc (Fintype.card J : ℝ) ^ 3 * ∑ i, ∑ j, ∑ k, G i j k * l i j k
      = ∑ i', ∑ j', ∑ k', ∑ i, ∑ j, ∑ k, G i j k * cube l i i' j j' k k' := by
        simp_rw [pair_cube h1 h2 h3 l]
        simp; ring
    _ ≤ ∑ i', ∑ j', ∑ k', ∑ i, ∑ j, ∑ k, ρ * |cube l i i' j j' k k'| := by
        refine sum_le_sum fun i' _ => sum_le_sum fun j' _ => sum_le_sum fun k' _ =>
          sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
        calc _ ≤ |G i j k * cube l i i' j j' k k'| := le_abs_self _
          _ = |G i j k| * |cube l i i' j j' k k'| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (hG i j k) (abs_nonneg _)
    _ = ρ * cubeSum l := by
        rw [cubeSum, ← reorder₆ fun i i' j j' k k' => |cube l i i' j j' k k'|]
        simp only [mul_sum]

end pairing

/-! ## Averages over independent names of rows, columns and symbols -/

section averages
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem avg_point (l : J → J → J → ℝ) (x y z : I) :
    (Fintype.card I : ℝ) ^ 3 * ∑ α : I ≃ J, ∑ β : I ≃ J, ∑ γ : I ≃ J, l (α x) (β y) (γ z) =
      (Fintype.card (I ≃ J) : ℝ) ^ 3 * ∑ i, ∑ j, ∑ k, l i j k := by
  have s1 := fun i j => sum_equiv_one z (fun k => l i j k)
  have s2 := fun i => sum_equiv_one y (fun j => ∑ k, l i j k)
  have s3 := sum_equiv_one x (fun i => ∑ j, ∑ k, l i j k)
  calc _ = (Fintype.card I : ℝ) ^ 2 * ∑ α : I ≃ J, ∑ β : I ≃ J,
        ((Fintype.card I : ℝ) * ∑ γ : I ≃ J, l (α x) (β y) (γ z)) := by
        simp only [← mul_sum]; ring
    _ = (Fintype.card (I ≃ J) : ℝ) * (Fintype.card I : ℝ) * ∑ α : I ≃ J,
        ((Fintype.card I : ℝ) * ∑ β : I ≃ J, ∑ k, l (α x) (β y) k) := by
        simp only [s1, ← mul_sum]; ring
    _ = (Fintype.card (I ≃ J) : ℝ) ^ 2 * ((Fintype.card I : ℝ) *
        ∑ α : I ≃ J, ∑ j, ∑ k, l (α x) j k) := by
        simp only [s2, ← mul_sum]; ring
    _ = _ := by rw [s3]; ring

theorem avg_cube (l : J → J → J → ℝ) {x x' y y' z z' : I} (hx : x ≠ x') (hy : y ≠ y')
    (hz : z ≠ z') :
    (Fintype.card I * (Fintype.card I - 1) : ℝ) ^ 3 *
      ∑ α : I ≃ J, ∑ β : I ≃ J, ∑ γ : I ≃ J, |cube l (α x) (α x') (β y) (β y') (γ z) (γ z')| =
      (Fintype.card (I ≃ J) : ℝ) ^ 3 * cubeSum l := by
  have s1 := fun i i' j j' => sum_equiv_two hz (fun k k' => |cube l i i' j j' k k'|)
    (fun k => by simp [cube]; ring)
  have s2 := fun i i' => sum_equiv_two hy (fun j j' => ∑ k, ∑ k', |cube l i i' j j' k k'|)
    (fun j => sum_eq_zero fun k _ => sum_eq_zero fun k' _ => by simp [cube]; ring)
  have s3 := sum_equiv_two hx (fun i i' => ∑ j, ∑ j', ∑ k, ∑ k', |cube l i i' j j' k k'|)
    (fun i => sum_eq_zero fun j _ => sum_eq_zero fun j' _ => sum_eq_zero fun k _ =>
      sum_eq_zero fun k' _ => by simp [cube]; ring)
  set c : ℝ := (Fintype.card I * (Fintype.card I - 1) : ℝ)
  calc _ = c ^ 2 * ∑ α : I ≃ J, ∑ β : I ≃ J,
        (c * ∑ γ : I ≃ J, |cube l (α x) (α x') (β y) (β y') (γ z) (γ z')|) := by
        simp only [← mul_sum]; ring
    _ = (Fintype.card (I ≃ J) : ℝ) * c * ∑ α : I ≃ J,
        (c * ∑ β : I ≃ J, ∑ k, ∑ k', |cube l (α x) (α x') (β y) (β y') k k'|) := by
        simp only [s1, ← mul_sum]; ring
    _ = (Fintype.card (I ≃ J) : ℝ) ^ 2 * (c *
        ∑ α : I ≃ J, ∑ j, ∑ j', ∑ k, ∑ k', |cube l (α x) (α x') j j' k k'|) := by
        simp only [s2, ← mul_sum]; ring
    _ = _ := by rw [s3, cubeSum]; ring

end averages

/-! ## The switchable square -/

section square
variable {m n : ℕ}

/-- The base square: the intercalate `(a, b)` is switched when `ε a b` is true. -/
def baseSquare (ε : ZMod m → ZMod m → Bool) (x y : ZMod m × Bool) : ZMod m × Bool :=
  (x.1 + y.1, xor (xor x.2 y.2) (ε x.1 y.1))

/-- The base square with new names for rows, columns and symbols. -/
def square (α β γ : ZMod m × Bool ≃ Fin n) (ε : ZMod m → ZMod m → Bool) (i j : Fin n) : Fin n :=
  γ (baseSquare ε (α.symm i) (β.symm j))

theorem square_isLatin (α β γ : ZMod m × Bool ≃ Fin n) (ε : ZMod m → ZMod m → Bool) :
    IsLatin (square α β γ ε) := by
  refine ⟨fun i => Finite.injective_iff_bijective.1 fun j j' h => ?_,
    fun j => Finite.injective_iff_bijective.1 fun i i' h => ?_⟩
  · have h := γ.injective h
    simp only [baseSquare, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    refine β.symm.injective (Prod.ext h1 ?_)
    simpa using h2
  · have h := γ.injective h
    simp only [baseSquare, Prod.mk.injEq, add_left_inj] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    refine α.symm.injective (Prod.ext h1 ?_)
    simpa using h2

variable [NeZero m]

/-- With the best choice of the switches, the value of `l` on the renamed square is the mean over
the switches plus half the sum of the absolute differences. -/
theorem exists_switch (l : Fin n → Fin n → Fin n → ℝ) (α β γ : ZMod m × Bool ≃ Fin n) :
    ∃ ε : ZMod m → ZMod m → Bool, ∑ i, ∑ j, l i j (square α β γ ε i j) =
      ∑ a, ∑ b, ((∑ s, ∑ t, ∑ e, l (α (a, s)) (β (b, t)) (γ (a + b, e))) / 2 +
        |cube l (α (a, false)) (α (a, true)) (β (b, false)) (β (b, true))
          (γ (a + b, false)) (γ (a + b, true))| / 2) := by
  let T : ZMod m → ZMod m → Bool → ℝ := fun a b e =>
    ∑ s, ∑ t, l (α (a, s)) (β (b, t)) (γ (a + b, xor (xor s t) e))
  refine ⟨fun a b => decide (T a b false < T a b true), ?_⟩
  rw [← Equiv.sum_comp α, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  calc _ = ∑ s, ∑ b, ∑ t, l (α (a, s)) (β (b, t))
        (γ (a + b, xor (xor s t) (decide (T a b false < T a b true)))) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← Equiv.sum_comp β, Fintype.sum_prod_type]
        simp [square, baseSquare]
    _ = ∑ b, T a b (decide (T a b false < T a b true)) := sum_comm
    _ = _ := by
        refine sum_congr rfl fun b _ => ?_
        have hs : ∑ s, ∑ t, ∑ e, l (α (a, s)) (β (b, t)) (γ (a + b, e)) =
            T a b false + T a b true := by
          simp only [T, Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_true,
            Bool.not_false, Bool.false_xor, Bool.true_xor]
          ring
        have hd : cube l (α (a, false)) (α (a, true)) (β (b, false)) (β (b, true))
          (γ (a + b, false)) (γ (a + b, true)) = T a b false - T a b true := by
          simp only [T, cube, Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_true,
            Bool.not_false, Bool.false_xor, Bool.true_xor]
          ring
        rw [hs, hd]
        by_cases h : T a b false < T a b true
        · rw [abs_of_neg (by linarith)]; simp only [h, decide_true]; ring
        · rw [abs_of_nonneg (by linarith)]; simp only [h, decide_false]; ring

/-- The support function of the Latin squares, near the centre. -/
theorem exists_square_ge (hn : n = 2 * m) {G : Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ j k, ∑ i, G i j k = 0) (h2 : ∀ i k, ∑ j, G i j k = 0) (h3 : ∀ i j, ∑ k, G i j k = 0)
    (hG : ∀ i j k, |G i j k| ≤ (n : ℝ) ^ 2 / (8 * ((n : ℝ) - 1) ^ 3))
    (l : Fin n → Fin n → Fin n → ℝ) :
    ∃ L : LatinSquare n, (∑ i, ∑ j, ∑ k, l i j k) / n + ∑ i, ∑ j, ∑ k, G i j k * l i j k ≤
      ∑ i, ∑ j, l i j (L.1 i j) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hcI : Fintype.card (ZMod m × Bool) = n := by simp [ZMod.card, hn, mul_comm]
  have : Nonempty (ZMod m × Bool ≃ Fin n) := ⟨Fintype.equivOfCardEq (by simpa using hcI)⟩
  choose ε hε using exists_switch (m := m) l
  set M : ℝ := (Fintype.card (ZMod m × Bool ≃ Fin n) : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hmn : (m : ℝ) = n / 2 := by rw [hn]; push_cast; ring
  set t : ℝ := ∑ i, ∑ j, ∑ k, l i j k
  set g : ℝ := ∑ i, ∑ j, ∑ k, G i j k * l i j k
  have hpair := pair_le_cubeSum h1 h2 h3 l hG
  rw [Fintype.card_fin] at hpair
  have hpt : ∀ x y z : ZMod m × Bool, ∑ α : ZMod m × Bool ≃ Fin n, ∑ β : ZMod m × Bool ≃ Fin n,
      ∑ γ : ZMod m × Bool ≃ Fin n, l (α x) (β y) (γ z) = M ^ 3 * t / (n : ℝ) ^ 3 := by
    intro x y z
    have := avg_point l x y z
    rw [hcI] at this
    rw [eq_div_iff (by positivity), ← this]; ring
  have hcu : ∀ {x x' y y' z z' : ZMod m × Bool}, x ≠ x' → y ≠ y' → z ≠ z' →
      ∑ α : ZMod m × Bool ≃ Fin n, ∑ β : ZMod m × Bool ≃ Fin n,
      ∑ γ : ZMod m × Bool ≃ Fin n, |cube l (α x) (α x') (β y) (β y') (γ z) (γ z')| =
        M ^ 3 * cubeSum l / ((n : ℝ) * (n - 1)) ^ 3 := by
    intro x x' y y' z z' hx hy hz
    have := avg_cube l hx hy hz
    rw [hcI] at this
    have h0 : (0 : ℝ) < n * (n - 1) := mul_pos (by linarith) (by linarith)
    rw [eq_div_iff (by positivity), ← this]; ring
  -- the total over all names
  have htot : ∑ ω : (ZMod m × Bool ≃ Fin n) × (ZMod m × Bool ≃ Fin n) × (ZMod m × Bool ≃ Fin n),
      ∑ i, ∑ j, l i j (square ω.1 ω.2.1 ω.2.2 (ε ω.1 ω.2.1 ω.2.2) i j) =
      (m : ℝ) ^ 2 * (4 * (M ^ 3 * t / (n : ℝ) ^ 3) +
        M ^ 3 * cubeSum l / ((n : ℝ) * (n - 1)) ^ 3 / 2) := by
    simp only [Fintype.sum_prod_type, hε]
    have sw : ∀ F : (ZMod m × Bool ≃ Fin n) → (ZMod m × Bool ≃ Fin n) →
        (ZMod m × Bool ≃ Fin n) → ZMod m → ZMod m → ℝ,
        ∑ α, ∑ β, ∑ γ, ∑ a, ∑ b, F α β γ a b = ∑ a, ∑ b, ∑ α, ∑ β, ∑ γ, F α β γ a b := by
      intro F
      simp only [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.1, p.2.2.2.2, p.1, p.2.1, p.2.2.1),
        fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
        fun _ => rfl
    rw [sw]
    have hterm : ∀ a b : ZMod m, ∑ α : ZMod m × Bool ≃ Fin n, ∑ β : ZMod m × Bool ≃ Fin n,
        ∑ γ : ZMod m × Bool ≃ Fin n,
        ((∑ s, ∑ t, ∑ e, l (α (a, s)) (β (b, t)) (γ (a + b, e))) / 2 +
        |cube l (α (a, false)) (α (a, true)) (β (b, false)) (β (b, true))
          (γ (a + b, false)) (γ (a + b, true))| / 2) =
        4 * (M ^ 3 * t / (n : ℝ) ^ 3) + M ^ 3 * cubeSum l / ((n : ℝ) * (n - 1)) ^ 3 / 2 := by
      intro a b
      simp only [sum_add_distrib, ← sum_div, Fintype.sum_bool, hpt]
      rw [hcu (by simp) (by simp) (by simp)]
      ring
    simp only [hterm, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  obtain ⟨ω, hω⟩ := exists_ge_of_mean (fun ω : (ZMod m × Bool ≃ Fin n) ×
      (ZMod m × Bool ≃ Fin n) × (ZMod m × Bool ≃ Fin n) =>
      ∑ i, ∑ j, l i j (square ω.1 ω.2.1 ω.2.2 (ε ω.1 ω.2.1 ω.2.2) i j)) (t / n + g) (by
    rw [htot]
    simp only [Fintype.card_prod, Nat.cast_mul, ← hM]
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    have hg : g ≤ cubeSum l / (8 * n * (n - 1) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h' : (n : ℝ) ^ 3 * g * (8 * (n - 1) ^ 3) ≤ (n : ℝ) ^ 2 * cubeSum l := by
        calc _ ≤ ((n : ℝ) ^ 2 / (8 * ((n : ℝ) - 1) ^ 3) * cubeSum l) * (8 * (n - 1) ^ 3) := by
              gcongr
          _ = _ := by field_simp
      have : (n : ℝ) ^ 2 * (g * (8 * n * (n - 1) ^ 3)) ≤ (n : ℝ) ^ 2 * cubeSum l := by
        calc _ = (n : ℝ) ^ 3 * g * (8 * (n - 1) ^ 3) := by ring
          _ ≤ _ := h'
      exact le_of_mul_le_mul_left this (by positivity)
    calc M * (M * M) * (t / n + g) ≤ M * (M * M) * (t / n + cubeSum l / (8 * n * (n - 1) ^ 3)) := by
          gcongr
      _ = _ := by rw [hmn]; field_simp; ring)
  exact ⟨⟨_, square_isLatin _ _ _ _⟩, hω⟩

end square

end Marginals
