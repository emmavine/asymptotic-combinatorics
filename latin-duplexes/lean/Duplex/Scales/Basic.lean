module

public import Mathlib

@[expose] public section

/-!
# Powers of the order with real exponents, and one threshold

`n ^ᵣ a` is the real number `n ^ a`. The structure `Large η Q n` says that `n ^ η` exceeds the constant `Q`, and `1 + log n`.
It is obtained once. Every later comparison of powers is then a linear inequality between exponents, with a margin `η`
for each constant and for each logarithm.
-/

namespace Duplex.Scales
open Finset

/-- The real power of a natural number. -/
scoped notation:75 n:76 " ^ᵣ " a:75 => HPow.hPow (α := ℝ) (β := ℝ) (γ := ℝ) (Nat.cast n) a

/-- `n` is large for the margin `η` and the constant `Q`. -/
structure Large (η Q : ℝ) (n : ℕ) : Prop where
  eta : 0 < η
  one : 1 ≤ n
  two : 2 ≤ n ^ᵣ η
  const : Q ≤ n ^ᵣ η
  log : 1 + Real.log n ≤ n ^ᵣ η

/-- The only threshold. -/
theorem exists_large {η : ℝ} (hη : 0 < η) (Q : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Large η Q n := by
  have h₁ : Filter.Tendsto (fun n : ℕ => n ^ᵣ η) .atTop .atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have h₂ := ((isLittleO_log_rpow_atTop hη).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h : ∀ᶠ n : ℕ in .atTop, Large η Q n := by
    filter_upwards [h₁.eventually_ge_atTop (max Q 2), h₂, Filter.eventually_ge_atTop 1] with n hn hl h1
    have hx : (2 : ℝ) ≤ n ^ᵣ η := (le_max_right _ _).trans hn
    refine ⟨hη, h1, hx, (le_max_left _ _).trans hn, ?_⟩
    simp only [Function.comp, Real.norm_eq_abs] at hl
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n ^ᵣ η)] at hl
    linarith [le_abs_self (Real.log n)]
  exact Filter.eventually_atTop.mp h

namespace Large

variable {n : ℕ} {η Q a b c C X Y : ℝ}

theorem mono_right (h : Large η Q n) {η' Q' : ℝ} (hη : η ≤ η') (hQ : Q' ≤ Q) : Large η' Q' n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h.one
  have hle : n ^ᵣ η ≤ n ^ᵣ η' := Real.rpow_le_rpow_of_exponent_le h1 hη
  exact ⟨h.eta.trans_le hη, h.one, h.two.trans hle, (hQ.trans h.const).trans hle, h.log.trans hle⟩

variable (h : Large η Q n)
include h

theorem one_le : (1 : ℝ) ≤ n := by exact_mod_cast h.one

theorem n_pos : (0 : ℝ) < n := zero_lt_one.trans_le h.one_le

theorem pos (a : ℝ) : 0 < n ^ᵣ a := Real.rpow_pos_of_pos h.n_pos a

theorem log_nonneg : 0 ≤ Real.log n := Real.log_nonneg h.one_le

/-! ### Rewriting products of powers as one power -/

theorem self : (n : ℝ) = n ^ᵣ 1 := (Real.rpow_one _).symm

theorem mul (a b : ℝ) : n ^ᵣ a * n ^ᵣ b = n ^ᵣ (a + b) := (Real.rpow_add h.n_pos a b).symm

theorem div (a b : ℝ) : n ^ᵣ a / n ^ᵣ b = n ^ᵣ (a - b) := (Real.rpow_sub h.n_pos a b).symm

theorem inv (a : ℝ) : (n ^ᵣ a)⁻¹ = n ^ᵣ (-a) := (Real.rpow_neg h.n_pos.le a).symm

theorem pow (a : ℝ) (k : ℕ) : (n ^ᵣ a) ^ k = n ^ᵣ (k * a) := by
  rw [mul_comm, Real.rpow_mul h.n_pos.le, Real.rpow_natCast]

theorem npow (k : ℕ) : (n : ℝ) ^ k = n ^ᵣ k := (Real.rpow_natCast _ _).symm

/-! ### Comparing -/

theorem mono (hab : a ≤ b) : n ^ᵣ a ≤ n ^ᵣ b := Real.rpow_le_rpow_of_exponent_le h.one_le hab

theorem one_le_pow (ha : 0 ≤ a) : 1 ≤ n ^ᵣ a := Real.one_le_rpow h.one_le ha

theorem pow_le_one (ha : a ≤ 0) : n ^ᵣ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.one_le ha

/-- A constant costs `η`. -/
theorem const_le (hC : C ≤ Q) (hb : η ≤ b) : C ≤ n ^ᵣ b := (hC.trans h.const).trans (h.mono hb)

theorem absorb (hC : C ≤ Q) (hab : a + η ≤ b) : C * n ^ᵣ a ≤ n ^ᵣ b :=
  calc C * n ^ᵣ a ≤ n ^ᵣ η * n ^ᵣ a := mul_le_mul_of_nonneg_right (hC.trans h.const) (h.pos a).le
    _ = n ^ᵣ (η + a) := h.mul _ _
    _ ≤ n ^ᵣ b := h.mono (by linarith)

/-- A power with a negative exponent is below every fixed positive constant. -/
theorem le_inv_const (hC : C ≤ Q) (hC0 : 0 < C) (ha : a + η ≤ 0) : n ^ᵣ a ≤ C⁻¹ := by
  rw [le_inv_comm₀ (h.pos a) hC0, h.inv]
  exact h.const_le hC (by linarith)

/-- The `k`-th power of the logarithm costs `k * η`. -/
theorem log_pow_le (k : ℕ) (hb : k * η ≤ b) : (1 + Real.log n) ^ k ≤ n ^ᵣ b := by
  have := h.log_nonneg
  calc (1 + Real.log n) ^ k ≤ (n ^ᵣ η) ^ k := by gcongr; exact h.log
    _ = n ^ᵣ (k * η) := h.pow _ _
    _ ≤ n ^ᵣ b := h.mono hb

/-! ### Upper bounds: `X ≤ n ^ᵣ a` -/

theorem le_mul (hX : X ≤ n ^ᵣ a) (hY : Y ≤ n ^ᵣ b) (hY0 : 0 ≤ Y) (hc : a + b ≤ c) : X * Y ≤ n ^ᵣ c :=
  calc X * Y ≤ n ^ᵣ a * n ^ᵣ b := mul_le_mul hX hY hY0 (h.pos a).le
    _ = n ^ᵣ (a + b) := h.mul _ _
    _ ≤ n ^ᵣ c := h.mono hc

theorem le_const_mul (hC : C ≤ Q) (hX : X ≤ n ^ᵣ a) (hX0 : 0 ≤ X) (hc : a + η ≤ c) : C * X ≤ n ^ᵣ c :=
  h.le_mul (hC.trans h.const) hX hX0 (by linarith)

theorem le_mul_const (hC : C ≤ Q) (hX : X ≤ n ^ᵣ a) (hX0 : 0 ≤ X) (hc : a + η ≤ c) : X * C ≤ n ^ᵣ c :=
  mul_comm X C ▸ h.le_const_mul hC hX hX0 hc

theorem le_add (hX : X ≤ n ^ᵣ a) (hY : Y ≤ n ^ᵣ b) (ha : a + η ≤ c) (hb : b + η ≤ c) : X + Y ≤ n ^ᵣ c := by
  have h1 : n ^ᵣ a ≤ n ^ᵣ (c - η) := h.mono (by linarith)
  have h2 : n ^ᵣ b ≤ n ^ᵣ (c - η) := h.mono (by linarith)
  have h3 : 2 * n ^ᵣ (c - η) ≤ n ^ᵣ η * n ^ᵣ (c - η) := mul_le_mul_of_nonneg_right h.two (h.pos _).le
  rw [h.mul, add_sub_cancel] at h3
  linarith

theorem le_pow (k : ℕ) (hX : X ≤ n ^ᵣ a) (hX0 : 0 ≤ X) (hc : k * a ≤ c) : X ^ k ≤ n ^ᵣ c :=
  calc X ^ k ≤ (n ^ᵣ a) ^ k := by gcongr
    _ = n ^ᵣ (k * a) := h.pow _ _
    _ ≤ n ^ᵣ c := h.mono hc

theorem le_div (hX : X ≤ n ^ᵣ a) (hY : n ^ᵣ b ≤ Y) (hc : a - b ≤ c) : X / Y ≤ n ^ᵣ c :=
  calc X / Y ≤ n ^ᵣ a / n ^ᵣ b := div_le_div₀ (h.pos a).le hX (h.pos b) hY
    _ = n ^ᵣ (a - b) := h.div _ _
    _ ≤ n ^ᵣ c := h.mono hc

theorem le_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hs : (#s : ℝ) ≤ n ^ᵣ b) (hf : ∀ i ∈ s, f i ≤ n ^ᵣ a)
    (hc : a + b ≤ c) : ∑ i ∈ s, f i ≤ n ^ᵣ c :=
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, n ^ᵣ a := sum_le_sum hf
    _ = #s * n ^ᵣ a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n ^ᵣ c := h.le_mul hs le_rfl (h.pos a).le (by linarith)

/-- A sum with a bounded number of terms. -/
theorem le_sum_const {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hs : (#s : ℝ) ≤ Q) (hf : ∀ i ∈ s, f i ≤ n ^ᵣ a)
    (hc : a + η ≤ c) : ∑ i ∈ s, f i ≤ n ^ᵣ c :=
  h.le_sum (hs.trans h.const) hf hc

theorem le_ceil (hX : X ≤ n ^ᵣ a) (ha : 0 ≤ a) (hc : a + η ≤ c) : (⌈X⌉₊ : ℝ) ≤ n ^ᵣ c := by
  have h1 : (⌈X⌉₊ : ℝ) ≤ ⌈n ^ᵣ a⌉₊ := by exact_mod_cast Nat.ceil_mono hX
  have h2 := (Nat.ceil_lt_add_one (h.pos a).le).le
  exact h1.trans (h2.trans (h.le_add le_rfl (h.one_le_pow ha) hc hc))

theorem le_floor (hX : X ≤ n ^ᵣ a) (hX0 : 0 ≤ X) (hc : a ≤ c) : (⌊X⌋₊ : ℝ) ≤ n ^ᵣ c :=
  ((Nat.floor_le hX0).trans hX).trans (h.mono hc)

/-! ### Lower bounds: `n ^ᵣ a ≤ X` -/

theorem ge_mul (hX : n ^ᵣ a ≤ X) (hY : n ^ᵣ b ≤ Y) (hc : c ≤ a + b) : n ^ᵣ c ≤ X * Y :=
  calc n ^ᵣ c ≤ n ^ᵣ (a + b) := h.mono hc
    _ = n ^ᵣ a * n ^ᵣ b := (h.mul _ _).symm
    _ ≤ X * Y := mul_le_mul hX hY (h.pos b).le ((h.pos a).le.trans hX)

/-- A positive constant `C` with `C⁻¹ ≤ Q` costs `η`. -/
theorem ge_const (hC : C⁻¹ ≤ Q) (hC0 : 0 < C) (hc : c + η ≤ 0) : n ^ᵣ c ≤ C := by
  simpa using h.le_inv_const hC (inv_pos.mpr hC0) hc

theorem ge_const_mul (hC : C⁻¹ ≤ Q) (hC0 : 0 < C) (hX : n ^ᵣ a ≤ X) (hc : c + η ≤ a) : n ^ᵣ c ≤ C * X :=
  h.ge_mul (h.ge_const hC hC0 (c := -η) (by linarith)) hX (by linarith)

theorem ge_pow (k : ℕ) (hX : n ^ᵣ a ≤ X) (hc : c ≤ k * a) : n ^ᵣ c ≤ X ^ k :=
  calc n ^ᵣ c ≤ n ^ᵣ (k * a) := h.mono hc
    _ = (n ^ᵣ a) ^ k := (h.pow _ _).symm
    _ ≤ X ^ k := by have := (h.pos a).le; gcongr

theorem ge_div (hX : n ^ᵣ a ≤ X) (hY : Y ≤ n ^ᵣ b) (hY0 : 0 < Y) (hc : c ≤ a - b) : n ^ᵣ c ≤ X / Y :=
  calc n ^ᵣ c ≤ n ^ᵣ (a - b) := h.mono hc
    _ = n ^ᵣ a / n ^ᵣ b := (h.div _ _).symm
    _ ≤ X / Y := div_le_div₀ ((h.pos a).le.trans hX) hX hY0 hY

/-- A strictly smaller power may be subtracted. -/
theorem ge_sub (hX : n ^ᵣ a ≤ X) (hY : Y ≤ n ^ᵣ b) (hb : b + η ≤ a) (hc : c + η ≤ a) : n ^ᵣ c ≤ X - Y := by
  have := h.le_add (le_refl (n ^ᵣ c)) hY hc hb
  linarith

theorem ge_ceil (hX : n ^ᵣ a ≤ X) (hc : c ≤ a) : n ^ᵣ c ≤ (⌈X⌉₊ : ℝ) :=
  ((h.mono hc).trans hX).trans (Nat.le_ceil X)

theorem ge_floor (hX : n ^ᵣ a ≤ X) (ha : η ≤ a) (hc : c + η ≤ a) : n ^ᵣ c ≤ (⌊X⌋₊ : ℝ) := by
  have h1 := h.le_add (le_refl (n ^ᵣ c)) (h.one_le_pow le_rfl) hc (by linarith)
  have h2 := Nat.lt_floor_add_one X
  linarith

end Large

end Duplex.Scales
