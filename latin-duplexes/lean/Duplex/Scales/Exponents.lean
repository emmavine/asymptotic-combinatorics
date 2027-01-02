module

public import Duplex.Scales.Basic

@[expose] public section

/-!
# The exponents of the construction

All the exponents are functions of two numbers: the loss of degree `σ` and the step `Δ`.
The file gives the linear relations between them, in a form which `linarith` uses, and the three sets of values.
-/

namespace Duplex.Scales
open Finset

/-- The two free parameters. The natural number `N₀` is given by the analytic part, before all exponents. -/
structure Exps where
  N₀ : ℕ
  σ : ℝ
  Δ : ℝ
  pos : 0 < Δ
  small : Δ ≤ 1 / 10 ^ 8
  loss : 10 ^ 5 * Δ ≤ σ
  order : N₀ * Δ ≤ 1

namespace Exps

noncomputable section

variable (E : Exps)

def s₀ : ℝ := E.Δ / 10 ^ 6
def b : ℝ := E.s₀ / 10 ^ 6
def ε : ℝ := E.b / 100
def γ : ℝ := E.b / 10 ^ 5
def l : ℝ := E.γ / 10 ^ 4
def u : ℝ := E.l / 100
/-- Number of reductions of the set of centres which cannot all happen. -/
def cuts : ℕ := ⌈2 / E.l⌉₊
def p : ℝ := E.u / 100 / 4 ^ ⌈5 / E.l⌉₊

/-- The exponent of the layer `i`. -/
def s (i : ℕ) : ℝ := min (E.s₀ + i * E.b) 0.34
/-- The index of the last layer. -/
def top : ℕ := ⌈(0.34 - E.s₀) / E.b⌉₊

/-- All the linear relations. Use the tactic `expo E`. -/
theorem rel : 0 < E.p ∧ 100 * E.p ≤ E.u ∧ E.l = 100 * E.u ∧ E.γ = 10 ^ 4 * E.l ∧ E.b = 10 ^ 5 * E.γ ∧
    E.b = 100 * E.ε ∧ E.s₀ = 10 ^ 6 * E.b ∧ E.Δ = 10 ^ 6 * E.s₀ ∧ 10 ^ 5 * E.Δ ≤ E.σ ∧ E.Δ ≤ 1 / 10 ^ 8 := by
  have h1 : 0 < E.u := by
    have := E.pos
    unfold u l γ b s₀; positivity
  have h4 : (1 : ℝ) ≤ 4 ^ ⌈5 / E.l⌉₊ := one_le_pow₀ (by norm_num)
  refine ⟨by unfold p; positivity, ?_, by unfold u; ring, by unfold l; ring, by unfold γ; ring, by unfold ε; ring,
    by unfold b; ring, by unfold s₀; ring, E.loss, E.small⟩
  have : E.p ≤ E.u / 100 := div_le_self (by positivity) h4
  linarith

/-- Proves a linear inequality between the exponents of `E`, from the relations and the context. -/
macro "expo " E:term:max : tactic =>
  `(tactic| (have hrel := Exps.rel $E; obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hrel; (try push_cast); linarith))

theorem l_pos : 0 < E.l := by expo E
theorem b_pos : 0 < E.b := by expo E

/-! ### Powers of four -/

theorem cuts_le : E.cuts + 3 ≤ ⌈5 / E.l⌉₊ := by
  have hl := E.l_pos
  have h1 : E.l ≤ 1 / 2 := by expo E
  have h2 : (E.cuts : ℝ) < 2 / E.l + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 := Nat.le_ceil (5 / E.l)
  have h4 : 4 ≤ 3 / E.l + 0 := by rw [add_zero, le_div_iff₀ hl]; linarith
  have h5 : 5 / E.l = 2 / E.l + 3 / E.l := by ring
  have h6 : (E.cuts : ℝ) + 3 < ⌈5 / E.l⌉₊ := by linarith
  exact_mod_cast h6.le

/-- The form with two more steps of room. -/
theorem four_pow_le {j : ℕ} (hj : j ≤ E.cuts + 3) : 4 ^ j * E.p ≤ E.u / 100 := by
  have h1 : (4 : ℝ) ^ j ≤ 4 ^ ⌈5 / E.l⌉₊ := pow_le_pow_right₀ (by norm_num) (hj.trans E.cuts_le)
  have h2 : (4 : ℝ) ^ ⌈5 / E.l⌉₊ * E.p = E.u / 100 := by unfold p; field_simp
  rw [← h2]
  exact mul_le_mul_of_nonneg_right h1 E.rel.1.le

theorem cuts_mul : 2 ≤ E.cuts * E.l := by
  have := Nat.le_ceil (2 / E.l)
  rwa [div_le_iff₀ E.l_pos] at this

theorem cuts_pos : 0 < E.cuts := Nat.ceil_pos.mpr (div_pos two_pos E.l_pos)

/-- The condition of the analytic part on the sizes of the densities: `n ^ (a * l)` to the power `N₀` is below `n`. -/
theorem l_order {a : ℝ} (ha : a ≤ 10 ^ 6) : a * E.l * E.N₀ < 1 := by
  have hl := E.l_pos
  have h1 : 10 ^ 7 * E.l ≤ E.Δ := by expo E
  have h2 : (0 : ℝ) ≤ E.N₀ := Nat.cast_nonneg _
  have h3 := E.order
  have h4 : 10 ^ 7 * E.l * E.N₀ ≤ 1 := by nlinarith
  have h5 : a * (E.l * E.N₀) ≤ 10 ^ 6 * (E.l * E.N₀) := by gcongr
  have h6 : 0 ≤ E.l * E.N₀ := by positivity
  nlinarith

/-! ### Layers -/

theorem s₀_lt : E.s₀ < 0.34 := by expo E

theorem s_zero : E.s 0 = E.s₀ := by
  have := E.s₀_lt
  simp [s, this.le]

theorem s_le (i : ℕ) : E.s i ≤ 0.34 := min_le_right _ _

theorem le_s (i : ℕ) : E.s₀ ≤ E.s i := by
  have := E.b_pos
  exact le_min (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) E.s₀_lt.le

theorem s_mono : Monotone E.s := fun i j hij => by
  have := E.b_pos
  exact min_le_min_right _ (by gcongr)

theorem s_succ_le (i : ℕ) : E.s (i + 1) ≤ E.s i + E.b := by
  have := E.b_pos
  unfold s
  rw [← min_add_add_right]
  exact min_le_min (by push_cast; linarith) (by linarith)

theorem s_top : E.s E.top = 0.34 := by
  refine min_eq_right ?_
  have := Nat.le_ceil ((0.34 - E.s₀) / E.b)
  rw [div_le_iff₀ E.b_pos] at this
  unfold top
  linarith

/-! ### The three sets of values -/

theorem p_mono {E E' : Exps} (h : E.Δ ≤ E'.Δ) : E.p ≤ E'.p := by
  have hl : E.l ≤ E'.l := by unfold l γ b s₀; gcongr
  have hu : E.u ≤ E'.u := by unfold u; gcongr
  have := E.l_pos
  have hu0 : 0 ≤ E.u := by expo E
  have hc : (4 : ℝ) ^ ⌈5 / E'.l⌉₊ ≤ 4 ^ ⌈5 / E.l⌉₊ := pow_le_pow_right₀ (by norm_num) (by gcongr)
  exact div_le_div₀ (by linarith) (by linarith) (by positivity) hc

/-- The values which follow from a loss of degree `σ`. -/
def ofLoss (N₀ : ℕ) (σ : ℝ) (hσ : 0 < σ) : Exps where
  N₀ := N₀
  σ := σ
  Δ := min (1 / 10 ^ 8) (min (σ / 10 ^ 5) (1 / (N₀ + 1)))
  pos := by positivity
  small := min_le_left _ _
  loss := by
    have := (min_le_right (1 / 10 ^ 8) _).trans (min_le_left (σ / 10 ^ 5) (1 / ((N₀ : ℝ) + 1)))
    linarith
  order := by
    have h1 := (min_le_right (1 / 10 ^ 8) _).trans (min_le_right (σ / 10 ^ 5) (1 / ((N₀ : ℝ) + 1)))
    have h2 : (0 : ℝ) < N₀ + 1 := by positivity
    calc _ ≤ (N₀ : ℝ) * (1 / (N₀ + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one h2]; linarith

/-- First set, for the branch with a prescribed moment. -/
def first (N₀ : ℕ) : Exps := ofLoss N₀ 0.004 (by norm_num)

def ω (N₀ : ℕ) : ℝ := (first N₀).p / 100

theorem ω_pos (N₀ : ℕ) : 0 < ω N₀ := div_pos (first N₀).rel.1 (by norm_num)

/-- Second set, for the two exact branches. -/
def second (N₀ : ℕ) : Exps := ofLoss N₀ (ω N₀ / 20) (div_pos (ω_pos N₀) (by norm_num))

/-- Threshold for the letters with many rare options. -/
def α₀ (N₀ : ℕ) : ℝ := (second N₀).p / 20

/-- Third set, for the free branch without letter with many rare options. -/
def third (N₀ : ℕ) : Exps where
  N₀ := N₀
  σ := ω N₀ / 20
  Δ := α₀ N₀ / 1000
  pos := div_pos (div_pos (second N₀).rel.1 (by norm_num)) (by norm_num)
  small := by
    have h : (second N₀).p ≤ 1 / 10 ^ 8 := by expo (second N₀)
    unfold α₀; linarith [(second N₀).rel.1]
  loss := by
    have h : 10 ^ 5 * (second N₀).p ≤ (second N₀).σ := by expo (second N₀)
    have h' : (second N₀).σ = ω N₀ / 20 := rfl
    unfold α₀; linarith [(second N₀).rel.1]
  order := by
    have h : (second N₀).p ≤ (second N₀).Δ := by expo (second N₀)
    have h' : (N₀ : ℝ) * (second N₀).Δ ≤ 1 := (second N₀).order
    have h0 := (second N₀).rel.1
    unfold α₀
    calc (N₀ : ℝ) * ((second N₀).p / 20 / 1000) ≤ N₀ * (second N₀).Δ := by gcongr; linarith
      _ ≤ 1 := h'

/-- Relations between the sets. -/
theorem sets (N₀ : ℕ) : (first N₀).σ = 0.004 ∧ 100 * ω N₀ = (first N₀).p ∧ (second N₀).σ = ω N₀ / 20 ∧
    20 * α₀ N₀ = (second N₀).p ∧ (third N₀).σ = ω N₀ / 20 ∧ 1000 * (third N₀).Δ = α₀ N₀ ∧
    (second N₀).p < ω N₀ / 20 ∧ (third N₀).p ≤ (second N₀).p ∧ (second N₀).p ≤ (first N₀).p := by
  have h1 : (second N₀).p < (second N₀).σ := by expo (second N₀)
  have h2 : (third N₀).Δ = (second N₀).p / 20 / 1000 := rfl
  have h3 : (third N₀).Δ ≤ (second N₀).Δ := by rw [h2]; expo (second N₀)
  have h4 := (first N₀).rel.1
  refine ⟨rfl, by unfold ω; ring, rfl, by unfold α₀; ring, rfl, by rw [h2]; unfold α₀; ring, h1, p_mono h3, ?_⟩
  have h5 : (second N₀).σ = (first N₀).p / 100 / 20 := rfl
  linarith

/-- The three sets have the number `N₀` of the analytic part. -/
theorem sets_order (N₀ : ℕ) : (first N₀).N₀ = N₀ ∧ (second N₀).N₀ = N₀ ∧ (third N₀).N₀ = N₀ := ⟨rfl, rfl, rfl⟩

/-- One margin and one threshold for the three sets. The constant `Q` may depend on the three sets. -/
theorem exists_threshold (N₀ : ℕ) (Q : ℝ) : ∃ η : ℝ, 0 < η ∧ 10 ^ 6 * η ≤ (third N₀).p ∧
    10 ^ 6 * η ≤ (second N₀).p ∧ 10 ^ 6 * η ≤ (first N₀).p ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, Large η Q n := by
  obtain ⟨-, -, -, -, -, -, -, h1, h2⟩ := sets N₀
  have h0 : 0 < (third N₀).p / 10 ^ 6 := div_pos (third N₀).rel.1 (by norm_num)
  refine ⟨(third N₀).p / 10 ^ 6, h0, by linarith, by linarith, by linarith, exists_large h0 Q⟩

/-! The values are never unfolded outside this file: use `rel`, `sets` and the lemmas on layers. -/

attribute [irreducible] s₀ b ε γ l u p cuts s top ω α₀ ofLoss first second third

end

end Exps

end Duplex.Scales
