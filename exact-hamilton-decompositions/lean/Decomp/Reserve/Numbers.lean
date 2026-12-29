module

public import Decomp.Reserve.Build
public import Decomp.Reserve.Combine
public import Decomp.Reserve.RestSector

@[expose] public section

/-!
# The numbers

All the degrees are explicit functions of the scale `n`. `numbers`: for large `n` all the numerical conditions hold together.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Reserve

open Finset Filter Topology Decomp.Sector Decomp.Place

noncomputable section

/-- The integer part of a power. -/
def fl (n : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ) ^ x⌋₊

/-- The exponent of the degrees at the `j`-th decisive transition. -/
def ex (κ : ℝ) (T : ℕ) (j : ℕ) : ℝ := (1 - 4 * κ) - j * ((1 - 4 * κ - κ / 10) / T)

def kk (κ : ℝ) (T n : ℕ) (j : Fin T) : ℕ := fl n (ex κ T j)

def fdd (κ : ℝ) (T n : ℕ) (j : Fin T) : ℕ := 2 * 3 ^ (j : ℕ) * kk κ T n j

/-- The degree of `D`. -/
def hh' (δ₀ κ : ℝ) (n : ℕ) : ℕ := fl n (1 - δ₀ / 4) + 2 * fl n (1 - 4 * κ)

def bb (δ₀ βb : ℝ) (n : ℕ) : ℕ := fl n (1 - δ₀ / 2 - βb)
def pp' (δ₀ : ℝ) (n : ℕ) : ℕ := fl n (1 - δ₀ / 2)
def qq (δ₀ : ℝ) (n : ℕ) : ℕ := fl n (1 - δ₀)

/-- The inequalities between the exponents. -/
structure Exps (a δ₀ βb κ δ₃ : ℝ) (T : ℕ) : Prop where
  a0 : 0 < a
  a1 : a ≤ 1 / 4
  d0 : 0 < δ₀
  d1 : δ₀ ≤ 1 / 4
  b0 : 0 < βb
  b1 : 8 * βb < δ₀
  k0 : 0 < κ
  k1 : 64 * κ < δ₀
  k2 : κ < a4 a / 4
  T0 : 0 < T
  T1 : 1 / (T : ℝ) < δ₃

/-- What the main theorem needs about the remaining degree. -/
structure NumD (δ δ₀ βb κ : ℝ) (n : ℕ) : Prop where
  q0 : 0 < qq δ₀ n
  r : 128 * (hh' δ₀ κ n + bb δ₀ βb n) ≤ n
  q1 : 2 * qq δ₀ n + 1 ≤ n - 2 * (hh' δ₀ κ n + bb δ₀ βb n)
  low : (n : ℝ) * (n : ℝ) ^ (-δ) ≤ 2 * qq δ₀ n

lemma fl_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : (fl n x : ℝ) ≤ (n : ℝ) ^ x := Nat.floor_le (rpow_pos hn x).le

lemma fl_ge {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : (n : ℝ) ^ x ≤ 2 * fl n x := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ x := Real.one_le_rpow (by exact_mod_cast hn) hx
  have h2 : (1 : ℝ) ≤ fl n x := by exact_mod_cast (Nat.one_le_floor_iff _).2 h1
  have h3 := Nat.lt_floor_add_one ((n : ℝ) ^ x)
  unfold fl at h2 ⊢
  linarith

lemma ex_step {κ : ℝ} {T : ℕ} (j : ℕ) : ex κ T (j + 1) = ex κ T j - (1 - 4 * κ - κ / 10) / T := by unfold ex; push_cast; ring

lemma ex_top {κ : ℝ} {T : ℕ} (hT : 0 < T) : ex κ T T = κ / 10 := by
  have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold ex; field_simp; ring

lemma ex_low {κ : ℝ} {T : ℕ} (hT : 0 < T) (hκ : 5 * κ < 1) {j : ℕ} (hj : j ≤ T) : κ / 10 ≤ ex κ T j := by
  rw [← ex_top hT]
  unfold ex
  have h1 : (j : ℝ) ≤ T := by exact_mod_cast hj
  have h2 : 0 ≤ (1 - 4 * κ - κ / 10) / T := div_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right h1 h2]

/-- The asymptotic conditions. -/
structure Big (a δ₀ βb κ δ₃ : ℝ) (T n : ℕ) : Prop where
  n2 : 2 ≤ n
  x1 : 12 * 3 ^ T ≤ (n : ℝ) ^ ((1 - 4 * κ - κ / 10) / T)
  x2 : 12 * 3 ^ T ≤ (n : ℝ) ^ (δ₃ - (1 - 4 * κ - κ / 10) / T)
  x3 : 80 * (n : ℝ) ^ (1 - δ₀ / 2 + δ₀ / 8) ≤ (n : ℝ) ^ (1 - δ₀ / 4)
  x4 : 36 * (n : ℝ) ^ (1 - 4 * κ) ≤ (n : ℝ) ^ (1 - 2 * κ)
  x5 : 30 * 3 ^ T * (n : ℝ) ^ κ ≤ (n : ℝ) ^ (a4 a / 4)
  x6 : 2 * (n : ℝ) ^ (1 - δ₀ / 2 + δ₀ / 8) ≤ (n : ℝ) ^ (1 - 2 * κ)
  x7 : 3 ^ T * (n : ℝ) ^ κ ≤ n
  x8 : 2 * (n : ℝ) ^ (κ / 11) ≤ (n : ℝ) ^ (κ / 10)
  x9 : 2 * (n : ℝ) ^ (1 - 4 * κ) ≤ (n : ℝ) ^ (1 - 3 * κ)
  x10 : 4 * (n : ℝ) ^ (1 - δ₀ / 2 - βb) ≤ (n : ℝ) ^ (1 - δ₀ / 2)
  x11 : 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 2)
  x12 : 512 * (n : ℝ) ^ (1 - 4 * κ) ≤ n
  x13 : 8 * (n : ℝ) ^ (1 - δ₀) ≤ n
  x14 : 8 ≤ (n : ℝ) ^ (1 - δ₀ / 2 - βb)
  x15 : 8 ≤ (n : ℝ) ^ (1 - 4 * κ)

lemma Exps.eta {a δ₀ βb κ δ₃ : ℝ} {T : ℕ} (E : Exps a δ₀ βb κ δ₃ T) : 0 < (1 - 4 * κ - κ / 10) / T ∧ (1 - 4 * κ - κ / 10) / T < δ₃ := by
  have T0 : (0 : ℝ) < T := by exact_mod_cast E.T0
  have := E.k1; have := E.d1; have := E.k0
  exact ⟨div_pos (by linarith) T0, lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) T0.le) E.T1⟩

lemma big_ev {a δ₀ βb κ δ₃ : ℝ} {T : ℕ} (E : Exps a δ₀ βb κ δ₃ T) : ∀ᶠ n in atTop, Big a δ₀ βb κ δ₃ T n := by
  obtain ⟨η0, η1⟩ := E.eta
  obtain ⟨ha, ha1, hd, hd1, hb, hb1, hk, hk1, hk2, hT, hT1⟩ := E
  filter_upwards [eventually_ge_atTop 2, ev_ge (12 * 3 ^ T) η0, ev_ge (12 * 3 ^ T) (sub_pos.2 η1), ev_pow 80 (show 1 - δ₀ / 2 + δ₀ / 8 < 1 - δ₀ / 4 by linarith),
    ev_pow 36 (show 1 - 4 * κ < 1 - 2 * κ by linarith), ev_pow (30 * 3 ^ T) hk2, ev_pow 2 (show 1 - δ₀ / 2 + δ₀ / 8 < 1 - 2 * κ by linarith),
    ev_pow (3 ^ T) (show κ < 1 by linarith), ev_pow 2 (show κ / 11 < κ / 10 by linarith), ev_pow 2 (show 1 - 4 * κ < 1 - 3 * κ by linarith),
    ev_pow 4 (show 1 - δ₀ / 2 - βb < 1 - δ₀ / 2 by linarith), ev_pow 2 (show (1 / 2 : ℝ) < 1 - δ₀ / 2 by linarith), ev_pow 512 (show 1 - 4 * κ < 1 by linarith),
    ev_pow 8 (show 1 - δ₀ < 1 by linarith), ev_ge 8 (show 0 < 1 - δ₀ / 2 - βb by linarith), ev_ge 8 (show 0 < 1 - 4 * κ by linarith)]
    with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rw [Real.rpow_one] at h8 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- The values of the degrees, up to constant factors. -/
structure Vals (δ₀ βb κ δ₃ : ℝ) (T n : ℕ) : Prop where
  H1 : (fl n (1 - δ₀ / 4) : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 4)
  K1 : (fl n (1 - 4 * κ) : ℝ) ≤ (n : ℝ) ^ (1 - 4 * κ)
  K2 : (n : ℝ) ^ (1 - 4 * κ) ≤ 2 * fl n (1 - 4 * κ)
  B1 : (bb δ₀ βb n : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 2 - βb)
  B2 : (n : ℝ) ^ (1 - δ₀ / 2 - βb) ≤ 2 * bb δ₀ βb n
  P1 : (pp' δ₀ n : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 2)
  P2 : (n : ℝ) ^ (1 - δ₀ / 2) ≤ 2 * pp' δ₀ n
  Q1 : (qq δ₀ n : ℝ) ≤ (n : ℝ) ^ (1 - δ₀)
  Q2 : (n : ℝ) ^ (1 - δ₀) ≤ 2 * qq δ₀ n
  hup : (hh' δ₀ κ n : ℝ) ≤ 3 * (n : ℝ) ^ (1 - 4 * κ)
  bup : (bb δ₀ βb n : ℝ) ≤ (n : ℝ) ^ (1 - 4 * κ)
  H2 : 2 ≤ fl n (1 - δ₀ / 4)
  k4 : 4 ≤ fl n (1 - 4 * κ)
  b4 : 4 ≤ bb δ₀ βb n
  pg : (pp' δ₀ n : ℝ) * (n : ℝ) ^ (δ₀ / 8) ≤ (n : ℝ) ^ (1 - δ₀ / 2 + δ₀ / 8)
  pH' : (40 : ℝ) * (pp' δ₀ n * (n : ℝ) ^ (δ₀ / 8)) ≤ fl n (1 - δ₀ / 4)
  pH : pp' δ₀ n ≤ fl n (1 - δ₀ / 4)
  qb : qq δ₀ n ≤ bb δ₀ βb n
  qbp : qq δ₀ n + bb δ₀ βb n ≤ pp' δ₀ n
  fd0 : ∀ j : Fin T, (j : ℕ) = 0 → fdd κ T n j = 2 * fl n (1 - 4 * κ)
  fdu : ∀ j : Fin T, (fdd κ T n j : ℝ) ≤ 2 * 3 ^ T * (n : ℝ) ^ ex κ T j
  fdl : ∀ j : Fin T, (n : ℝ) ^ ex κ T j ≤ fdd κ T n j
  fdle : ∀ j : Fin T, fdd κ T n j ≤ 2 * fl n (1 - 4 * κ)
  step : ∀ j : ℕ, (n : ℝ) ^ ex κ T (j + 1) * (12 * 3 ^ T) ≤ (n : ℝ) ^ ex κ T j
  step' : ∀ j : ℕ, (n : ℝ) ^ ex κ T j * (n : ℝ) ^ (-δ₃) * (12 * 3 ^ T) ≤ (n : ℝ) ^ ex κ T (j + 1)

lemma exc {a δ₀ βb κ δ₃ : ℝ} {T : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (j : ℕ) : ex κ T j ≤ 1 - 4 * κ := by
  unfold ex
  have : (0 : ℝ) ≤ j * ((1 - 4 * κ - κ / 10) / T) := mul_nonneg (Nat.cast_nonneg _) E.eta.1.le
  linarith

lemma vals {a δ₀ βb κ δ₃ : ℝ} {T n : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (X : Big a δ₀ βb κ δ₃ T n) : Vals δ₀ βb κ δ₃ T n := by
  have ec := exc E
  obtain ⟨ha, ha1, hd, hd1, hb, hb1, hk, hk1, hk2, hT, hT1⟩ := E
  have n1 : 1 ≤ n := by have := X.n2; omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  have mon : ∀ {x y : ℝ}, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y := fun h => rpow_mono n1 h
  have t1 : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
  have x14 := X.x14
  have x15 := X.x15
  have H1 : (fl n (1 - δ₀ / 4) : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 4) := fl_le n1 _
  have H2 : (n : ℝ) ^ (1 - δ₀ / 4) ≤ 2 * fl n (1 - δ₀ / 4) := fl_ge n1 (by linarith)
  have K1 : (fl n (1 - 4 * κ) : ℝ) ≤ (n : ℝ) ^ (1 - 4 * κ) := fl_le n1 _
  have K2 : (n : ℝ) ^ (1 - 4 * κ) ≤ 2 * fl n (1 - 4 * κ) := fl_ge n1 (by linarith)
  have B1 : (bb δ₀ βb n : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 2 - βb) := fl_le n1 _
  have B2 : (n : ℝ) ^ (1 - δ₀ / 2 - βb) ≤ 2 * bb δ₀ βb n := fl_ge n1 (by linarith)
  have P1 : (pp' δ₀ n : ℝ) ≤ (n : ℝ) ^ (1 - δ₀ / 2) := fl_le n1 _
  have P2 : (n : ℝ) ^ (1 - δ₀ / 2) ≤ 2 * pp' δ₀ n := fl_ge n1 (by linarith)
  have Q1 : (qq δ₀ n : ℝ) ≤ (n : ℝ) ^ (1 - δ₀) := fl_le n1 _
  have Q2 : (n : ℝ) ^ (1 - δ₀) ≤ 2 * qq δ₀ n := fl_ge n1 (by linarith)
  have m1 : (n : ℝ) ^ (1 - δ₀ / 4) ≤ (n : ℝ) ^ (1 - 4 * κ) := mon (by linarith)
  have m2 : (n : ℝ) ^ (1 - δ₀ / 2 - βb) ≤ (n : ℝ) ^ (1 - 4 * κ) := mon (by linarith)
  have m3 : (n : ℝ) ^ (1 - δ₀) ≤ (n : ℝ) ^ (1 - δ₀ / 2 - βb) := mon (by linarith)
  have m4 : (n : ℝ) ^ (1 - δ₀ / 2 - βb) ≤ (n : ℝ) ^ (1 - δ₀ / 4) := mon (by linarith)
  have gpos : (1 : ℝ) ≤ (n : ℝ) ^ (δ₀ / 8) := Real.one_le_rpow r1 (by linarith)
  have pg : (pp' δ₀ n : ℝ) * (n : ℝ) ^ (δ₀ / 8) ≤ (n : ℝ) ^ (1 - δ₀ / 2 + δ₀ / 8) := by
    rw [← rpow_mul_rpow n1]; exact mul_le_mul_of_nonneg_right P1 (pos _).le
  have pH' : (40 : ℝ) * (pp' δ₀ n * (n : ℝ) ^ (δ₀ / 8)) ≤ fl n (1 - δ₀ / 4) := by have := X.x3; linarith
  have qb : qq δ₀ n ≤ bb δ₀ βb n := Nat.floor_le_floor m3
  have fdu : ∀ j : Fin T, (fdd κ T n j : ℝ) ≤ 2 * 3 ^ T * (n : ℝ) ^ ex κ T j := fun j => by
    have h1 : (3 : ℝ) ^ (j : ℕ) ≤ 3 ^ T := pow_le_pow_right₀ (by norm_num) j.2.le
    have h2 : (kk κ T n j : ℝ) ≤ (n : ℝ) ^ ex κ T j := fl_le n1 _
    unfold fdd; push_cast
    exact mul_le_mul (by linarith) h2 (Nat.cast_nonneg _) (by positivity)
  have fd0 : ∀ j : Fin T, (j : ℕ) = 0 → fdd κ T n j = 2 * fl n (1 - 4 * κ) := fun j hj => by
    have : ex κ T j = 1 - 4 * κ := by unfold ex; rw [hj]; simp
    unfold fdd kk; rw [this, hj]; ring
  have step : ∀ j : ℕ, (n : ℝ) ^ ex κ T (j + 1) * (12 * 3 ^ T) ≤ (n : ℝ) ^ ex κ T j := fun j => by
    refine (mul_le_mul_of_nonneg_left X.x1 (pos _).le).trans (le_of_eq ?_)
    rw [rpow_mul_rpow n1, ex_step]; congr 1; ring
  refine ⟨H1, K1, K2, B1, B2, P1, P2, Q1, Q2, ?_, B1.trans m2, ?_, ?_, ?_, pg, pH', ?_, qb, ?_, fd0, fdu, fun j => ?_, fun j => ?_, step, fun j => ?_⟩
  · unfold hh'; push_cast; linarith
  · have : (2 : ℝ) ≤ fl n (1 - δ₀ / 4) := by linarith
    exact_mod_cast this
  · have : (4 : ℝ) ≤ fl n (1 - 4 * κ) := by linarith
    exact_mod_cast this
  · have : (4 : ℝ) ≤ bb δ₀ βb n := by linarith
    exact_mod_cast this
  · have h1 : (pp' δ₀ n : ℝ) ≤ pp' δ₀ n * (n : ℝ) ^ (δ₀ / 8) := le_mul_of_one_le_right (Nat.cast_nonneg _) gpos
    have h2 : (pp' δ₀ n : ℝ) ≤ fl n (1 - δ₀ / 4) := by have := (Nat.cast_nonneg (α := ℝ) (pp' δ₀ n)); linarith
    exact_mod_cast h2
  · have h1 : (qq δ₀ n : ℝ) ≤ bb δ₀ βb n := by exact_mod_cast qb
    have h3 := X.x10
    have h2 : (qq δ₀ n + bb δ₀ βb n : ℝ) ≤ pp' δ₀ n := by linarith
    exact_mod_cast h2
  · have h1 : (1 : ℝ) ≤ 3 ^ (j : ℕ) := one_le_pow₀ (by norm_num)
    have h2 : (n : ℝ) ^ ex κ T j ≤ 2 * kk κ T n j := fl_ge n1 ((by linarith : (0 : ℝ) ≤ κ / 10).trans (ex_low hT (by linarith) j.2.le))
    have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (kk κ T n j))
    unfold fdd; push_cast
    linarith
  · rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
    · exact (fd0 j h).le
    · obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
      have h1 := fdu j
      have h2 := step i
      rw [← hi] at h2
      have h3 := mon (ec i)
      have h4 : (fdd κ T n j : ℝ) ≤ ((2 * fl n (1 - 4 * κ) : ℕ) : ℝ) := by
        push_cast
        have := mul_pos (pos (ex κ T j)) (show (0 : ℝ) < 3 ^ T by positivity)
        linarith
      exact_mod_cast h4
  · refine (mul_le_mul_of_nonneg_left X.x2 (mul_pos (pos _) (pos _)).le).trans (le_of_eq ?_)
    rw [rpow_mul_rpow n1, rpow_mul_rpow n1, ex_step]; congr 1; ring

lemma numD {a δ δ₀ βb κ δ₃ : ℝ} {T n : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (hδ : δ₀ ≤ δ) (X : Big a δ₀ βb κ δ₃ T n) (A : Vals δ₀ βb κ δ₃ T n) : NumD δ δ₀ βb κ n := by
  have n1 : 1 ≤ n := by have := X.n2; omega
  have p := rpow_pos n1 (1 - 4 * κ)
  have p' := rpow_pos n1 (1 - δ₀)
  have h1 : 128 * (hh' δ₀ κ n + bb δ₀ βb n) ≤ n := by
    have h1 : ((128 * (hh' δ₀ κ n + bb δ₀ βb n) : ℕ) : ℝ) ≤ n := by
      have := A.hup; have := A.bup; have := X.x12
      push_cast; linarith
    exact_mod_cast h1
  have h2 : 8 * qq δ₀ n ≤ n := by
    have h2 : ((8 * qq δ₀ n : ℕ) : ℝ) ≤ n := by
      have := A.Q1; have := X.x13
      push_cast; linarith
    exact_mod_cast h2
  have h3 := A.b4
  refine ⟨?_, h1, by omega, ?_⟩
  · have : (0 : ℝ) < qq δ₀ n := by have := A.Q2; linarith
    exact_mod_cast this
  · refine le_trans (le_of_eq ?_) ((rpow_mono n1 (show 1 - δ ≤ 1 - δ₀ by linarith)).trans A.Q2)
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [rpow_mul_rpow n1]; congr 1

lemma numS {a δ₀ βb κ δ₃ : ℝ} {T n M : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (X : Big a δ₀ βb κ δ₃ T n) (A : Vals δ₀ βb κ δ₃ T n) {L : Layout T} (S : Sizes L a κ n M) (hM : (n : ℝ) ^ (3 : ℕ) ≤ M) :
    NumS L a κ (δ₀ / 8) n (hh' δ₀ κ n) (bb δ₀ βb n) (pp' δ₀ n) (fdd κ T n) (kk κ T n) := by
  have ec := exc E
  obtain ⟨ha, ha1, hd, hd1, hb, hb1, hk, hk1, hk2, hT, hT1⟩ := E
  have n1 : 1 ≤ n := by have := X.n2; omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have nr : (0 : ℝ) < n := by linarith
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  have mon : ∀ {x y : ℝ}, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y := fun h => rpow_mono n1 h
  have one : (n : ℝ) ^ (1 : ℝ) = n := Real.rpow_one _
  have pc := pos (1 - 4 * κ)
  have m00 : 0 < m0 n κ := pos _
  have m0e : m0 n κ = (n : ℝ) ^ (1 - 2 * κ) := rfl
  have tb := S.defect.trans X.x5
  have wdH : ∀ s, fl n (1 - δ₀ / 4) ≤ wd L (hh' δ₀ κ n) (fdd κ T n) s ∧ wd L (hh' δ₀ κ n) (fdd κ T n) s ≤ hh' δ₀ κ n := by
    intro s
    have h4 := A.k4
    unfold wd hh'
    split_ifs with h1 h2
    · have := A.fdle ⟨s, h1⟩; omega
    · omega
    · omega
  have small6 : ∀ x : ℝ, x ≤ 3 * (n : ℝ) ^ (1 - 4 * κ) → x * (2 / m0 n κ) ≤ 1 / 6 := fun x hx => by
    have := X.x4
    rw [← mul_div_assoc, div_le_iff₀ m00, m0e]; linarith
  refine ⟨fun s _ => A.H2.trans (wdH s).1, fun s _ => small6 _ ?_, by have := A.b4; omega, small6 _ (by have := A.bup; linarith), tb, ?_, ?_, fun s _ => ?_, ?_, fun j => ?_, fun j => ?_, fun j => rfl, ?_, ?_⟩
  · have : ((wd L (hh' δ₀ κ n) (fdd κ T n) s : ℕ) : ℝ) ≤ hh' δ₀ κ n := by exact_mod_cast (wdH s).2
    exact this.trans A.hup
  · exact A.P1.trans ((mon (show 1 - δ₀ / 2 ≤ 1 by linarith)).trans one.le)
  · have h1 := A.pg; have h2 := X.x6
    rw [← mul_div_assoc, div_le_one m00, m0e]; linarith
  · have h1 : (fl n (1 - δ₀ / 4) : ℝ) ≤ ((wd L (hh' δ₀ κ n) (fdd κ T n) s : ℕ) : ℝ) := by exact_mod_cast (wdH s).1
    have h2 := A.pH'
    linarith
  · -- there is room for the skips
    have h2 : (n : ℝ) ^ (3 : ℕ) ≤ n * (30 * L.u) := by
      calc (n : ℝ) ^ (3 : ℕ) ≤ 30 * 3 ^ T * (n : ℝ) ^ κ * L.u := hM.trans S.uM
        _ = (3 ^ T * (n : ℝ) ^ κ) * (30 * L.u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right X.x7 (by positivity)
    have h3 : (n : ℝ) * n ≤ 30 * L.u := by
      have : (n : ℝ) ^ (3 : ℕ) = n * (n * n) := by ring
      rw [this] at h2; exact le_of_mul_le_mul_left h2 nr
    have h4 : (hh' δ₀ κ n + bb δ₀ βb n : ℝ) ≤ n := by have := A.hup; have := A.bup; have := X.x12; linarith
    have h5 : (L.t : ℝ) ≤ n := by
      refine tb.trans ((mon ?_).trans one.le)
      have : a4 a ≤ 1 / 2 / 16 := min_le_right _ _
      linarith
    have h6 : (((hh' δ₀ κ n + bb δ₀ βb n) * L.t : ℕ) : ℝ) ≤ ((30 * L.u : ℕ) : ℝ) := by
      push_cast
      exact (mul_le_mul h4 h5 (Nat.cast_nonneg _) nr.le).trans h3
    exact_mod_cast h6
  · have h1 : (n : ℝ) ^ ex κ T j ≤ 2 * kk κ T n j := fl_ge n1 ((by linarith : (0 : ℝ) ≤ κ / 10).trans (ex_low hT (by linarith) j.2.le))
    have h2 := mon (ex_low hT (show 5 * κ < 1 by linarith) j.2.le)
    have h3 := X.x8
    linarith
  · have h1 : (kk κ T n j : ℝ) ≤ (n : ℝ) ^ ex κ T j := fl_le n1 _
    have h2 := mon (ec j)
    have h3 := X.x9
    rw [← mul_div_assoc, div_le_iff₀ m00, m0e, rpow_mul_rpow n1, show -κ + (1 - 2 * κ) = 1 - 3 * κ by ring]
    linarith
  · exact Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)
  · exact Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)

lemma numA {a δ₀ βb κ δ₃ : ℝ} {T n M cU : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (X : Big a δ₀ βb κ δ₃ T n) (A : Vals δ₀ βb κ δ₃ T n) {L : Layout T} (S : Sizes L a κ n M) (hU : cU ≤ 2 * L.t) (a₂ : ℝ) :
    NumA a₂ βb κ (400 * 3 ^ T) n (L.K * 3 ^ T) cU L.t (qq δ₀ n) (bb δ₀ βb n) (pp' δ₀ n) (hh' δ₀ κ n) := by
  have n1 : 1 ≤ n := by have := X.n2; omega
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  have hd := E.d0
  have t1 : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
  have tP : (0 : ℝ) < 3 ^ T := by linarith
  have tk := mul_pos tP (pos κ)
  have h2 : ((qq δ₀ n + bb δ₀ βb n : ℕ) : ℝ) = qq δ₀ n + bb δ₀ βb n := by push_cast; rfl
  have h3 : (qq δ₀ n : ℝ) ≤ bb δ₀ βb n := by exact_mod_cast A.qb
  have h4 := Nat.cast_nonneg (α := ℝ) (qq δ₀ n)
  have h5 := Nat.cast_nonneg (α := ℝ) (bb δ₀ βb n)
  have tb := S.defect
  refine ⟨A.qb, A.qbp, ?_, ?_, A.P1.trans (rpow_mono n1 (by linarith)), ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · have := A.pH; unfold hh'; omega
  · have := X.x11; have := A.P2; linarith
  · have h1 : (n : ℝ) ^ (-βb) * pp' δ₀ n ≤ (n : ℝ) ^ (1 - δ₀ / 2 - βb) := by
      refine (mul_le_mul_of_nonneg_left A.P1 (pos _).le).trans (le_of_eq ?_)
      rw [rpow_mul_rpow n1]; congr 1; ring
    have h6 := A.B2
    have h7 : (qq δ₀ n + bb δ₀ βb n : ℝ) ≤ 3 ^ T * (qq δ₀ n + bb δ₀ βb n) := le_mul_of_one_le_left (by linarith) t1
    rw [h2, mul_assoc, inv_mul_le_iff₀ (by positivity)]
    linarith
  · have h1 : (n : ℝ) ^ (1 - δ₀ / 2 - βb) ≤ (n : ℝ) ^ (-βb) * (2 * pp' δ₀ n) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left A.P2 (pos _).le)
      rw [rpow_mul_rpow n1]; congr 1; ring
    have h6 := A.B1
    have h8 : 0 ≤ (n : ℝ) ^ (-βb) * pp' δ₀ n := mul_nonneg (pos _).le (Nat.cast_nonneg _)
    have h7 : (n : ℝ) ^ (-βb) * pp' δ₀ n ≤ 3 ^ T * ((n : ℝ) ^ (-βb) * pp' δ₀ n) := le_mul_of_one_le_left h8 t1
    rw [h2, mul_assoc]
    linarith
  · push_cast
    have := mul_le_mul_of_nonneg_right S.Khigh tP.le
    linarith
  · have h1 : (cU : ℝ) ≤ 2 * L.t := by exact_mod_cast hU
    linarith
  · linarith

/-- The numbers of the colours, up to constant factors. -/
lemma hhf_bounds {a δ₀ βb κ δ₃ : ℝ} {T n : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (X : Big a δ₀ βb κ δ₃ T n) (A : Vals δ₀ βb κ δ₃ T n) {w r : ℕ} (hw : w ≤ fl n (1 - δ₀ / 4)) (hr : r = fl n (κ / 10)) :
    ∀ j ≤ T, (n : ℝ) ^ ex κ T j ≤ 2 * hhf (hh' δ₀ κ n) w r (fdd κ T n) j ∧ (hhf (hh' δ₀ κ n) w r (fdd κ T n) j : ℝ) ≤ 3 * 3 ^ T * (n : ℝ) ^ ex κ T j := by
  have n1 : 1 ≤ n := by have := X.n2; omega
  have hk := E.k0
  have hT := E.T0
  have t1 : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
  intro j hj
  have pj := rpow_pos n1 (ex κ T j)
  have pj' : (n : ℝ) ^ ex κ T j ≤ 3 ^ T * (n : ℝ) ^ ex κ T j := le_mul_of_one_le_left pj.le t1
  rcases Nat.eq_zero_or_pos j with rfl | h
  · have h3 : ex κ T 0 = 1 - 4 * κ := by unfold ex; simp
    rw [hhf_zero, h3]
    rw [h3] at pj pj'
    have h1 : 2 * fl n (1 - 4 * κ) ≤ hh' δ₀ κ n - w := by unfold hh'; omega
    have h2 : ((2 * fl n (1 - 4 * κ) : ℕ) : ℝ) ≤ ((hh' δ₀ κ n - w : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : ((hh' δ₀ κ n - w : ℕ) : ℝ) ≤ hh' δ₀ κ n := by exact_mod_cast Nat.sub_le _ _
    push_cast at h2
    have := A.K2; have := A.hup
    constructor <;> linarith
  · rcases hj.lt_or_eq with h1 | rfl
    · have h2 := hhf_mid (hh' δ₀ κ n) w r (fdd κ T n) ⟨j, h1⟩ (by simp only; omega)
      simp only at h2
      rw [h2]
      have h3 := A.fdl ⟨j, h1⟩
      have h4 := A.fdu ⟨j, h1⟩
      simp only at h3 h4
      constructor <;> linarith
    · rw [hhf_top _ _ _ _ hT, hr]
      have h5 : ex κ j j = κ / 10 := ex_top hT
      rw [h5] at pj pj' ⊢
      have h3 := fl_ge n1 (show 0 ≤ κ / 10 by linarith)
      have h4 := fl_le n1 (κ / 10)
      constructor <;> linarith

lemma numB {a δ₀ βb κ δ₃ : ℝ} {T n : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (X : Big a δ₀ βb κ δ₃ T n) (A : Vals δ₀ βb κ δ₃ T n) {w r : ℕ} (hw : w ≤ fl n (1 - δ₀ / 4)) (hr : r = fl n (κ / 10)) :
    NumB (hh' δ₀ κ n) w r (fdd κ T n) ∧ NumC (hh' δ₀ κ n) w r (fdd κ T n) (δ₀ / 8) δ₃ n := by
  have bd := hhf_bounds E X A hw hr
  have n1 : 1 ≤ n := by have := X.n2; omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have pos : ∀ x : ℝ, 0 < (n : ℝ) ^ x := rpow_pos n1
  have hk := E.k0
  have hT := E.T0
  have t1 : (1 : ℝ) ≤ 3 ^ T := one_le_pow₀ (by norm_num)
  have tP : (0 : ℝ) < 3 ^ T := by linarith
  refine ⟨⟨fun j => ?_, ?_, fun j hj => ?_, ?_⟩, ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩⟩
  · have := A.fdle j; unfold hh'; omega
  · have := A.k4; unfold hh'; omega
  · have h1 := (bd (j + 1) hj).2
    have h2 := (bd j hj.le).1
    have h3 := A.step j
    have h4 : (hhf (hh' δ₀ κ n) w r (fdd κ T n) (j + 1) : ℝ) ≤ hhf (hh' δ₀ κ n) w r (fdd κ T n) j := by
      have := mul_pos tP (pos (ex κ T (j + 1)))
      linarith
    exact_mod_cast h4
  · have h1 := (bd T le_rfl).2
    have h2 := (bd (T - 1) (by omega)).1
    have h3 := A.step (T - 1)
    rw [Nat.sub_add_cancel hT] at h3
    rw [hhf_top _ _ _ _ hT] at h1
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ ex κ T T := Real.one_le_rpow r1 (by rw [ex_top hT]; linarith)
    have h6 : (1 : ℝ) ≤ 3 ^ T * (n : ℝ) ^ ex κ T T := one_le_mul_of_one_le_of_one_le t1 h5
    have h4 : ((r + 2 : ℕ) : ℝ) ≤ hhf (hh' δ₀ κ n) w r (fdd κ T n) (T - 1) := by push_cast; linarith
    exact_mod_cast h4
  · have h1 := (bd j hj.le).2
    have h2 := (bd (j + 1) hj).1
    have h3 := A.step' j
    have h4 := mul_le_mul_of_nonneg_right h1 (pos (-δ₃)).le
    have h5 := mul_pos tP (mul_pos (pos (ex κ T j)) (pos (-δ₃)))
    linarith
  · have h1 := fl_ge n1 (show 0 ≤ κ / 10 by linarith)
    have : (0 : ℝ) < r := by have := pos (κ / 10); rw [hr]; linarith
    exact_mod_cast this
  · have e1 := A.fd0 j hj
    have e2 : hh' δ₀ κ n - fdd κ T n j - w = fl n (1 - δ₀ / 4) - w := by rw [e1]; unfold hh'; omega
    rw [e2, e1]
    have h1 : ((fl n (1 - δ₀ / 4) - w : ℕ) : ℝ) ≤ fl n (1 - δ₀ / 4) := by exact_mod_cast Nat.sub_le _ _
    have h2 : (n : ℝ) ^ (1 - δ₀ / 4) ≤ (n : ℝ) ^ (-(δ₀ / 8)) * (n : ℝ) ^ (1 - 4 * κ) := by
      rw [rpow_mul_rpow n1]; exact rpow_mono n1 (by have := E.k1; linarith)
    have h3 : (n : ℝ) ^ (1 - 4 * κ) ≤ ((2 * fl n (1 - 4 * κ) : ℕ) : ℝ) + ((fl n (1 - δ₀ / 4) - w : ℕ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) (fl n (1 - δ₀ / 4) - w); have := A.K2; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (pos (-(δ₀ / 8))).le
    have h5 := A.H1
    linarith

theorem numbers {a δ δ₀ βb κ δ₃ : ℝ} {T : ℕ} (E : Exps a δ₀ βb κ δ₃ T) (hδ : δ₀ ≤ δ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, NumD δ δ₀ βb κ n ∧
    ∀ (L : Layout T) (M : ℕ) (e : ℕ) (z₀ : Word T) (cU : ℕ), Sizes L a κ n M → (n : ℝ) ^ (3 : ℕ) ≤ M → Geo L e z₀ → cU ≤ 2 * L.t →
      NumS L a κ (δ₀ / 8) n (hh' δ₀ κ n) (bb δ₀ βb n) (pp' δ₀ n) (fdd κ T n) (kk κ T n) ∧
      NumA (min (a4 a / 2) (δ₀ / 8 / 16)) βb κ (400 * 3 ^ T) n (L.K * 3 ^ T) cU L.t (qq δ₀ n) (bb δ₀ βb n) (pp' δ₀ n) (hh' δ₀ κ n) ∧
      NumB (hh' δ₀ κ n) (pp' δ₀ n - (qq δ₀ n + bb δ₀ βb n)) L.r (fdd κ T n) ∧
      NumC (hh' δ₀ κ n) (pp' δ₀ n - (qq δ₀ n + bb δ₀ βb n)) L.r (fdd κ T n) (δ₀ / 8) δ₃ n := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.1 (big_ev E)
  refine ⟨n₀, fun n hn => ?_⟩
  have X := h₀ n hn
  have A := vals E X
  refine ⟨numD E hδ X A, fun L M e z₀ cU S hM _ hU => ⟨numS E X A S hM, numA E X A S hU _, numB E X A ((Nat.sub_le _ _).trans A.pH) S.r⟩⟩

end

end Decomp.Reserve
