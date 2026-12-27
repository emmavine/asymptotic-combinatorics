module

public import HamBip.Cmp.Weight

/-!
# The main part of the weight, computation of its mean

`first_order`: `p^e (1 - ϰ (1/j - 1/n) + O(j⁻²))` with `j = 2 m`, `p = j / n`, for both parities of `n`.
-/

@[expose] public section

namespace HamBip.Cmp

open Finset Equiv
open LatinSeq (Bip IsPartial Pat inj IsCopy cherries)
open LatinSeq.Compare (Fac Em Dpairs main_terms card_Dpairs)
open OneFactorizations.Sequential (Del card_supersets Del_nonneg Del_antitone Del_le_pow Del_expand)
open scoped Classical

noncomputable section

/-- The probabilities that two edges have the same colour. -/
def pr2 (n t : ℝ) : ℝ := ((n * (n - 1)) * (2 * n - t) - n * ((2 * n - t) - n)) / ((n * (n - 1)) * (n * (n - 1)))
def pr1 (n t : ℝ) : ℝ := ((2 * n - t) - n) / (n * (n - 1))

theorem pr_near {n t l : ℝ} (hn : 12 ≤ n) (h : t + 2 * l = n) (ht : t = 0 ∨ t = 1) :
    |pr2 n t - 1 / (l - 1)| ≤ 40 / n ^ 2 ∧ |pr1 n t - 1 / (l - 1) / 2| ≤ 40 / n ^ 2 := by
  have n0 : 0 < n := by linarith
  have n1 : 0 < n - 1 := by linarith
  have hl : l = (n - t) / 2 := by linarith
  have a1 : n / 2 ≤ n - 1 := by linarith
  have a2 : n / 2 ≤ n - 2 := by linarith
  have a3 : n / 2 ≤ n - 3 := by linarith
  have n2 : 0 < n - 2 := by linarith
  have n3 : 0 < n - 3 := by linarith
  have key : ∀ {x A B : ℝ}, x = -(A / B) → 0 ≤ A → 0 < B → A * n ^ 2 ≤ 40 * B → |x| ≤ 40 / n ^ 2 := by
    intro x A B hx hA hB h
    rw [hx, abs_neg, abs_of_nonneg (div_nonneg hA hB.le), div_le_div_iff₀ hB (by positivity)]; exact h
  rcases ht with rfl | rfl
  · have e : l - 1 = (n - 2) / 2 := by rw [hl]; ring
    rw [e]
    constructor
    · refine key (A := 3 * n - 4) (B := (n - 1) ^ 2 * (n - 2)) ?_ (by linarith) (by positivity) ?_
      · unfold pr2; field_simp; ring
      · have : (n / 2) ^ 2 * (n / 2) ≤ (n - 1) ^ 2 * (n - 2) := mul_le_mul (pow_le_pow_left₀ (by positivity) a1 2) a2 (by positivity) (by positivity)
        nlinarith [pow_pos n0 3, pow_pos n0 2]
    · refine key (A := 1) (B := (n - 1) * (n - 2)) ?_ (by norm_num) (by positivity) ?_
      · unfold pr1; field_simp; ring
      · have : (n / 2) * (n / 2) ≤ (n - 1) * (n - 2) := mul_le_mul a1 a2 (by positivity) (by positivity)
        nlinarith
  · have e : l - 1 = (n - 3) / 2 := by rw [hl]; ring
    rw [e]
    have b : (n / 2) * n ≤ (n - 3) * n := mul_le_mul_of_nonneg_right a3 n0.le
    constructor
    · refine key (A := 6) (B := (n - 3) * n) ?_ (by norm_num) (by positivity) (by nlinarith)
      unfold pr2; field_simp; ring
    · refine key (A := 3) (B := (n - 3) * n) ?_ (by norm_num) (by positivity) (by nlinarith)
      unfold pr1; field_simp; ring

/-- The constant. -/
def K1 (e : ℝ) : ℝ := 29 * e ^ 6 + 40 * e ^ 2 + 7 * e ^ 5

/-- With `q = m / L`. -/
theorem order_q {n t L m e : ℕ} (hn : 12 ≤ n) (h : t + 2 * L = n) (ht : t ≤ 1) (he : 1 ≤ e) (hm : 2 * e + 4 ≤ m) (hmL : m ≤ L) {D κ : ℝ}
    (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hDκ : D / 2 + κ = (e.choose 2 : ℝ)) :
    |Del L m e * (1 - e * t / n) + (D * pr2 n t + 2 * κ * pr1 n t) / 2 * (Del L m (e - 1) - Del L m e) -
        ((m : ℝ) / L) ^ e * (1 - κ / 2 * (1 / m - 1 / L) - e * t / n)| ≤ K1 e / (m : ℝ) ^ 2 * ((m : ℝ) / L) ^ e := by
  have : NeZero L := ⟨by omega⟩
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mL : (m : ℝ) ≤ L := by exact_mod_cast hmL
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have Ln : (L : ℝ) ≤ n := by exact_mod_cast (by omega : L ≤ n)
  have e1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have t1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ch : ((e.choose 2 : ℕ) : ℝ) ≤ (e : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow e 2
  set q : ℝ := (m : ℝ) / L with hq
  have q0 : 0 < q := div_pos m0 L0
  set Q : ℝ := q ^ e with hQ
  have Q0 : 0 < Q := pow_pos q0 _
  set θ := Del L m e with hθ
  set θ' := Del L m (e - 1) with hθ'
  -- the main terms
  have A := main_terms (d := L) (j := m) (e := e) he hm hmL (D := D / 2 + κ / 2) (ι := κ / 2) (by positivity) (by linarith) (by rw [← hDκ]; ring)
  rw [← hθ, ← hθ', ← hq, ← hQ] at A
  -- the correction of the probabilities
  obtain ⟨P2, P1⟩ := pr_near (n := n) (t := t) (l := L) (by exact_mod_cast hn) (by exact_mod_cast h)
    (by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp)
  have a1 : 0 ≤ θ' - θ := sub_nonneg.2 (Del_antitone (d := L) hmL (Nat.sub_le e 1))
  have a2 : θ' - θ ≤ Q * (n / m) := by
    have x1 : θ' ≤ q ^ (e - 1) := Del_le_pow hmL (by omega) (e - 1) (by omega)
    have x2 : 0 ≤ θ := Del_nonneg _ _ _
    have x3 : Q = q ^ (e - 1) * q := by rw [hQ, ← pow_succ, Nat.sub_add_cancel he]
    have x4 : 1 ≤ q * (n / m) := by
      rw [hq, div_mul_div_comm, mul_comm (L : ℝ), le_div_iff₀ (mul_pos m0 L0), one_mul]
      exact mul_le_mul_of_nonneg_left Ln m0.le
    calc θ' - θ ≤ q ^ (e - 1) := by linarith
      _ = q ^ (e - 1) * 1 := (mul_one _).symm
      _ ≤ q ^ (e - 1) * (q * (n / m)) := mul_le_mul_of_nonneg_left x4 (pow_pos q0 _).le
      _ = _ := by rw [x3]; ring
  set δ₂ := pr2 n t - 1 / ((L : ℝ) - 1) with hδ₂
  set δ₁ := pr1 n t - 1 / ((L : ℝ) - 1) / 2 with hδ₁
  have B : |(D * δ₂ + 2 * κ * δ₁) / 2 * (θ' - θ)| ≤ 40 * (e : ℝ) ^ 2 / (m : ℝ) ^ 2 * Q := by
    rw [abs_mul, abs_of_nonneg a1]
    have b1 : |(D * δ₂ + 2 * κ * δ₁) / 2| ≤ (e : ℝ) ^ 2 * (40 / (n : ℝ) ^ 2) := by
      have x : (D * δ₂ + 2 * κ * δ₁) / 2 = D / 2 * δ₂ + κ * δ₁ := by ring
      rw [x]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (by positivity : 0 ≤ D / 2)]
      calc D / 2 * |δ₂| + κ * |δ₁| ≤ D / 2 * (40 / (n : ℝ) ^ 2) + κ * (40 / (n : ℝ) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left P2 (by positivity)) (mul_le_mul_of_nonneg_left P1 hκ)
        _ = (D / 2 + κ) * (40 / (n : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hDκ]; exact ch) (by positivity)
    refine (mul_le_mul b1 a2 a1 (by positivity)).trans ?_
    have : (e : ℝ) ^ 2 * (40 / (n : ℝ) ^ 2) * (Q * (n / m)) = 40 * (e : ℝ) ^ 2 * Q * (1 / (n * m)) := by field_simp
    rw [this, div_mul_eq_mul_div, div_eq_mul_one_div (40 * (e : ℝ) ^ 2 * Q)]
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
    rw [_root_.sq]; exact mul_le_mul_of_nonneg_right mn m0.le
  -- the size of `θ`
  obtain ⟨r, hr, -, -, hrb⟩ := Del_expand (d := L) (j := m) (i := e) he le_rfl hm hmL
  rw [← hθ, ← hq, ← hQ] at hr
  have r1 : |r - 1| ≤ 7 * (e : ℝ) ^ 4 / m := by
    have d0 : 0 ≤ 1 / (m : ℝ) - 1 / L := sub_nonneg.2 (one_div_le_one_div_of_le m0 mL)
    have d1 : 1 / (m : ℝ) - 1 / L ≤ 1 / m := sub_le_self _ (by positivity)
    have x1 : ((e.choose 2 : ℕ) : ℝ) * (1 / (m : ℝ) - 1 / L) ≤ (e : ℝ) ^ 4 / m := by
      refine (mul_le_mul ch d1 d0 (by positivity)).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ e1 (by norm_num)) m0.le
    have x2 : 0 ≤ ((e.choose 2 : ℕ) : ℝ) * (1 / (m : ℝ) - 1 / L) := mul_nonneg (Nat.cast_nonneg _) d0
    have x3 : 6 * (e : ℝ) ^ 4 / (m : ℝ) ^ 2 ≤ 6 * (e : ℝ) ^ 4 / m := by
      refine div_le_div_of_nonneg_left (by positivity) m0 ?_
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have x4 : 7 * (e : ℝ) ^ 4 / m = 6 * (e : ℝ) ^ 4 / m + (e : ℝ) ^ 4 / m := by ring
    have x5 : 0 ≤ (e : ℝ) ^ 4 / m := by positivity
    rw [abs_le] at hrb ⊢
    constructor <;> linarith
  have G : |Q * (r - 1) * (e * t / n)| ≤ 7 * (e : ℝ) ^ 5 / (m : ℝ) ^ 2 * Q := by
    rw [abs_mul, abs_mul, abs_of_pos Q0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ e * t / n)]
    have x : (e : ℝ) * t / n ≤ e / m := by
      refine div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) t1) m0 mn
    calc Q * |r - 1| * (e * t / n) ≤ Q * (7 * (e : ℝ) ^ 4 / m) * (e / m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left r1 Q0.le) x (by positivity) (by positivity)
      _ = _ := by field_simp
  have id : θ * (1 - e * t / n) + (D * pr2 n t + 2 * κ * pr1 n t) / 2 * (θ' - θ) - Q * (1 - κ / 2 * (1 / m - 1 / L) - e * t / n) =
      (θ + (D / 2 + κ / 2) / ((L : ℝ) - 1) * (θ' - θ) - Q * (1 - κ / 2 * (1 / m - 1 / L))) + (D * δ₂ + 2 * κ * δ₁) / 2 * (θ' - θ) -
        Q * (r - 1) * (e * t / n) := by
    rw [hδ₂, hδ₁, hr]; ring
  rw [id]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add A B)) G).trans (le_of_eq ?_))
  unfold K1; ring

/-- The constant of `first_order`. -/
def K2 (e κ : ℝ) (k : ℕ) : ℝ := K1 e * 4 ^ k + (κ + e * κ + e ^ 2 + (e ^ 2 * 4 ^ k + e) * (1 + κ + e))

/-- **The main part.** -/
theorem first_order {n t L m e : ℕ} (hn : 12 ≤ n) (h : t + 2 * L = n) (ht : t ≤ 1) (he : 1 ≤ e) (hm : 2 * e + 4 ≤ m) (hmL : m ≤ L) {D κ : ℝ}
    (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hDκ : D / 2 + κ = (e.choose 2 : ℝ)) :
    |Del L m e * (1 - e * t / n) + (D * pr2 n t + 2 * κ * pr1 n t) / 2 * (Del L m (e - 1) - Del L m e) -
        (2 * m / n : ℝ) ^ e * (1 - κ * (1 / (2 * m) - 1 / n))| ≤ K2 e κ e / (m : ℝ) ^ 2 * (2 * m / n : ℝ) ^ e := by
  have B := order_q hn h ht he hm hmL hD hκ hDκ
  set M := Del L m e * (1 - e * t / n) + (D * pr2 n t + 2 * κ * pr1 n t) / 2 * (Del L m (e - 1) - Del L m e) with hM
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mL : (m : ℝ) ≤ L := by exact_mod_cast hmL
  have mn : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
  have e1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have t1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hh : (t : ℝ) + 2 * L = n := by exact_mod_cast h
  set u : ℝ := 1 / (m : ℝ) ^ 2 with hu
  have u0 : 0 < u := by positivity
  set p : ℝ := 2 * m / n with hp
  have p0 : 0 < p := by positivity
  set s : ℝ := n / (2 * L) with hs
  have qe : (m : ℝ) / L = p * s := by rw [hp, hs]; field_simp
  have s1 : s - 1 = t / (2 * L) := by rw [hs, ← hh]; field_simp; ring
  have s2 : 0 ≤ s - 1 := by rw [s1]; positivity
  have s3 : s - 1 ≤ 1 / m := by
    rw [s1]; exact div_le_div₀ zero_le_one t1 m0 (by linarith)
  have s4 : s ≤ 4 := by
    have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one m0]; exact m1
    linarith
  -- the power of `s`
  set y : ℝ := e * t / n with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ e / m := div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) t1) m0 mn
  have gap : 0 ≤ (t : ℝ) / (2 * L) - t / n ∧ (t : ℝ) / (2 * L) - t / n ≤ u := by
    have x : (t : ℝ) / (2 * L) - t / n = t * t / (2 * L * n) := by rw [← hh]; field_simp; ring
    rw [x]
    refine ⟨by positivity, ?_⟩
    rw [hu]
    refine div_le_div₀ zero_le_one (by nlinarith) (by positivity) ?_
    rw [_root_.sq]
    exact mul_le_mul (by linarith) mn m0.le (by positivity)
  set r₁ : ℝ := s ^ e - 1 - y with hr₁
  have R1 : |r₁| ≤ ((e : ℝ) ^ 2 * 4 ^ e + e) * u := by
    have x := Const.pow_taylor (x := 1) (y := s) zero_le_one (by norm_num) (by linarith) s4 e
    rw [one_pow, one_pow, mul_one] at x
    have x2 : (s - 1) ^ 2 ≤ u := by
      calc (s - 1) ^ 2 ≤ (1 / m) ^ 2 := pow_le_pow_left₀ s2 s3 2
        _ = u := by rw [hu, div_pow, one_pow]
    have x3 : r₁ = (s ^ e - 1 - e * (s - 1)) + e * ((t : ℝ) / (2 * L) - t / n) := by rw [hr₁, hy, s1]; ring
    rw [x3]
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (x.trans (mul_le_mul_of_nonneg_left x2 (by positivity))) ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) gap.1)]
    exact mul_le_mul_of_nonneg_left gap.2 (by positivity)
  -- the two second order quantities
  set z : ℝ := κ / 2 * (1 / m - 1 / L) with hz
  set z₀ : ℝ := κ * (1 / (2 * m) - 1 / n) with hz₀
  have z0 : 0 ≤ z := mul_nonneg (by positivity) (sub_nonneg.2 (one_div_le_one_div_of_le m0 mL))
  have z1 : z ≤ κ / m := by
    have : (0 : ℝ) ≤ 1 / L := by positivity
    have : (0 : ℝ) ≤ 1 / m := by positivity
    calc z ≤ κ / 2 * (2 * (1 / m)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have z2 : |z₀ - z| ≤ κ * u := by
    have x : (1 : ℝ) / (2 * L) - 1 / n = t / (2 * L * n) := by rw [← hh]; field_simp; ring
    have x1 : z₀ - z = κ * (t / (2 * L * n)) := by rw [← x, hz₀, hz]; field_simp; ring
    rw [x1, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    rw [hu]
    refine div_le_div₀ zero_le_one t1 (by positivity) ?_
    rw [_root_.sq]
    exact mul_le_mul (by linarith) mn m0.le (by positivity)
  have inv : (1 : ℝ) / m * (1 / m) = u := by rw [hu]; field_simp
  have F : |s ^ e * (1 - z - y) - (1 - z₀)| ≤ (κ + e * κ + e ^ 2 + (e ^ 2 * 4 ^ e + e) * (1 + κ + e)) * u := by
    have x : s ^ e * (1 - z - y) - (1 - z₀) = (z₀ - z) - y * z - y * y + r₁ * (1 - z - y) := by rw [hr₁]; ring
    have x1 : |y * z| ≤ e * κ * u := by
      rw [abs_of_nonneg (mul_nonneg y0 z0)]
      calc y * z ≤ (e / m) * (κ / m) := mul_le_mul y1 z1 z0 (by positivity)
        _ = e * κ * (1 / m * (1 / m)) := by ring
        _ = _ := by rw [inv]
    have x2 : |y * y| ≤ (e : ℝ) ^ 2 * u := by
      rw [abs_of_nonneg (mul_nonneg y0 y0)]
      calc y * y ≤ (e / m) * (e / m) := mul_le_mul y1 y1 y0 (by positivity)
        _ = (e : ℝ) ^ 2 * (1 / m * (1 / m)) := by ring
        _ = _ := by rw [inv]
    have x3 : |1 - z - y| ≤ 1 + κ + e := by
      have w1 : κ / m ≤ κ := div_le_self hκ m1
      have w2 : (e : ℝ) / m ≤ e := div_le_self (by positivity) m1
      rw [abs_le]; constructor <;> linarith
    have x4 : |r₁ * (1 - z - y)| ≤ ((e : ℝ) ^ 2 * 4 ^ e + e) * u * (1 + κ + e) := by
      rw [abs_mul]; exact mul_le_mul R1 x3 (abs_nonneg _) (by positivity)
    rw [x]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add z2 x1)) x2)) x4).trans (le_of_eq ?_))
    ring
  have K10 : 0 ≤ K1 e := by unfold K1; positivity
  have pe : 0 < p ^ e := pow_pos p0 _
  have se : s ^ e ≤ 4 ^ e := pow_le_pow_left₀ (by linarith) s4 _
  have se0 : 0 ≤ s ^ e := pow_nonneg (by linarith) _
  rw [qe, mul_pow] at B
  have id : M - p ^ e * (1 - z₀) = (M - p ^ e * s ^ e * (1 - z - y)) + p ^ e * (s ^ e * (1 - z - y) - (1 - z₀)) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  have B' : |M - p ^ e * s ^ e * (1 - z - y)| ≤ K1 e * 4 ^ e * u * p ^ e := by
    refine B.trans ?_
    calc K1 e / (m : ℝ) ^ 2 * (p ^ e * s ^ e) = K1 e * u * p ^ e * s ^ e := by rw [hu]; ring
      _ ≤ K1 e * u * p ^ e * 4 ^ e := mul_le_mul_of_nonneg_left se (by positivity)
      _ = _ := by ring
  rw [abs_mul, abs_of_pos pe]
  refine (add_le_add B' (mul_le_mul_of_nonneg_left F pe.le)).trans (le_of_eq ?_)
  unfold K2
  rw [hu]; ring

end

end HamBip.Cmp
