module

public import DesignCount.Wick.Expand
public import DesignCount.Wick.Kappa
public import DesignCount.Wick.Projection
public import DesignCount.Triples

@[expose] public section

/-!
# The values of the first two corrections for triples

The sums over blocks are evaluated up to a relative error `O(1/n)`. This proves the two estimates which
imply the explicit formula for triple systems.
-/

namespace DesignCount

open Finset

noncomputable section

variable {n lam : ℕ}

/-- The sum over all blocks of a quantity which is almost constant. -/
theorem rows {n : ℕ} {f : Blocks 3 n → ℝ} {c e : ℝ} (h : ∀ B, |f B - c| ≤ e) :
    |∑ B, f B - Fintype.card (Blocks 3 n) * c| ≤ Fintype.card (Blocks 3 n) * e := by
  have h₁ : ∑ B, f B - Fintype.card (Blocks 3 n) * c = ∑ B, (f B - c) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [h₁]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun B _ => h B).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem card_triples (hn : 12 ≤ n) :
    (Fintype.card (Blocks 3 n) : ℝ) = n * (n - 1) * (n - 2) / 6 := by
  rw [card_blocks]
  have h : ((n.choose 3 : ℕ) : ℝ) * 3 = (n.choose 2 : ℕ) * ((n : ℝ) - 2) := by
    have := Nat.choose_succ_right_eq n 2
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_sub (by omega : 2 ≤ n)]
    exact_mod_cast this
  rw [Nat.cast_choose_two] at h
  linarith

/-- The sums of the powers of the projection. -/
def raw (n : ℕ) (B C : Blocks 3 n) : ℝ := projection 2 3 n B C

/-- All the estimates on the projection, with `D = n - 2`. -/
theorem raw_sums (hn : 12 ≤ n) {D : ℝ} (hD : D = n - 2) :
    |Fintype.card (Blocks 3 n) * (27 / D ^ 3) - 9 / 2| ≤ 15000 / D ∧
    |3 / D * cubeSum (raw n) - 3 / 2| ≤ 15000 / D ∧
    |quartSum (raw n) - 1 / 2| ≤ 15000 / D ∧
    |tri3 (raw n) - 1 / 2| ≤ 15000 / D ∧
    |ring4 (raw n) - 1 / 2| ≤ 15000 / D ∧
    |full4 (raw n) - 1 / 2| ≤ 15000 / D ∧
    |cubeSum (raw n) - ((n : ℝ) + 3) / 2| ≤ 100 / D := by
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hD10 : 10 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have L := local_triples hn
  rw [← hD] at L
  set M : ℝ := ((Fintype.card (Blocks 3 n) : ℕ) : ℝ) with hM
  have hMv : M = (D + 2) * (D + 1) * D / 6 := by rw [hM, card_triples hn, hD]; ring
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  -- sizes
  have m₃ : |M * (6 * (1 / D) ^ 3) - 1| ≤ 4 / D := by
    have : M * (6 * (1 / D) ^ 3) - 1 = (3 * D + 2) / D ^ 2 := by rw [hMv]; field_simp; ring
    rw [this, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hD0]
    nlinarith
  have m₄ : M * (1 / D) ^ 4 ≤ 1 / 3 / D := by
    have : M * (1 / D) ^ 4 = (D + 2) * (D + 1) / 6 / D ^ 3 := by rw [hMv]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) hD0]
    nlinarith [mul_pos hD0 hD0]
  have hi : 0 < 1 / D := by positivity
  have gen : ∀ {X c : ℝ}, 0 ≤ c → c ≤ 42687 → |X - M * (3 * (1 / D) ^ 3)| ≤ M * (c * (1 / D) ^ 4) →
      |X - 1 / 2| ≤ 15000 / D := by
    intro X c hc hc' h
    have h₁ : M * (c * (1 / D) ^ 4) ≤ 42687 * (1 / 3 / D) := by
      calc _ = c * (M * (1 / D) ^ 4) := by ring
        _ ≤ _ := by gcongr
    have h₂ : 42687 * (1 / 3 / D) = 14229 * (1 / D) := by ring
    have h₃ : 4 / D = 4 * (1 / D) := by ring
    have h₄ : 15000 / D = 15000 * (1 / D) := by ring
    rw [h₃] at m₃
    rw [h₄]
    rw [abs_le] at *
    constructor <;> linarith [m₃.1, m₃.2, h.1, h.2]
  have hc := rows (fun B => L.cube_row B)
  refine ⟨?_, ?_, gen (by norm_num) (by norm_num) (rows fun B => L.quart_row B),
    gen (by norm_num) (by norm_num) (rows fun B => L.tri_row B),
    gen (by norm_num) (by norm_num) (rows fun B => L.ring_row B),
    gen (by norm_num) (by norm_num) (rows fun B => L.full_row B), ?_⟩
  · have : M * (27 / D ^ 3) - 9 / 2 = 9 / 2 * (M * (6 * (1 / D) ^ 3) - 1) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num)]
    calc _ ≤ 9 / 2 * (4 / D) := by gcongr
      _ = 18 / D := by ring
      _ ≤ _ := by gcongr; norm_num
  · change |cubeSum (raw n) - M * (3 * (1 / D) ^ 2)| ≤ M * (75 * (1 / D) ^ 3) at hc
    have h₁ : |3 / D * (cubeSum (raw n) - M * (3 * (1 / D) ^ 2))| ≤ 75 / D := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 3 / D * (M * (75 * (1 / D) ^ 3)) := by gcongr
        _ = 225 * (M * (1 / D) ^ 4) := by ring
        _ ≤ 225 * (1 / 3 / D) := by gcongr
        _ = _ := by ring
    have h₂ : 3 / D * (cubeSum (raw n) - M * (3 * (1 / D) ^ 2)) =
        3 / D * cubeSum (raw n) - 3 / 2 * (M * (6 * (1 / D) ^ 3)) := by ring
    rw [h₂] at h₁
    rw [show 4 / D = 4 * (1 / D) by ring] at m₃
    rw [show 75 / D = 75 * (1 / D) by ring] at h₁
    rw [show 15000 / D = 15000 * (1 / D) by ring]
    rw [abs_le] at *
    constructor <;> linarith [m₃.1, m₃.2, h₁.1, h₁.2]
  · have hr : ∀ B : Blocks 3 n, |∑ C, projection 2 3 n B C ^ 3 -
        ((3 / D) ^ 3 + 3 * (D - 1) * ((D - 3) / (D * (D - 1))) ^ 3)| ≤ 144 * (1 / D) ^ 4 := by
      intro B
      have h := L.cube_refined B
      have e : ∑ a : Blocks 2 n, incidence 2 3 n B a *
          ∑ C, incidence 2 3 n C a * projection 2 3 n B C ^ 3 =
          3 * (entryAt n 3 ^ 3 + ((n : ℝ) - 3) * entryAt n 2 ^ 3) := by
        have t : ∑ a : Blocks 2 n, incidence 2 3 n B a = 3 := L.three B
        refine Eq.trans ?_ (congrArg (· * (entryAt n 3 ^ 3 + ((n : ℝ) - 3) * entryAt n 2 ^ 3)) t)
        rw [sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rcases L.bit B a with h | h
        · simp only [h, zero_mul]
        · rw [above_cubes hn B a h]
      rw [e] at h
      have l₃ : entryAt n 3 = 3 / D := by rw [hD]; simp [entryAt]
      have l₂ : entryAt n 2 = (D - 3) / (D * (D - 1)) := by
        rw [hD]; simp only [entryAt]; norm_num; congr 1 <;> ring
      rw [l₃, l₂, show (n : ℝ) - 3 = D - 1 by rw [hD]; ring] at h
      convert h using 2
      ring
    have h := rows hr
    change |cubeSum (raw n) - M * _| ≤ _ at h
    have h₁ : M * (144 * (1 / D) ^ 4) ≤ 48 * (1 / D) := by
      calc _ = 144 * (M * (1 / D) ^ 4) := by ring
        _ ≤ 144 * (1 / 3 / D) := by gcongr
        _ = _ := by ring
    have h₂ : |M * ((3 / D) ^ 3 + 3 * (D - 1) * ((D - 3) / (D * (D - 1))) ^ 3) - ((n : ℝ) + 3) / 2| ≤
        50 * (1 / D) := by
      have hD1 : 0 < D - 1 := by linarith
      have e : M * ((3 / D) ^ 3 + 3 * (D - 1) * ((D - 3) / (D * (D - 1))) ^ 3) - ((n : ℝ) + 3) / 2 =
          ((D + 2) * (D + 1) * (D - 3) ^ 3 + 9 * (D ^ 2 + 3 * D + 2) * (D - 1) ^ 2 -
            (D + 5) * D ^ 2 * (D - 1) ^ 2) / (2 * D ^ 2 * (D - 1) ^ 2) := by
        rw [hMv, show (n : ℝ) + 3 = D + 5 by rw [hD]; ring]
        have := hD1.ne'
        field_simp
        ring
      rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * D ^ 2 * (D - 1) ^ 2), mul_one_div,
        div_le_div_iff₀ (by positivity) hD0]
      obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ D = m + 10 := ⟨D - 10, by linarith, by ring⟩
      have : |(D + 2) * (D + 1) * (D - 3) ^ 3 + 9 * (D ^ 2 + 3 * D + 2) * (D - 1) ^ 2 -
          (D + 5) * D ^ 2 * (D - 1) ^ 2| ≤ 100 * D * (D - 1) ^ 2 := by
        rw [hm, abs_le]
        constructor <;> ring_nf <;>
          nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3, pow_nonneg hm0 4, pow_nonneg hm0 5]
      calc _ ≤ 100 * D * (D - 1) ^ 2 * D := by gcongr
        _ = _ := by ring
    rw [show 100 / D = 100 * (1 / D) by ring]
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, h₂.1, h₂.2]

theorem covar_raw (p : ℝ) : covar 2 3 n p = fun B C => (p * (1 - p))⁻¹ * raw n B C := rfl

theorem covar_regular (hn : 12 ≤ n) (p : ℝ) :
    Regular (covar 2 3 n p) ((p * (1 - p))⁻¹ * (3 / ((n : ℝ) - 2))) (p * (1 - p))⁻¹ := by
  have L := local_triples hn
  refine ⟨fun B C => ?_, fun B => ?_, fun B => ?_, fun B C => ?_⟩
  · exact congrArg _ (L.symm B C)
  · have := L.diag B
    simp only [covar]
    rw [this]; ring
  · simp only [covar, ← mul_sum, projection_line hn, mul_one]
  · simp only [covar]
    have := L.square B C
    calc _ = (p * (1 - p))⁻¹ * (p * (1 - p))⁻¹ *
          ∑ D, projection 2 3 n B D * projection 2 3 n D C := by
          rw [mul_sum]; exact sum_congr rfl fun D _ => by ring
      _ = _ := by rw [this]; ring

/-- Homogeneity of the sums. -/
theorem scaled_sums {κ : Type} [Fintype κ] (w : ℝ) (U : κ → κ → ℝ) :
    cubeSum (fun B C => w * U B C) = w ^ 3 * cubeSum U ∧
    quartSum (fun B C => w * U B C) = w ^ 4 * quartSum U ∧
    tri3 (fun B C => w * U B C) = w ^ 5 * tri3 U ∧
    ring4 (fun B C => w * U B C) = w ^ 6 * ring4 U ∧
    full4 (fun B C => w * U B C) = w ^ 6 * full4 U := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cubeSum; simp only [mul_sum]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => by ring
  · unfold quartSum; simp only [mul_sum]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => by ring
  · unfold tri3; simp only [mul_sum]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ => by ring
  · unfold ring4; simp only [mul_sum]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ =>
      sum_congr rfl fun E _ => by ring
  · unfold full4; simp only [mul_sum]
    exact sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ =>
      sum_congr rfl fun E _ => by ring

theorem variance_le (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

/-- The two corrections, as explicit expressions in the sums of the projection. -/
theorem corrections_raw (hn : 12 ≤ n) (hl : 0 < lam) (hl' : lam < topIndex 2 3 n) {v D M : ℝ}
    (hv : v = variance 2 3 n lam) (hD : D = n - 2) (hM : M = Fintype.card (Blocks 3 n)) :
    correction 2 3 n lam 1 = -(9 / 4 * (M / D ^ 2)) - (1 - 4 * v) / (12 * v) * cubeSum (raw n) ∧
    correction 2 3 n lam 2 = (v ^ 2)⁻¹ * (
      -((1 - 30 * v + 120 * v ^ 2) / 720) * (15 * (M * (27 / D ^ 3))) +
      (1 - 4 * v) * (1 - 12 * v) / 720 * (45 * (M * (27 / D ^ 3)) + 60 * (3 / D * cubeSum (raw n))) +
      (1 - 6 * v) ^ 2 / 1152 * (72 * (M * (27 / D ^ 3)) + 24 * quartSum (raw n)) -
      (1 - 4 * v) * (1 - 6 * v) / 1728 * (324 * (M * (27 / D ^ 3)) +
        360 * (3 / D * cubeSum (raw n)) + 216 * tri3 (raw n)) +
      (1 - 4 * v) ^ 2 / 31104 * (2592 * (M * (27 / D ^ 3)) + 3888 * (3 / D * cubeSum (raw n)) +
        1944 * ring4 (raw n) + 1296 * full4 (raw n))) := by
  obtain ⟨h₀, h₁⟩ := density_range hl hl'
  have hv0 : 0 < variance 2 3 n lam := variance_pos hl hl'
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < topIndex 2 3 n := by exact_mod_cast hl.trans hl'
  obtain ⟨K, hK, gap⟩ := gram_gap (show 2 < 3 by norm_num)
  have hP : (gramMat 2 3 n (density 2 3 n lam)).PosDef :=
    gram_posDef (div_pos (mul_pos hv0 hd) (by linarith)) (gap n (by omega) _ hv0.le)
  have G := covar_regular hn (density 2 3 n lam)
  have c₁ := correction_one hv0 hP G
  have c₂ := correction_two hv0 hP G
  obtain ⟨k₃, k₄, k₅, k₆⟩ := kappa_values h₀ h₁
  set p := density 2 3 n lam with hp
  have hvp : v = p * (1 - p) := hv
  have hv0' : 0 < v := by rw [hv]; exact hv0
  have hD0 : D ≠ 0 := by rw [hD]; linarith
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := scaled_sums v⁻¹ (raw n)
  rw [covar_raw, ← hvp] at c₁ c₂
  rw [← hvp] at k₃ k₄ k₅ k₆
  rw [s₁, ← hD, ← hM] at c₁
  rw [s₁, s₂, s₃, s₄, s₅, ← hD, ← hM] at c₂
  have q : (1 - 2 * p) ^ 2 = 1 - 4 * v := by rw [hvp]; ring
  have q₃ : kappa p 3 ^ 2 = v ^ 2 * (1 - 4 * v) := by rw [k₃, ← q]; ring
  have q₅ : kappa p 3 * kappa p 5 = v ^ 2 * (1 - 4 * v) * (1 - 12 * v) := by rw [k₃, k₅, ← q]; ring
  have q₄ : kappa p 3 ^ 4 = v ^ 4 * (1 - 4 * v) ^ 2 := by
    rw [show kappa p 3 ^ 4 = (kappa p 3 ^ 2) ^ 2 by ring, q₃]; ring
  have hvn := hv0'.ne'
  constructor
  · rw [c₁, second, q₃, k₄]
    field_simp
    ring
  · rw [c₂, fourthPart, q₃, q₄, q₅, k₄, k₆]
    field_simp
    ring

/-- **The first correction for triples.** -/
theorem first_correction : FirstCorrection := by
  refine ⟨20, 12, fun n hn lam hl hl' => ?_⟩
  obtain ⟨c, -⟩ := corrections_raw hn hl hl' rfl rfl rfl
  obtain ⟨-, -, -, -, -, -, h⟩ := raw_sums hn rfl
  have hv0 := variance_pos hl hl'
  have hv4 : variance 2 3 n lam ≤ 1 / 4 := variance_le _
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  rw [c, card_triples hn]
  set v := variance 2 3 n lam
  set X := cubeSum (raw n)
  have hD0 : (0 : ℝ) < n - 2 := by linarith
  have e : -(9 / 4 * ((n : ℝ) * (n - 1) * (n - 2) / 6 / (n - 2) ^ 2)) - (1 - 4 * v) / (12 * v) * X -
      (-(3 * ((n : ℝ) + 1) / 8) - (1 - 4 * v) * (n + 3) / (24 * v)) =
      -(3 / 4 / ((n : ℝ) - 2)) - (1 - 4 * v) / (12 * v) * (X - ((n : ℝ) + 3) / 2) := by
    have := hD0.ne'
    have := hv0.ne'
    field_simp
    ring
  rw [e]
  have hi : 0 ≤ (1 - 4 * v) / (12 * v) := div_nonneg (by linarith) (by positivity)
  have hi' : (1 - 4 * v) / (12 * v) ≤ 1 / (12 * v) := by gcongr; linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hi, abs_of_pos (by positivity : 0 < 3 / 4 / ((n : ℝ) - 2))]
  calc _ ≤ 3 / 4 / ((n : ℝ) - 2) * (1 / (4 * v)) + 1 / (12 * v) * (100 / ((n : ℝ) - 2)) := by
        refine add_le_add (le_mul_of_one_le_right (by positivity) ?_) (by gcongr)
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = 409 / 48 / (((n : ℝ) - 2) * v) := by field_simp; ring
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 409 / 48 * (n : ℝ) ≤ 20 * (n - 2) := by linarith
        calc _ = 409 / 48 * (n : ℝ) * v := by ring
          _ ≤ 20 * (n - 2) * v := by gcongr
          _ = _ := by ring

/-- The five diagram sums are replaced by their limits. The constant terms cancel. -/
theorem bracket {v a b x₄ x₅ x₆ x₇ ε : ℝ} (hv0 : 0 ≤ v) (hv4 : v ≤ 1 / 4) (hε0 : 0 ≤ ε)
    (ha : |a - 9 / 2| ≤ ε) (hb : |b - 3 / 2| ≤ ε) (hq : |x₄ - 1 / 2| ≤ ε) (ht : |x₅ - 1 / 2| ≤ ε)
    (hc : |x₆ - 1 / 2| ≤ ε) (hk : |x₇ - 1 / 2| ≤ ε) :
    |-((1 - 30 * v + 120 * v ^ 2) / 720) * (15 * a) +
      (1 - 4 * v) * (1 - 12 * v) / 720 * (45 * a + 60 * b) +
      (1 - 6 * v) ^ 2 / 1152 * (72 * a + 24 * x₄) -
      (1 - 4 * v) * (1 - 6 * v) / 1728 * (324 * a + 360 * b + 216 * x₅) +
      (1 - 4 * v) ^ 2 / 31104 * (2592 * a + 3888 * b + 1944 * x₆ + 1296 * x₇) -
      (v / 12 - 2 / 3 * v ^ 2)| ≤ 3 * ε := by
  obtain ⟨f₁, hf₁⟩ : ∃ f, f = 1 - 30 * v + 120 * v ^ 2 := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f, f = (1 - 4 * v) * (1 - 12 * v) := ⟨_, rfl⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f, f = (1 - 6 * v) ^ 2 := ⟨_, rfl⟩
  obtain ⟨f₄, hf₄⟩ : ∃ f, f = (1 - 4 * v) * (1 - 6 * v) := ⟨_, rfl⟩
  obtain ⟨f₅, hf₅⟩ : ∃ f, f = (1 - 4 * v) ^ 2 := ⟨_, rfl⟩
  have b₁ : |f₁| ≤ 2 := by rw [abs_le, hf₁]; constructor <;> nlinarith [sq_nonneg (v - 1 / 8)]
  have b₂ : |f₂| ≤ 2 := by rw [abs_le, hf₂]; constructor <;> nlinarith
  have b₃ : |f₃| ≤ 2 := by rw [abs_le, hf₃]; constructor <;> nlinarith
  have b₄ : |f₄| ≤ 2 := by rw [abs_le, hf₄]; constructor <;> nlinarith
  have b₅ : |f₅| ≤ 2 := by rw [abs_le, hf₅]; constructor <;> nlinarith
  have g : ∀ {f x y : ℝ}, |f| ≤ 2 → |x - y| ≤ ε → |f * (x - y)| ≤ 2 * ε := by
    intro f x y h h'
    rw [abs_mul]; gcongr
  have h₁ := abs_le.mp (g b₁ ha)
  have h₂ := abs_le.mp (g b₂ ha)
  have h₃ := abs_le.mp (g b₂ hb)
  have h₄ := abs_le.mp (g b₃ ha)
  have h₅ := abs_le.mp (g b₃ hq)
  have h₆ := abs_le.mp (g b₄ ha)
  have h₇ := abs_le.mp (g b₄ hb)
  have h₈ := abs_le.mp (g b₄ ht)
  have h₉ := abs_le.mp (g b₅ ha)
  have i₁ := abs_le.mp (g b₅ hb)
  have i₂ := abs_le.mp (g b₅ hc)
  have i₃ := abs_le.mp (g b₅ hk)
  have z : -(1 / 48) * (f₁ * (9 / 2)) + 1 / 16 * (f₂ * (9 / 2)) + 1 / 12 * (f₂ * (3 / 2)) +
      1 / 16 * (f₃ * (9 / 2)) + 1 / 48 * (f₃ * (1 / 2)) - 3 / 16 * (f₄ * (9 / 2)) -
      5 / 24 * (f₄ * (3 / 2)) - 1 / 8 * (f₄ * (1 / 2)) + 1 / 12 * (f₅ * (9 / 2)) +
      1 / 8 * (f₅ * (3 / 2)) + 1 / 16 * (f₅ * (1 / 2)) + 1 / 24 * (f₅ * (1 / 2)) =
      v / 12 - 2 / 3 * v ^ 2 := by
    rw [hf₁, hf₂, hf₃, hf₄, hf₅]; ring
  rw [← hf₁, ← hf₂, ← hf₃, ← hf₄, ← hf₅, ← z, abs_le]
  clear z b₁ b₂ b₃ b₄ b₅ hf₁ hf₂ hf₃ hf₄ hf₅ g ha hb hq ht hc hk
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, h₅.1, h₅.2, h₆.1,
    h₆.2, h₇.1, h₇.2, h₈.1, h₈.2, h₉.1, h₉.2, i₁.1, i₁.2, i₂.1, i₂.2, i₃.1, i₃.2]

/-- **The second correction for triples.** -/
theorem second_correction : SecondCorrection := by
  refine ⟨60000, 12, fun n hn lam hl hl' => ?_⟩
  obtain ⟨-, c⟩ := corrections_raw hn hl hl' rfl rfl rfl
  obtain ⟨ha, hb, hq, ht, hc, hk, -⟩ := raw_sums hn rfl
  have hv0 := variance_pos hl hl'
  have hv4 : variance 2 3 n lam ≤ 1 / 4 := variance_le _
  have hnR : (12 : ℝ) ≤ n := by exact_mod_cast hn
  rw [c]
  set v := variance 2 3 n lam
  set a := (Fintype.card (Blocks 3 n) : ℝ) * (27 / ((n : ℝ) - 2) ^ 3)
  set b := 3 / ((n : ℝ) - 2) * cubeSum (raw n)
  set x₄ := quartSum (raw n)
  set x₅ := tri3 (raw n)
  set x₆ := ring4 (raw n)
  set x₇ := full4 (raw n)
  have hD0 : (0 : ℝ) < n - 2 := by linarith
  set ε := 15000 / ((n : ℝ) - 2) with hε
  have hε0 : 0 < ε := by positivity
  have hw : 1 / (12 * v) - 2 / 3 = (v ^ 2)⁻¹ * (v / 12 - 2 / 3 * v ^ 2) := by
    have := hv0.ne'
    field_simp
  rw [hw, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (v ^ 2)⁻¹)]
  calc _ ≤ (v ^ 2)⁻¹ * (3 * ε) :=
        mul_le_mul_of_nonneg_left (bracket hv0.le hv4 hε0.le ha hb hq ht hc hk) (by positivity)
    _ = 45000 / (((n : ℝ) - 2) * v ^ 2) := by rw [hε]; field_simp; ring
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 45000 * (n : ℝ) ≤ 60000 * (n - 2) := by linarith
        calc _ = 45000 * (n : ℝ) * v ^ 2 := by ring
          _ ≤ 60000 * (n - 2) * v ^ 2 := by gcongr
          _ = _ := by ring

/-- **The explicit formula for triple systems**, without hypothesis. -/
theorem triple_formula : TripleTheorem := triple_of_corrections first_correction second_correction

end

end DesignCount
