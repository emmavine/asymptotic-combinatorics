module

public import Ruskey.Poisson

/-!
# Exact symmetric weights on the edges

For a local system with a contracting lazy walk and a sign `χ` changed by every move, we build symmetric edge weights
with prescribed vertex sums `1 - b`, within a factor `1 + O(n ^ (-a))` of `(1 / deg x + 1 / deg y) / 2`.
-/

@[expose] public section

namespace Ruskey

open Finset Filter Topology

/-- The hypotheses on the system used from now on. -/
structure Good {m : ℕ} {Ω : Type} [Fintype Ω] (S : LocalSys m Ω) (R : Ω → Ω → ℝ → Prop) (χ : Ω → ℝ) (n : ℕ) :
    Prop where
  two_le : 2 ≤ n
  hm : m + 1 = n
  contr : S.Contracts R (1 / (n : ℝ) ^ 3) ((n : ℝ) ^ 2)
  chi : ∀ x, χ x = 1 ∨ χ x = -1
  flip : ∀ i x, S.s i x ≠ x → χ (S.s i x) = -χ x
  inj : ∀ i j x, S.s i x = S.s j x → S.s i x ≠ x → i = j

namespace LocalSys

variable {m : ℕ} {Ω : Type} (S : LocalSys m Ω)

/-- The reference weight. -/
noncomputable def w0 (x y : Ω) : ℝ := ((S.deg x)⁻¹ + (S.deg y)⁻¹) / 2

lemma deg_le (x : Ω) : S.deg x ≤ m := by
  unfold deg
  refine (sum_le_card_nsmul _ _ 1 fun i _ => S.av_le_one i x).trans_eq (by simp)

lemma w0_ge {n : ℕ} (hm : m + 1 = n) (h1 : ∀ x, 1 ≤ S.deg x) (x y : Ω) : 1 / (n : ℝ) ≤ S.w0 x y := by
  have h : ∀ x, 1 / (n : ℝ) ≤ (S.deg x)⁻¹ := fun x => by
    rw [← one_div]
    refine one_div_le_one_div_of_le (by linarith [h1 x]) ((S.deg_le x).trans ?_)
    exact_mod_cast (by omega : m ≤ n)
  unfold w0
  linarith [h x, h y]

end LocalSys

open LocalSys

/-- **Weights.** For `0 < a ≤ 1` there is a constant `C` such that every good system with degrees at least `n ^ a` has,
for every `b` with `|b| ≤ n ^ (-7)` and `∑ χ (1 - b) = 0`, symmetric weights `ω` with vertex sums `1 - b` and
`|ω - w0| ≤ C n ^ (-a) w0`. -/
theorem exists_weights (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m n : ℕ) (Ω : Type) [Fintype Ω] (S : LocalSys m Ω) (R : Ω → Ω → ℝ → Prop) (χ : Ω → ℝ), Good S R χ n →
      (∀ x, (n : ℝ) ^ a ≤ S.deg x) → ∀ b : Ω → ℝ, (∀ x, |b x| ≤ (n : ℝ) ^ (-7 : ℝ)) →
      ∑ x, χ x * (1 - b x) = 0 →
      ∃ ω : Ω → Ω → ℝ, (∀ i x, S.s i x ≠ x → ω (S.s i x) x = ω x (S.s i x)) ∧
        (∀ x, ∑ i, S.av i x * ω x (S.s i x) = 1 - b x) ∧
        ∀ i x, S.s i x ≠ x → |ω x (S.s i x) - S.w0 x (S.s i x)| ≤ C * (n : ℝ) ^ (-a) * S.w0 x (S.s i x) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (7 / a)
  have hk7 : 7 ≤ a * k := by rw [div_le_iff₀ ha] at hk; linarith
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk7; linarith
    · exact h
  choose K hK0 hK using exists_bound_F
  set C1 := ∑ j ∈ range k, K j with hC1
  have hC10 : 0 ≤ C1 := sum_nonneg fun j _ => hK0 j
  refine ⟨C1 + 4 * (K k + 1), by have := hK0 k; positivity, ?_⟩
  intro m n Ω _ S R χ hS hdeg b hb hbal
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS.two_le
  have hn0 : (0 : ℝ) < n := by linarith
  have hna : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow (by linarith) ha.le
  have h1 : ∀ x, 1 ≤ S.deg x := fun x => hna.trans (hdeg x)
  have hF := fun j => hK j m Ω S h1
  have hu0 : ∀ x, 0 < (S.deg x)⁻¹ := fun x => inv_pos.2 (by linarith [h1 x])
  have hu : ∀ x, (S.deg x)⁻¹ ≤ (n : ℝ) ^ (-a) := fun x => by
    rw [Real.rpow_neg hn0.le]; exact inv_anti₀ (by linarith) (hdeg x)
  have hq1 : (n : ℝ) ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hq0 : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hn0 _
  -- sum of the weights over the vertices, with signs
  have hzero : ∑ x, χ x * (1 - S.F k x) = 0 := by
    have e1 : ∀ x, χ x * (1 - S.F k x) =
        ∑ i, S.av i x * (χ x * ∑ j ∈ range k, ((S.G j x + S.G j (S.s i x)) / 2)) := fun x => by
      rw [← S.sum_av_G_range h1 k x, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl fun x _ => e1 x, sum_comm]
    refine sum_eq_zero fun i _ => ?_
    set φ : Ω → ℝ := fun x => S.av i x * (χ x * ∑ j ∈ range k, ((S.G j x + S.G j (S.s i x)) / 2)) with hφ
    have e2 : ∀ x, φ (S.s i x) = -φ x := by
      intro x
      simp only [hφ, S.av_self, S.invol]
      by_cases hx : S.s i x = x
      · have : S.av i x = 0 := if_pos hx
        rw [this]; ring
      · rw [hS.flip i x hx]
        simp only [add_comm (S.G _ (S.s i x))]; ring
    have e3 := sum_s (S := S) i φ
    rw [sum_congr rfl fun x _ => e2 x, sum_neg_distrib] at e3
    linarith
  -- Poisson correction
  set ρ : Ω → ℝ := fun x => χ x * (S.F k x - b x) with hρ
  have hρ0 : ∑ x, ρ x = 0 := by
    have : ∑ x, ρ x = ∑ x, χ x * (1 - b x) - ∑ x, χ x * (1 - S.F k x) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by simp only [hρ]; ring
    rw [this, hbal, hzero, sub_zero]
  have hchi : ∀ x, |χ x| = 1 := fun x => by rcases hS.chi x with h | h <;> rw [h] <;> simp
  have hpow : ∀ x, (S.deg x)⁻¹ ^ k ≤ (n : ℝ) ^ (-7 : ℝ) := fun x => by
    refine (pow_le_pow_left₀ (hu0 x).le (hu x) k).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set H := (K k + 1) * (n : ℝ) ^ (-7 : ℝ) with hH
  have hρH : ∀ x, |ρ x| ≤ H := fun x => by
    simp only [hρ]
    rw [abs_mul, hchi, one_mul]
    refine (abs_sub _ _).trans ?_
    have := (hF k x).trans (mul_le_mul_of_nonneg_left (hpow x) (hK0 k))
    have := hb x
    rw [hH]; linarith
  obtain ⟨g, hg, hgb⟩ := hS.contr.poisson ρ hρ0 hρH
  have hm0 : (0 : ℝ) < m := by have := hS.hm; have := hS.two_le; exact_mod_cast (by omega : 0 < m)
  have hmn : (n : ℝ) ≤ 2 * m := by have := hS.hm; have := hS.two_le; exact_mod_cast (by omega : n ≤ 2 * m)
  refine ⟨fun x y => ∑ j ∈ range k, ((S.G j x + S.G j y) / 2) + χ x * (g x - g y) / (2 * m), ?_, ?_, ?_⟩
  · intro i x hx
    simp only [hS.flip i x hx, add_comm (S.G _ (S.s i x))]
    ring
  · intro x
    simp only [mul_add, sum_add_distrib]
    rw [S.sum_av_G_range h1]
    have e1 : ∀ i, S.av i x * (χ x * (g x - g (S.s i x)) / (2 * m)) = χ x * ((g x - g (S.s i x)) / (2 * m)) := by
      intro i
      by_cases hx : S.s i x = x
      · rw [hx]; ring
      · have : S.av i x = 1 := if_neg hx
        rw [this]; ring
    rw [sum_congr rfl fun i _ => e1 i, ← mul_sum]
    have e2 : ∑ i, (g x - g (S.s i x)) / (2 * m) = g x - S.P g x := by
      unfold P
      rw [← sum_div, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [e2, hg]
    simp only [hρ]
    have : χ x * χ x = 1 := by rcases hS.chi x with h | h <;> rw [h] <;> norm_num
    linear_combination (S.F k x - b x) * this
  · intro i x hx
    set y := S.s i x with hy
    have hw := S.w0_ge hS.hm h1 x y
    have hwpos : 0 < S.w0 x y := lt_of_lt_of_le (by positivity) hw
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hG0 : ∀ z, S.G 0 z = (S.deg z)⁻¹ := fun z => by unfold G F; rw [mul_one]
    have hGj : ∀ j z, |S.G (j + 1) z| ≤ K (j + 1) * (n : ℝ) ^ (-a) * (S.deg z)⁻¹ := fun j z => by
      unfold G
      rw [abs_mul, abs_of_pos (hu0 z)]
      have h2 := hF (j + 1) z
      have h3 : (S.deg z)⁻¹ ^ (j + 1) ≤ (n : ℝ) ^ (-a) := by
        rw [pow_succ]
        calc _ ≤ 1 * (n : ℝ) ^ (-a) :=
              mul_le_mul (pow_le_one₀ (hu0 z).le ((hu z).trans hq1)) (hu z) (hu0 z).le zero_le_one
          _ = _ := one_mul _
      have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (hK0 _))
      calc _ ≤ (S.deg z)⁻¹ * (K (j + 1) * (n : ℝ) ^ (-a)) := mul_le_mul_of_nonneg_left h4 (hu0 z).le
        _ = _ := by ring
    have e : ∑ j ∈ range (k' + 1), ((S.G j x + S.G j y) / 2) + χ x * (g x - g y) / (2 * m) - S.w0 x y =
        ∑ j ∈ range k', ((S.G (j + 1) x + S.G (j + 1) y) / 2) + χ x * (g x - g y) / (2 * m) := by
      rw [sum_range_succ', hG0, hG0]; unfold w0; ring
    rw [e]
    have b1 : |∑ j ∈ range k', ((S.G (j + 1) x + S.G (j + 1) y) / 2)| ≤ C1 * (n : ℝ) ^ (-a) * S.w0 x y := by
      have h5 : ∑ j ∈ range k', K (j + 1) ≤ C1 := by
        rw [hC1, sum_range_succ']; linarith [hK0 0]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun j => K (j + 1) * ((n : ℝ) ^ (-a) * S.w0 x y)) fun j _ => ?_).trans ?_
      · rw [abs_div, abs_two]
        have := abs_add_le (S.G (j + 1) x) (S.G (j + 1) y)
        have := hGj j x; have := hGj j y
        unfold w0
        linarith
      · rw [← sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
    have b2 : |χ x * (g x - g y) / (2 * m)| ≤ 4 * (K (k' + 1) + 1) * (n : ℝ) ^ (-a) * S.w0 x y := by
      rw [abs_div, abs_mul, hchi, one_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * m), div_le_iff₀ (by linarith)]
      refine (hgb i x).trans ?_
      have h6 : 2 * H / (1 / (n : ℝ) ^ 3) * (n : ℝ) ^ 2 = 2 * (K (k' + 1) + 1) * (n : ℝ) ^ (-2 : ℝ) := by
        have : (n : ℝ) ^ (-7 : ℝ) * (n : ℝ) ^ 5 = (n : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num
        rw [hH, ← this]
        field_simp
      rw [h6]
      have h7 : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-a) * (1 / n) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h8 : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-a) * S.w0 x y :=
        h7.trans (mul_le_mul_of_nonneg_left hw hq0.le)
      have hKk := hK0 (k' + 1)
      have hm1 : (1 : ℝ) ≤ m := by linarith
      have h9 : 0 ≤ (n : ℝ) ^ (-a) * S.w0 x y := by positivity
      calc _ ≤ 2 * (K (k' + 1) + 1) * ((n : ℝ) ^ (-a) * S.w0 x y) :=
            mul_le_mul_of_nonneg_left h8 (by linarith)
        _ ≤ (4 * (K (k' + 1) + 1) * ((n : ℝ) ^ (-a) * S.w0 x y)) * (2 * m) := by
            have : 0 ≤ (K (k' + 1) + 1) * ((n : ℝ) ^ (-a) * S.w0 x y) := by positivity
            nlinarith
        _ = _ := by ring
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
    ring

end Ruskey
