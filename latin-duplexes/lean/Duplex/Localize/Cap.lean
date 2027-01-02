module

public import Duplex.Localize.Means

@[expose] public section

/-!
# The loss at a unit point

Either the cubic form is at most `1 - ζ`, or what remains of the test after the sectors is exponentially small, or both losses
share the product of the means of the amplitudes.
-/

namespace Duplex.Localize
open Finset Duplex.Words Duplex.Gains Duplex.Points Duplex.Signs NearTransversals NearTransversals.Contour
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m K : ℕ} {μ : Triple m → ℝ} {g d c ζ r : ℝ} {S : Finset (Vect m)} {val : Vect m → ℝ} {u v : Vect m}

/-- What remains of the test. -/
def leftover (K : ℕ) (S : Finset (Vect m)) (z : Point m) : ℂ := test z - ∑ v ∈ S, sectorTotal K (point v) z

/-- The polynomial cost. -/
def cost (m : ℕ) : ℝ := 3 * m + 2 + m ^ 3 * (m + 1)

/-- The relations between the sizes. -/
structure Fit (g c ζ r : ℝ) (m K : ℕ) : Prop where
  le : K ≤ m
  r_pos : 0 < r
  r_le : r ≤ g ^ 2 / 10 ^ 8
  ζ_pos : 0 < ζ
  ζ_le : ζ ≤ r
  axis : 8 / g * ζ ≤ r ^ 2
  near : 8 / g * ζ ≤ c / 16
  mean : (r ^ K)⁻¹ ≤ (1 + r) ^ m
  high : (2 ^ K)⁻¹ * Real.exp (m * (3 * (8 / g * ζ)) / 2) ≤ (1 - ζ) ^ m
  low : 2 ^ K * Real.exp (m * (-3 / 4 * (c / 8)) / 2) ≤ (1 - ζ) ^ m

lemma cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

section
variable (hm : 0 < m) (hS : Net (g / 100) ζ c μ S val)
include hm hS

lemma Net.unit (hv : v ∈ S) : Unit v := (hS.near v hv).1.1

lemma sum_sectors {X : ℝ} (hX : 0 ≤ X) (hK : K ≤ m) {T : Finset (Vect m)} (hT : T ⊆ S) {z : Point m}
    (h : ∀ v ∈ T, ‖sectorTotal K (point v) z‖ ≤ (K + 1) * X) :
    ‖∑ v ∈ T, sectorTotal K (point v) z‖ ≤ m ^ 3 * (m + 1) * X := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul, mul_assoc]
  have h1 : (#T : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast (card_le_card hT).trans hS.card
  have h2 : (K : ℝ) ≤ m := by exact_mod_cast hK
  gcongr

/-- The bound without any gain. -/
lemma leftover_le (hK : K ≤ m) (hu : Unit u) : ‖leftover K S (point u)‖ ≤ cost m := by
  have hu' := (unit_point hm u).mpr hu
  have h1 := sum_sectors hm hS (X := 1) zero_le_one hK (Subset.refl S) (z := point u) fun v hv => by
    have hv' := (unit_point hm v).mpr (Net.unit hm hS hv)
    have := sectorTotal_le hv' (z := point u) (R := 1) (M := 1) one_pos le_rfl (fun s hs => by
      simpa using test_dilate_le hv' hu' hs) K
    simpa using this
  refine (norm_sub_le _ _).trans ((add_le_add (test_unit hu') h1).trans ?_)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold cost; linarith

variable (h : Regular g d μ) (hg : 0 < g) (hg1 : g ≤ 1)
include h hg hg1

lemma Net.deficit_le (hv : v ∈ S) : deficit v ≤ 4 / g * ζ := by
  have h1 := hS.near v hv
  refine ((high_of_near hm h1).deficit_le hm h hg hg1).trans ?_
  have : 1 - val v ≤ ζ := by linarith [h1.2.1]
  gcongr

/-- Far from the axes: the means of the amplitudes. -/
lemma leftover_mean (f : Fit g c ζ r m K) (hu : Unit u) :
    ‖leftover K S (point u)‖ ≤ cost m * ((1 + r) * ∏ i, (mean u i + 2 * r)) ^ m := by
  have r0 := f.r_pos
  have r1 : r ≤ 1 := f.r_le.trans (by rw [div_le_one (by norm_num)]; nlinarith)
  have m0 : ∀ i, 0 ≤ mean u i := mean_nonneg u
  set X := (∏ i, (mean u i + 2 * r)) ^ m with hX
  have X0 : 0 ≤ X := pow_nonneg (prod_nonneg fun i _ => by have := m0 i; positivity) m
  have p1 : 1 ≤ (1 + r) ^ m := one_le_pow₀ (by linarith)
  have h1 := sum_sectors hm hS (X := (r ^ K)⁻¹ * X) (by positivity) f.le (Subset.refl S) (z := point u) fun v hv => by
    have uv := Net.unit hm hS hv
    refine sectorTotal_le ((unit_point hm v).mpr uv) r0 r1 (fun s hs => ?_) K
    refine (test_dilate_mean hm hu uv r0.le ?_ hs).trans_eq ?_
    · refine le_trans ?_ f.axis
      have := Net.deficit_le hm hS h hg hg1 hv
      calc 2 * deficit v ≤ 2 * (4 / g * ζ) := by linarith
        _ = _ := by ring
    · rw [hX]; congr 1; exact prod_congr rfl fun i _ => by ring
  have h2 : ‖test (point u)‖ ≤ X := by
    refine (test_mean hm _).trans (pow_le_pow_left₀ (prod_nonneg fun i _ => mean_nonneg _ i) ?_ m)
    rw [spread_point hm]
    exact prod_le_prod₀ (fun i _ => m0 i) fun i _ => by linarith
  have h3 : (r ^ K)⁻¹ * X ≤ (1 + r) ^ m * X := mul_le_mul_of_nonneg_right f.mean X0
  have h4 : X ≤ (1 + r) ^ m * X := le_mul_of_one_le_left X0 p1
  rw [mul_pow, ← hX]
  have m' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc _ ≤ X + m ^ 3 * (m + 1) * ((r ^ K)⁻¹ * X) := (norm_sub_le _ _).trans (add_le_add h2 h1)
    _ ≤ (1 + r) ^ m * X + m ^ 3 * (m + 1) * ((1 + r) ^ m * X) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ (1 + r) ^ m * X := by positivity
      unfold cost; nlinarith

/-- Near an axis. -/
lemma leftover_near (f : Fit g c ζ r m K) (hc : 0 < c) (hu : Unit u) (hv : v ∈ S) {t : Fin 3 → ℂ} (ht : Phases t)
    (hn : gapSq t u v ≤ 8 / g * ζ) : ‖leftover K S (point u)‖ ≤ cost m * (1 - ζ) ^ m := by
  have hu' := (unit_point hm u).mpr hu
  have uv := Net.unit hm hS hv
  have hv' := (unit_point hm v).mpr uv
  have m' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ‖test (point u) - sectorTotal K (point v) (point u)‖ ≤ (3 * m + 1) * (1 - ζ) ^ m := by
    refine (remainder_le hv' (R := 2) (M := Real.exp (m * (3 * (8 / g * ζ)) / 2)) (by norm_num) (fun s hs => ?_) K).trans ?_
    · refine (test_dilate_le hv' hu' hs).trans (Real.exp_le_exp.mpr ?_)
      have := (rest_le hm hu uv ht).trans hn
      norm_num
      gcongr
    · exact mul_le_mul_of_nonneg_left f.high (by positivity)
  have h2 : ‖∑ w ∈ S.erase v, sectorTotal K (point w) (point u)‖ ≤ m ^ 3 * (m + 1) * (1 - ζ) ^ m := by
    have X0 : 0 ≤ (1 - ζ) ^ m := (by positivity : (0 : ℝ) ≤ _).trans f.low
    refine sum_sectors hm hS X0 f.le (erase_subset v S) fun w hw => ?_
    have uw := Net.unit hm hS (mem_of_mem_erase hw)
    have hw' := (unit_point hm w).mpr uw
    refine (sectorTotal_le hw' (R := 1 / 2) (M := Real.exp (m * (-3 / 4 * (c / 8)) / 2)) (by norm_num) (by norm_num)
      (fun s hs => ?_) K).trans ?_
    · refine (test_dilate_le hw' hu' hs).trans (Real.exp_le_exp.mpr ?_)
      have h3 := rest_ge hm hu uw ht hc.le (hn.trans f.near) fun z hz =>
        hS.apart v hv w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm z hz
      have h4 : ((1 / 2 : ℝ) ^ 2 - 1) * rest (point w) (point u) ≤ -3 / 4 * (c / 8) := by norm_num; linarith
      gcongr
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using f.low
  have e : leftover K S (point u) = (test (point u) - sectorTotal K (point v) (point u)) -
      ∑ w ∈ S.erase v, sectorTotal K (point w) (point u) := by
    rw [leftover, ← add_sum_erase S _ hv]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have X0 : 0 ≤ (1 - ζ) ^ m := (by positivity : (0 : ℝ) ≤ _).trans f.low
  unfold cost; nlinarith

/-- **The loss.** -/
theorem cap_unit (f : Fit g c ζ r m K) (hc : 0 < c)
    (hnear : ∀ u, Unit u → deficit u ≤ (g / 50) ^ 2 → 1 - ζ ≤ ‖cubic μ u‖ → ∃ v ∈ S, ∃ z, Phases z ∧ gapSq z u v ≤ 8 / g * ζ)
    (hu : Unit u) : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ b * ‖cubic μ u‖ ≤ 1 - ζ ∧ ‖leftover K S (point u)‖ ≤ cost m * b ^ m := by
  have r0 := f.r_pos
  have g2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
  have r1 : r ≤ 1 / 10 ^ 8 := f.r_le.trans (by gcongr)
  have ζr := f.ζ_le
  have rg := f.r_le
  rw [le_div_iff₀ (by norm_num)] at rg
  by_cases hd : deficit u ≤ (g / 50) ^ 2
  · have l1 : ‖cubic μ u‖ ≤ 1 := by
      have h1 := (norm_cubic_le h u).trans (fine_bound hm h hg hg1 hu hd)
      have h2 : 0 ≤ deficit u := by rw [deficit_sizes hm hu]; positivity
      have : 0 ≤ g / 4 * deficit u := by positivity
      linarith
    by_cases hl : 1 - ζ ≤ ‖cubic μ u‖
    · obtain ⟨v, hv, t, ht, hn⟩ := hnear u hu hd hl
      have : 0 ≤ 1 - ζ := by linarith
      exact ⟨1 - ζ, this, by linarith [f.ζ_pos], mul_le_of_le_one_right this l1, leftover_near hm hS h hg hg1 f hc hu hv ht hn⟩
    · exact ⟨1, zero_le_one, le_rfl, by rw [one_mul]; exact (not_le.mp hl).le, by
        rw [one_pow, mul_one]; exact leftover_le hm hS f.le hu⟩
  · push Not at hd
    have m0 := mean_nonneg u
    have m1 := mean_le_one hm hu
    have P0 : 0 ≤ ∏ i, (mean u i + 2 * r) := prod_nonneg fun i _ => by have := m0 i; positivity
    have c1 := coarse_bound hm h hu
    change ‖cubic μ u‖ * ∏ i, mean u i ≤ _ at c1
    have c2 := h.norm u hu
    have c3 : ∏ i, (mean u i + 2 * r) ≤ ∏ i, mean u i + 14 * r := by
      simp only [Fin.prod_univ_three]
      have a0 := m0 0; have a1 := m0 1; have a2 := m0 2
      have b0 := m1 0; have b1 := m1 1; have b2 := m1 2
      have x01 : mean u 0 * mean u 1 ≤ 1 := mul_le_one₀ b0 a1 b1
      have x02 : mean u 0 * mean u 2 ≤ 1 := mul_le_one₀ b0 a2 b2
      have x12 : mean u 1 * mean u 2 ≤ 1 := mul_le_one₀ b1 a2 b2
      have r2 : r ^ 2 ≤ r := by nlinarith
      have r3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
      nlinarith [mul_le_mul_of_nonneg_left x01 r0.le, mul_le_mul_of_nonneg_left x02 r0.le, mul_le_mul_of_nonneg_left x12 r0.le,
        mul_le_mul_of_nonneg_left b0 (sq_nonneg r), mul_le_mul_of_nonneg_left b1 (sq_nonneg r), mul_le_mul_of_nonneg_left b2 (sq_nonneg r)]
    set b := (1 + r) * ∏ i, (mean u i + 2 * r) with hb
    have b0 : 0 ≤ b := by positivity
    have key : b * ‖cubic μ u‖ ≤ 1 - ζ := by
      have k1 : ‖cubic μ u‖ * ∏ i, (mean u i + 2 * r) ≤ 1 - deficit u / 12 + 35 * r := by
        have := mul_le_mul_of_nonneg_left c3 (norm_nonneg (cubic μ u))
        nlinarith [norm_nonneg (cubic μ u)]
      have k2 : b * ‖cubic μ u‖ = (1 + r) * (‖cubic μ u‖ * ∏ i, (mean u i + 2 * r)) := by rw [hb]; ring
      have k3 : 1 - deficit u / 12 + 35 * r ≤ 1 - g ^ 2 / 30000 + 35 * r := by
        have : (g / 50) ^ 2 = g ^ 2 / 2500 := by ring
        linarith
      rw [k2]
      refine (mul_le_mul_of_nonneg_left (k1.trans k3) (by linarith)).trans ?_
      nlinarith [sq_nonneg g, mul_nonneg r0.le (sq_nonneg g)]
    rcases le_total b 1 with hb1 | hb1
    · exact ⟨b, b0, hb1, key, leftover_mean hm hS h hg hg1 f hu⟩
    · refine ⟨1, zero_le_one, le_rfl, le_trans ?_ key, by rw [one_pow, mul_one]; exact leftover_le hm hS f.le hu⟩
      exact mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)

end

end

end Duplex.Localize
