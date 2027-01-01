module

public import SpectralFactors.Nibble.State

@[expose] public section

/-! One-step expectations for a single term. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

/-- Exponentiation with negative argument has Lipschitz constant one. -/
lemma exp_neg_lipschitz {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |exp (-u) - exp (-v)| ≤ |u - v| := by
  have one (x y : ℝ) (hx : 0 ≤ x) : exp (-x) - exp (-y) ≤ |x - y| := by
    have hc : exp (-x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x - y)) (exp_pos (-x)).le
    rw [← exp_add, show x - y + -x = -y by ring] at h
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs (x - y)) (exp_pos (-x)).le,
      mul_le_mul_of_nonneg_left hc (abs_nonneg (x - y))]
  rw [abs_le]
  exact ⟨by linarith [one v u hv, abs_sub_comm u v], one u v hu⟩

lemma rate_cancel {d D : ℕ} {a z : ℝ} (q : Scale d D a) (hz : a ≤ z) :
    rate D a z * (D * z ^ 2) = step a := by
  have := q.Dpos
  have := q.pos.trans_le hz
  exact div_mul_cancel₀ _ (by positivity)

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

lemma touch_single (V : Finset C) (c : C) :
    A.touch {c} ∩ A.live V = A.activeStar V c := by simp [touch, activeStar]

lemma touch_pair (V : Finset C) (x y : C) :
    A.touch {x,y} ∩ A.live V = A.activeStar V x ∪ A.activeStar V y := by
  ext b
  simp [touch, activeStar, or_and_right]

lemma overlap_le (V : Finset C) {x y : C} (hxy : x ≠ y) :
    (A.activeStar V x ∩ A.activeStar V y).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb b' hb'
  simp only [activeStar,mem_inter,mem_star] at hb hb'
  exact A.linear hb.1.1 hb'.1.1 hb.2.1 hb'.2.1 hxy

lemma degree_rate (q : Scale d D a) (hz : a ≤ z)
    {V : Finset C} (h : A.Accurate a z V) {c : C} (hc : c ∈ V) :
    |rate D a z * (A.activeStar V c).card - step a| ≤ 2 * step a * err a z := by
  have hr := q.rate_pos hz
  have he := q.err_pos hz
  have hd := A.accurate_degree h hc
  calc
    _ = rate D a z * |((A.activeStar V c).card : ℝ) - D * z ^ 2| := by
      conv_rhs => rw [← abs_of_pos hr, ← abs_mul, mul_sub, rate_cancel q hz]
    _ ≤ rate D a z * (err a z * z ^ 2 * d) := mul_le_mul_of_nonneg_left hd hr.le
    _ ≤ rate D a z * (err a z * z ^ 2 * (2 * D)) := by gcongr; exact q.d_le
    _ = _ := by
      linarith [congrArg (fun x => 2 * x * err a z) (rate_cancel q hz)]

lemma term_rate (q : Scale d D a) (hz : a ≤ z)
    {V : Finset C} (h : A.Accurate a z V) {j : C ⊕ L} {s : Finset C}
    (hs : s ∈ A.termsLeft V j) :
    |rate D a z * (A.touch s ∩ A.live V).card - power j * step a| ≤
      4 * step a * err a z + rate D a z := by
  have hr := q.rate_pos hz
  have he := q.err_pos hz
  have hh := q.step_pos
  obtain ⟨ht,hv⟩ := mem_filter.mp hs
  have hcard := A.term_card ht
  rcases power_cases j with hp | hp
  · rw [hp] at hcard
    obtain ⟨c,rfl⟩ := card_eq_one.mp hcard
    rw [A.touch_single, hp, Nat.cast_one, one_mul]
    exact (A.degree_rate q hz h (singleton_subset_iff.mp hv)).trans
      (by linarith [mul_pos hh he])
  · rw [hp] at hcard
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hcard
    have hx := A.degree_rate q hz h (hv (show x ∈ ({x,y} : Finset C) by simp))
    have hy := A.degree_rate q hz h (hv (show y ∈ ({x,y} : Finset C) by simp))
    let S := A.activeStar V x
    let T := A.activeStar V y
    have hst : ((S ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast A.overlap_le V hxy
    have hsum : ((S ∪ T).card : ℝ) + (S ∩ T).card = S.card + (T.card : ℝ) := by
      exact_mod_cast card_union_add_card_inter S T
    rw [A.touch_pair, hp, Nat.cast_ofNat]
    have hn := mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) (S ∩ T).card)
    have hu := mul_le_mul_of_nonneg_left hst hr.le
    have hid := congrArg (rate D a z * ·) hsum
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith

lemma survival_error (q : Scale d D a) (hz : a ≤ z)
    {V : Finset C} (h : A.Accurate a z V) {j : C ⊕ L} {s : Finset C}
    (hs : s ∈ A.termsLeft V j) :
    |exp (-rate D a z * (A.touch s ∩ A.live V).card) - exp (-step a) ^ power j| ≤
      4 * step a * err a z + rate D a z := by
  have hr := q.rate_pos hz
  have hh := q.step_pos
  rw [← exp_nat_mul, mul_neg, neg_mul]
  exact (exp_neg_lipschitz (by positivity) (by positivity)).trans (A.term_rate q hz h hs)

end Frame

end

end SpectralFactors.Nibble
