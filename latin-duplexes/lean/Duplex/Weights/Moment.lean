module

public import Duplex.Weights.Correct
public import Duplex.Weights.Hot

@[expose] public section

/-!
# A density with a prescribed moment

The density is a convex combination of the constant one and of the density of the Perron weight. Its sums are corrected on the
domain. A bounded function `g` with sums zero, supported by the cells which contain a hot letter, adjusts the moment exactly.
-/

namespace Duplex.Weights
open Finset ProperPlex Duplex.Dense Duplex.Closure

noncomputable section

variable {n : ℕ} {L : Square n} {P H : Finset (Cell n)} {act : Finset (Letter n)} {w y g : Cell n → ℝ} {Λ κ δ Δ : ℝ}

theorem exists_ratio {A F δ : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 9) (hF0 : 0 ≤ F) (hF : F ≤ A + δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 - δ ∧ |t * A - F| ≤ 10 * δ := by
  by_cases h : F ≤ (1 - δ) * A
  · rcases hA0.eq_or_lt with h0 | h0
    · refine ⟨0, le_rfl, by linarith, ?_⟩
      rw [← h0] at h
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨F / A, by positivity, (div_le_iff₀ h0).mpr h, ?_⟩
      rw [div_mul_cancel₀ _ h0.ne', sub_self, abs_zero]
      positivity
  · rw [not_le] at h
    refine ⟨1 - δ, by linarith, le_rfl, abs_le.mpr ⟨?_, ?_⟩⟩ <;> nlinarith

theorem Perron.exists_moment (h : Perron L P w Λ) (hL : Duplex.IsLatin L) (hn : 0 < n) (hP : NearHalf P)
    (inside : ∀ e ∈ H, latin L e ⊆ act) (many : ∀ i, (n : ℝ) / 2 ≤ #{v ∈ act | v.1 = i}) (heven : Even act)
    (loss : ∀ v ∈ act, (#{e | v ∈ latin L e ∧ e ∉ H} : ℝ) ≤ κ * n) (hact : (#actᶜ : ℝ) ≤ κ * n) (hκ0 : 0 ≤ κ)
    (hκ : 10 ^ 17 * κ ≤ 1) (yoff : ∀ e ∉ H, y e = 0) (ysum : ∀ v, ∑ e with v ∈ latin L e, y e = 0) (y1 : ∑ e, |y e| = 1)
    (yP : ∀ e ∈ P, y e ≤ 0) (g1 : ∀ e, |g e| ≤ 1) (goff : ∀ e ∉ H, g e = 0)
    (gcold : ∀ e, Disjoint (latin L e) (hotSet L w) → g e = 0) (gsum : ∀ v, ∑ e with v ∈ latin L e, g e = 0)
    (gy : ∑ e, g e * y e = Δ) (hΔ : 0 < Δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10 ^ 32) (hκδ : 10 ^ 11 * κ ≤ δ)
    (hδΔ : 10 ^ 33 * δ ≤ Δ) {f : Cell n} (hf : y f ≤ 0) (hf' : -(n ^ 2 * y f) ≤ -(∑ e, w e * y e) + δ) {c : ℝ}
    (hc : |c| ≤ δ) :
    ∃ ρ, Density L act H ρ ∧ (∀ e ∈ H, δ / 2 ≤ ρ e) ∧ ∑ e ∈ H, ρ e * y e = -(n ^ 2 * y f) / 2 + c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := h.profile hL hn hP
  set A := -(∑ e, w e * y e) with hA
  set F := -((n : ℝ) ^ 2 * y f) with hF
  have hA0 : 0 ≤ A := by
    rw [hA, ← sum_neg_distrib]
    refine sum_nonneg fun e _ => ?_
    by_cases he : e ∈ P
    · nlinarith [h.nonneg e, yP e he]
    · simp [h.off e he]
  have hA1 : A ≤ 9 := by
    calc A ≤ ∑ e, 9 * |y e| := by
          rw [hA, ← sum_neg_distrib]
          refine sum_le_sum fun e _ => ?_
          rw [← mul_neg]
          exact (mul_le_mul_of_nonneg_left (neg_le_abs (y e)) (h.nonneg e)).trans
            (mul_le_mul_of_nonneg_right ((h.le hL hn hP e).trans (by norm_num)) (abs_nonneg _))
      _ = _ := by rw [← mul_sum, y1, mul_one]
  have hF0 : 0 ≤ F := by
    rw [hF]
    nlinarith [sq_nonneg (n : ℝ)]
  obtain ⟨t, ht0, ht1, ht⟩ := exists_ratio hA0 hA1 hF0 hf' hδ (hδ1.trans (by norm_num))
  let q : Cell n → ℝ := fun e => 1 - t + t * half L w e
  have hq : Profile L q := hp.mix hL ht0 (by linarith)
  have hqloss : ∀ v ∈ act, ∑ e with v ∈ latin L e ∧ e ∉ H, q e ≤ 7 * κ * n := fun v hv => by
    refine (sum_le_sum fun e _ => hq.le e).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have := loss v hv
    nlinarith [Nat.cast_nonneg (α := ℝ) (#{e | v ∈ latin L e ∧ e ∉ H})]
  have hκ' : 7 * κ ≤ 1 / 10 ^ 15 := by
    norm_num at hκ ⊢
    linarith
  obtain ⟨r, hr, hrsum⟩ := hq.exists_factor hL hn (by positivity) hκ' inside many heven hqloss
  have hqr (e : Cell n) : |q e * r e| ≤ δ / 2 := by
    rw [abs_mul, abs_of_nonneg (hq.nonneg e)]
    refine (mul_le_mul (hq.le e) (hr e) (abs_nonneg _) (by norm_num)).trans ?_
    linarith
  set E := ∑ e, q e * r e * y e with hE
  have hE1 : |E| ≤ δ / 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ e, δ / 2 * |y e| := sum_le_sum fun e _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hqr e) (abs_nonneg _)
      _ = _ := by rw [← mul_sum, y1, mul_one]
  set s := (F / 2 + c - t * A / 2 - E) / Δ with hs
  have hsΔ : s * Δ = F / 2 + c - t * A / 2 - E := div_mul_cancel₀ _ hΔ.ne'
  have hs1 : |s| ≤ 7 / 10 ^ 33 := by
    rw [hs, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    have h1 : |F / 2 + c - t * A / 2 - E| ≤ 7 * δ := by
      rw [abs_le] at ht hc hE1 ⊢
      constructor <;> linarith
    refine h1.trans ?_
    norm_num at hδΔ ⊢
    linarith
  have hsg (e : Cell n) : |s * g e| ≤ 7 / 10 ^ 33 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (g1 e)).trans hs1
  let ρ : Cell n → ℝ := fun e => (if e ∈ H then q e * (1 + r e) else 0) + s * g e
  have hin : ∀ e ∈ H, ρ e = q e + q e * r e + s * g e := fun e he => by
    simp only [ρ, if_pos he]
    ring
  have hout : ∀ e ∉ H, ρ e = 0 := fun e he => by
    simp only [ρ, if_neg he, goff e he]
    ring
  have hr1 (e : Cell n) : |r e| ≤ 1 / 4 := (hr e).trans (by
    norm_num at hκ ⊢
    linarith)
  have hmin : ∀ e ∈ H, δ / 2 ≤ ρ e := fun e he => by
    have h1 := (abs_le.mp (hr1 e)).1
    have h2 := (abs_le.mp (hsg e)).1
    have h3 : q e * (-(1 / 4)) ≤ q e * r e := mul_le_mul_of_nonneg_left h1 (hq.nonneg e)
    rw [hin e he]
    by_cases hh : Disjoint (latin L e) (hotSet L w)
    · have h4 : δ ≤ q e := by
        have := mul_nonneg ht0 (hp.nonneg e)
        change δ ≤ 1 - t + t * half L w e
        linarith
      rw [gcold e hh, mul_zero]
      linarith
    · have h4 : 1 / (7 * 10 ^ 30) ≤ q e := by
        have h5 := h.half_hot hL hn hP hh
        have h6 := mul_le_mul_of_nonneg_left h5 ht0
        have h7 : (0 : ℝ) ≤ 1 - t := by linarith
        change _ ≤ 1 - t + t * half L w e
        norm_num at h6 ⊢
        linarith
      norm_num at h2 h4 hδ1 ⊢
      linarith
  refine ⟨ρ, hq.density hL hn (by positivity) hκ' hqloss (hact.trans ?_) (fun e => ?_) hout (fun v hv => ?_) (fun e he => ?_),
    hmin, ?_⟩
  · have : 0 ≤ κ * n := by positivity
    linarith
  · by_cases he : e ∈ H
    · linarith [hmin e he]
    · rw [hout e he]
  · simp only [ρ]
    rw [sum_add_distrib, hrsum v hv, ← mul_sum, gsum, mul_zero, add_zero]
  · rw [hin e he, show q e + q e * r e + s * g e - q e = q e * r e + s * g e by ring]
    refine (abs_add_le _ _).trans ((add_le_add (hqr e) (hsg e)).trans ?_)
    norm_num at hδ1 ⊢
    linarith
  · have h1 : ∑ e ∈ H, ρ e * y e = ∑ e, ρ e * y e :=
      sum_subset (subset_univ H) fun e _ he => by rw [yoff e he, mul_zero]
    have h2 : ∑ e, y e = 0 := by
      rw [← sums_total (L := L) univ y 0]
      exact sum_eq_zero fun x _ => ysum _
    have h3 : ∑ e, q e * y e = t * A / 2 := by
      calc _ = (1 - t) * ∑ e, y e + t * ∑ e, half L w e * y e := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by simp only [q]; ring
        _ = _ := by
            rw [h2, h.moment hL hn hP ysum, hA]
            ring
    have h4 : ∑ e, ρ e * y e = ∑ e, q e * y e + E + s * ∑ e, g e * y e := by
      rw [hE, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ H
      · rw [hin e he]
        ring
      · rw [yoff e he]
        ring
    rw [h1, h4, h3, gy, hsΔ]
    ring

end

end Duplex.Weights
