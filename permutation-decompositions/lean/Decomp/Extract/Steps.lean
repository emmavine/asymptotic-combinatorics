module

public import Decomp.Extract.Bridge
public import Decomp.Round.Regular

@[expose] public section

/-!
# Removing thin regular graphs from a sector

`Kept A₀ u₀ C A u`: `A ⊆ A₀` is `u`-regular and its energy is at least `(u / u₀) ^ (2 C)` times the one of `A₀`. This is stable when a thin regular
graph is removed (`Kept.step`), without any product or logarithm to estimate, and it gives a sector as long as `u ≥ u₀ n ^ (-δ)` (`Kept.sector`).
-/

set_option linter.unusedSectionVars false

namespace Decomp.Extract

open Finset Filter Topology Realization Realization.Slicing Decomp.Sector Decomp.Thin

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma ones_of {A : α → β → Prop} {x : α} {y : β} (h : A x y) : ones A x y = 1 := if_pos h

lemma ones_not {A : α → β → Prop} {x : α} {y : β} (h : ¬ A x y) : ones A x y = 0 := if_neg h

lemma ones_ne {A : α → β → Prop} {x : α} {y : β} (h : ones A x y ≠ 0) : A x y := by by_contra c; exact h (if_neg c)

lemma scaled_ne {A : α → β → Prop} {g : ℝ} {x : α} {y : β} (h : scaled A g x y ≠ 0) : A x y := by
  refine ones_ne fun c => h ?_
  rw [scaled, c, zero_div]

lemma ones_diff {A F : α → β → Prop} (hF : ∀ x y, F x y → A x y) (x : α) (y : β) : ones (fun x y => A x y ∧ ¬ F x y) x y = ones A x y - ones F x y := by
  by_cases h : F x y
  · rw [ones_not (fun c => c.2 h), ones_of (hF x y h), ones_of h, sub_self]
  · by_cases h' : A x y
    · rw [ones_of ⟨h', h⟩, ones_of h', ones_not h, sub_zero]
    · rw [ones_not (fun c => h' c.1), ones_not h', ones_not h, sub_zero]

/-- `(1 - x) ^ (2 C) ≤ 1 - C x` for `2 C x ≤ 1`. -/
lemma pow_bound {x C : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (C0 : 0 ≤ C) (h : 2 * C * x ≤ 1) : (1 - x) ^ (2 * C) ≤ 1 - C * x := by
  have h1 : (1 - x) ^ (2 * C) ≤ Real.exp (-x) ^ (2 * C) :=
    Real.rpow_le_rpow (by linarith) (Real.one_sub_le_exp_neg x) (by linarith)
  rw [← Real.exp_mul] at h1
  refine h1.trans ?_
  have t0 : 0 ≤ C * x := mul_nonneg C0 x0
  have e : -x * (2 * C) = -(2 * (C * x)) := by ring
  rw [e, Real.exp_neg]
  have h2 := Real.add_one_le_exp (2 * (C * x))
  rw [inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- **What remains of `A₀`.** -/
structure Kept (A₀ : α → β → Prop) (u₀ : ℕ) (C : ℝ) (A : α → β → Prop) (u : ℕ) : Prop where
  sub : ∀ x y, A x y → A₀ x y
  row : ∀ x, ∑ y, ones A x y = u
  col : ∀ y, ∑ x, ones A x y = u
  energy : ∀ f, ((u : ℝ) / u₀) ^ (2 * C) * En (ones A₀) f ≤ En (ones A) f

variable {A₀ A : α → β → Prop} {u₀ u : ℕ} {C a B D F : ℝ} {nn : ℕ → ℕ} {n : ℕ}

lemma Kept.init (h0 : 0 < u₀) (h : Bistochastic₂ (scaled A₀ u₀)) : Kept A₀ u₀ C A₀ u₀ := by
  have p : (0 : ℝ) < u₀ := by exact_mod_cast h0
  refine ⟨fun _ _ h => h, fun x => ?_, fun y => ?_, fun f => ?_⟩
  · have := h.row x
    simp only [scaled, ← sum_div] at this
    rwa [div_eq_one_iff_eq p.ne'] at this
  · have := h.col y
    simp only [scaled, ← sum_div] at this
    rwa [div_eq_one_iff_eq p.ne'] at this
  · rw [div_self p.ne', Real.one_rpow, one_mul]

/-- **One step**: a thin `e`-regular graph is removed. -/
lemma Kept.step (h : Kept A₀ u₀ C A u) (h0 : 0 < u₀) {R : α → β → Prop} (hR : ∀ x y, R x y → A x y) {u' e : ℕ} (hu : u = u' + e) (hu' : 0 < u')
    (hr : ∀ x, ∑ y, ones R x y = e) (hc : ∀ y, ∑ x, ones R x y = e) (hC : 1 ≤ C) (hs : 2 * e * C ≤ u)
    (ht : ∀ f, En (ones R) f ≤ e * C * En (scaled A u) f) : Kept A₀ u₀ C (fun x y => A x y ∧ ¬ R x y) u' := by
  have p0 : (0 : ℝ) < u₀ := by exact_mod_cast h0
  have p' : (0 : ℝ) < u' := by exact_mod_cast hu'
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have eu : (u : ℝ) = u' + e := by exact_mod_cast hu
  have p : (0 : ℝ) < u := by linarith
  refine ⟨fun x y h' => h.sub x y h'.1, fun x => ?_, fun y => ?_, fun f => ?_⟩
  · simp only [ones_diff hR, sum_sub_distrib, h.row, hr]; linarith
  · simp only [ones_diff hR, sum_sub_distrib, h.col, hc]; linarith
  · have E0 : 0 ≤ En (ones A) f := En_nonneg (ones_nonneg _) f
    have e1 : En (ones fun x y => A x y ∧ ¬ R x y) f = En (ones A) f - En (ones R) f := by
      simp only [En, ones_diff hR, sub_mul, sum_sub_distrib]
    have e2 : En (scaled A u) f = En (ones A) f / u := by rw [En_ones A p.ne']; field_simp
    have h1 := ht f
    rw [e2] at h1
    have x1 : (e : ℝ) / u ≤ 1 := by rw [div_le_one p]; linarith
    have h2 := pow_bound (div_nonneg e0 p.le) x1 (by linarith : 0 ≤ C) (by rw [← mul_div_assoc, div_le_one p]; linarith)
    have e3 : (u' : ℝ) / u₀ = (1 - e / u) * (u / u₀) := by rw [eu]; field_simp; ring
    rw [e3, Real.mul_rpow (by linarith) (by positivity), mul_assoc, e1]
    have h3 := mul_le_mul_of_nonneg_left (h.energy f) (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 - e / u) (2 * C))
    refine h3.trans ((mul_le_mul_of_nonneg_right h2 E0).trans ?_)
    have e4 : (1 - C * (e / u)) * En (ones A) f = En (ones A) f - e * C * (En (ones A) f / u) := by ring
    rw [e4]; linarith

/-- **The current sector**, with the same threshold function. -/
lemma Kept.sector (h : Kept A₀ u₀ C A u) (hY : IsSector a B D F nn n (scaled A₀ u₀)) (hn : 1 ≤ n) (hu : 0 < u) (hle : u ≤ u₀) {δ : ℝ} (hC : 0 ≤ C)
    (hδ : δ ≤ a / 2) (hδC : 2 * C * δ ≤ 1) (hlow : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ u) : IsSector (a / 2) (B + 1) D F nn n (scaled A u) := by
  have p : (0 : ℝ) < u := by exact_mod_cast hu
  have p0 : (0 : ℝ) < u₀ := by exact_mod_cast hu.trans_le hle
  have hle' : (u : ℝ) ≤ u₀ := by exact_mod_cast hle
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have A0 : ∀ x y, 0 ≤ scaled A u x y := fun x y => div_nonneg (ones_nonneg _ _ _) p.le
  have B0 := hY.bisto.nonneg
  have ratio : (u₀ : ℝ) / u ≤ (n : ℝ) ^ δ := by
    rw [div_le_iff₀ p]
    rw [Real.rpow_neg n0.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos hn _)] at hlow
    linarith
  have ent : ∀ x y, scaled A u x y ≤ (n : ℝ) ^ δ * scaled A₀ u₀ x y := by
    intro x y
    by_cases c : A x y
    · rw [scaled, scaled, ones_of c, ones_of (h.sub x y c), mul_one_div]
      calc (1 : ℝ) / u = u₀ / u / u₀ := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right ratio p0.le
    · rw [scaled, ones_not c, zero_div]
      exact mul_nonneg (rpow_pos hn _).le (B0 _ _)
  refine ⟨⟨⟨A0, fun x => ?_, fun y => ?_⟩, fun f => ?_, hY.size, fun C' hC' S T hS hT f g => ?_⟩, fun x y hxy => ?_⟩
  · simp only [scaled, ← sum_div, h.row, div_self p.ne']
  · simp only [scaled, ← sum_div, h.col, div_self p.ne']
  · obtain ⟨m, hm⟩ := hY.gap f
    refine ⟨m, ?_⟩
    have E0 := En_nonneg B0 f
    have h1 : (n : ℝ) ^ (-1 : ℝ) ≤ ((u : ℝ) / u₀) ^ (2 * C) := by
      have h2 : (n : ℝ) ^ (-δ) ≤ (u : ℝ) / u₀ := by rw [le_div_iff₀ p0]; linarith
      refine le_trans ?_ (Real.rpow_le_rpow (rpow_pos hn _).le h2 (by linarith))
      rw [← Real.rpow_mul n0.le]
      exact rpow_mono hn (by linarith)
    have h3 : ((u : ℝ) / u₀) ^ (2 * C) * En (scaled A₀ u₀) f ≤ En (scaled A u) f := by
      have h4 := h.energy f
      rw [En_ones A p.ne', En_ones A₀ p0.ne'] at h4
      have r0 : 0 ≤ ((u : ℝ) / u₀) ^ (2 * C) := by positivity
      have h5 := mul_le_mul_of_nonneg_right hle' (mul_nonneg r0 E0)
      refine le_of_mul_le_mul_left ?_ p
      calc _ ≤ _ := h5
        _ = _ := by ring
        _ ≤ _ := h4
    have e1 : (n : ℝ) ^ (-(B + 1)) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-B) := by rw [rpow_mul_rpow hn]; congr 1; ring
    rw [e1, mul_assoc]
    exact (mul_le_mul h1 hm (mul_nonneg (rpow_pos hn _).le (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans h3
  · have h1 := hY.dispersion C' hC' S T hS hT (fun x => |f x|) fun y => |g y|
    simp only [sq_abs] at h1
    have h2 : |∑ x ∈ S, ∑ y ∈ T, scaled A u x y * f x * g y| ≤ (n : ℝ) ^ δ * ∑ x ∈ S, ∑ y ∈ T, scaled A₀ u₀ x y * |f x| * |g y| := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (A0 x y), ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ent x y) (abs_nonneg _)) (abs_nonneg _)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow] at h3
    have FG : 0 ≤ (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2 := by positivity
    have h4 : ((n : ℝ) ^ δ) ^ 2 * ((n : ℝ) ^ (-a)) ^ 2 ≤ ((n : ℝ) ^ (-(a / 2))) ^ 2 := by
      rw [← mul_pow, rpow_mul_rpow hn]
      exact pow_le_pow_left₀ (rpow_pos hn _).le (rpow_mono hn (by linarith)) 2
    calc _ ≤ _ := h3
      _ ≤ ((n : ℝ) ^ δ) ^ 2 * (((n : ℝ) ^ (-a)) ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ((n : ℝ) ^ δ) ^ 2 * ((n : ℝ) ^ (-a)) ^ 2 * ((∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h4 FG).trans_eq (by ring)
  · have c := scaled_ne hxy
    have h1 := hY.floor x y (by rw [scaled, ones_of (h.sub x y c)]; positivity)
    refine h1.trans ?_
    rw [scaled, scaled, ones_of c, ones_of (h.sub x y c)]
    exact one_div_le_one_div_of_le p hle'

/-- The degree is at least a power of `n`: this is a consequence of the dispersion. -/
lemma degree_large [Nonempty α] (hY : IsSector a B D F nn n (scaled A₀ u₀)) (hn : 1 ≤ n) (hnn : nn 0 ≤ n) {δ : ℝ} (hδ : δ ≤ a / 2)
    (hu : 0 < u₀) {v : ℝ} (hlow : (u₀ : ℝ) * (n : ℝ) ^ (-δ) ≤ v) : (n : ℝ) ^ (a / 2) ≤ v := by
  have p0 : (0 : ℝ) < u₀ := by exact_mod_cast hu
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero ((hY.bisto.row x).trans_ne one_ne_zero)
  have h1 := hY.toIsWeakSector.entry_le hn hnn x y
  rw [scaled, ones_of (scaled_ne hy), Real.rpow_neg (Nat.cast_nonneg n), one_div, inv_le_inv₀ p0 (rpow_pos hn _)] at h1
  refine le_trans ?_ hlow
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (rpow_pos hn _).le)
  rw [rpow_mul_rpow hn]
  exact rpow_mono hn (by linarith)

end

end Decomp.Extract
