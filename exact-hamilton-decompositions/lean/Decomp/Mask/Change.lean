module

public import Decomp.Mask.Energy

@[expose] public section

/-!
# Changing the active set at few places of each ball

`gapSet S S₁` is the set `T` of the changed places, and `spread Y S S₁ = 1_T + P 1_T`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Realization Decomp.Sector
open Realization.Slicing hiding ind

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ} {S S₁ : Finset (α ⊕ β)}

/-- The degree of a place towards the active places. -/
def dg (Y : α → β → ℝ) (S : Finset (α ⊕ β)) (x : α ⊕ β) : ℝ := ∑ y, placeWalk Y x y * ind S y

/-- The defect of the degrees in `cut Y S / p`, with the sign of the side. -/
def defect (Y : α → β → ℝ) (p : ℝ) (S : Finset (α ⊕ β)) (x : α ⊕ β) : ℝ := sg x * ind S x * (1 - dg Y S x / p)

/-- The changed places. -/
def gapSet (S S₁ : Finset (α ⊕ β)) : Finset (α ⊕ β) := univ.filter fun y => ¬(y ∈ S ↔ y ∈ S₁)

/-- `1_T + P 1_T`. -/
def spread (Y : α → β → ℝ) (T : Finset (α ⊕ β)) (x : α ⊕ β) : ℝ := ind T x + ∑ y, placeWalk Y x y * ind T y

lemma mem_gapSet (S S₁ : Finset (α ⊕ β)) (y : α ⊕ β) : y ∈ gapSet S S₁ ↔ ¬(y ∈ S ↔ y ∈ S₁) := by simp [gapSet]

lemma ind_diff (S S₁ : Finset (α ⊕ β)) (x : α ⊕ β) : |ind S x - ind S₁ x| ≤ ind (gapSet S S₁) x := by
  unfold ind gapSet
  by_cases a : x ∈ S <;> by_cases b : x ∈ S₁ <;> simp [a, b]

lemma ind_mono {T T' : Finset (α ⊕ β)} (h : T ⊆ T') (x : α ⊕ β) : ind T x ≤ ind T' x := by
  unfold ind
  by_cases a : x ∈ T
  · simp [a, h a]
  · rw [if_neg a]; split_ifs <;> norm_num

lemma spread_nonneg (hY : Bistochastic₂ Y) (T : Finset (α ⊕ β)) (x : α ⊕ β) : 0 ≤ spread Y T x :=
  add_nonneg (ind_nonneg _ _) (sum_nonneg fun _ _ => mul_nonneg (pw_nonneg hY _ _) (ind_nonneg _ _))

lemma dg_nonneg (hY : Bistochastic₂ Y) (S : Finset (α ⊕ β)) (x : α ⊕ β) : 0 ≤ dg Y S x :=
  sum_nonneg fun _ _ => mul_nonneg (pw_nonneg hY _ _) (ind_nonneg _ _)

lemma dg_le_one (hY : Bistochastic₂ Y) (S : Finset (α ⊕ β)) (x : α ⊕ β) : dg Y S x ≤ 1 := by
  rw [← pw_sum hY x]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (pw_nonneg hY _ _) (ind_le_one _ _)

lemma dg_change (hY : Bistochastic₂ Y) (S S₁ : Finset (α ⊕ β)) (x : α ⊕ β) :
    |dg Y S x - dg Y S₁ x| ≤ ∑ y, placeWalk Y x y * ind (gapSet S S₁) y := by
  unfold dg
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (pw_nonneg hY _ _)]
  exact mul_le_mul_of_nonneg_left (ind_diff _ _ _) (pw_nonneg hY _ _)

/-- The change of the defect. -/
lemma defect_change (hY : Bistochastic₂ Y) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (S S₁ : Finset (α ⊕ β)) (x : α ⊕ β) :
    |defect Y p S x - defect Y p S₁ x| ≤ 3 / p * spread Y (gapSet S S₁) x := by
  have one : ∀ S' : Finset (α ⊕ β), |1 - dg Y S' x / p| ≤ 1 / p := by
    intro S'
    have a1 := div_nonneg (dg_nonneg hY S' x) hp.le
    have a2 := div_le_div_of_nonneg_right (dg_le_one hY S' x) hp.le
    have a3 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have P0 : 0 ≤ ∑ y, placeWalk Y x y * ind (gapSet S S₁) y := sum_nonneg fun _ _ => mul_nonneg (pw_nonneg hY _ _) (ind_nonneg _ _)
  have q0 : 0 < 1 / p := by positivity
  have e : defect Y p S x - defect Y p S₁ x
      = sg x * ((ind S x - ind S₁ x) * (1 - dg Y S x / p) - ind S₁ x * ((dg Y S x - dg Y S₁ x) / p)) := by unfold defect; ring
  rw [e, abs_mul, abs_sg, one_mul]
  refine (abs_sub _ _).trans ?_
  have b1 : |(ind S x - ind S₁ x) * (1 - dg Y S x / p)| ≤ ind (gapSet S S₁) x * (1 / p) := by
    rw [abs_mul]; exact mul_le_mul (ind_diff _ _ _) (one S) (abs_nonneg _) (ind_nonneg _ _)
  have b2 : |ind S₁ x * ((dg Y S x - dg Y S₁ x) / p)| ≤ (∑ y, placeWalk Y x y * ind (gapSet S S₁) y) * (1 / p) := by
    rw [abs_mul, abs_of_nonneg (ind_nonneg _ _), abs_div, abs_of_pos hp]
    refine (mul_le_of_le_one_left (by positivity) (ind_le_one _ _)).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (dg_change hY S S₁ x) q0.le
  have b3 : 3 / p * spread Y (gapSet S S₁) x = 3 * (ind (gapSet S S₁) x * (1 / p) + (∑ y, placeWalk Y x y * ind (gapSet S S₁) y) * (1 / p)) := by
    unfold spread; ring
  rw [b3]
  have b4 := mul_nonneg (ind_nonneg (gapSet S S₁) x) q0.le
  have b5 := mul_nonneg P0 q0.le
  linarith

/-! ## Energies -/

lemma double_sum (hY : Bistochastic₂ Y) (T : Finset (α ⊕ β)) (g : α ⊕ β → ℝ) :
    ∑ x, ∑ y, placeWalk Y x y * ind T y * (g x ^ 2 + g y ^ 2) = ∑ x, spread Y T x * g x ^ 2 := by
  have e1 : ∑ x, ∑ y, placeWalk Y x y * ind T y * g y ^ 2 = ∑ y, ind T y * g y ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_assoc]
    rw [← sum_mul, pw_sum' hY, one_mul]
  have e2 : ∑ x, ∑ y, placeWalk Y x y * ind T y * g x ^ 2 = ∑ x, (∑ y, placeWalk Y x y * ind T y) * g x ^ 2 :=
    sum_congr rfl fun x _ => by rw [sum_mul]
  simp only [mul_add, sum_add_distrib, spread, add_mul]
  rw [e1, e2]; ring

/-- The change of the energy on the active places. -/
lemma energy_change (hY : Bistochastic₂ Y) (S S₁ : Finset (α ⊕ β)) (g : α ⊕ β → ℝ) :
    |En (cut Y S) g - En (cut Y S₁) g| ≤ 2 * ∑ x, spread Y (gapSet S S₁) x * g x ^ 2 := by
  set T := gapSet S S₁ with hT
  rw [← Qf_eq_En, ← Qf_eq_En]
  unfold Qf
  rw [← sub_div, abs_div, abs_two, div_le_iff₀ two_pos, ← sum_sub_distrib]
  have key : ∀ x y, |placeWalk Y x y * ind S x * ind S y * (g x - g y) ^ 2 - placeWalk Y x y * ind S₁ x * ind S₁ y * (g x - g y) ^ 2|
      ≤ 2 * (placeWalk Y x y * ind T x * (g x ^ 2 + g y ^ 2)) + 2 * (placeWalk Y x y * ind T y * (g x ^ 2 + g y ^ 2)) := by
    intro x y
    have w := pw_nonneg hY x y
    have a1 := ind_diff S S₁ x
    have a2 := ind_diff S S₁ y
    have a3 : |ind S x * ind S y - ind S₁ x * ind S₁ y| ≤ ind T x + ind T y := by
      have e : ind S x * ind S y - ind S₁ x * ind S₁ y = (ind S x - ind S₁ x) * ind S y + ind S₁ x * (ind S y - ind S₁ y) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (ind_nonneg S y)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ind_le_one _ _)).trans a1
      · rw [abs_mul, abs_of_nonneg (ind_nonneg S₁ x)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _ _)).trans a2
    have e : placeWalk Y x y * ind S x * ind S y * (g x - g y) ^ 2 - placeWalk Y x y * ind S₁ x * ind S₁ y * (g x - g y) ^ 2
        = placeWalk Y x y * (g x - g y) ^ 2 * (ind S x * ind S y - ind S₁ x * ind S₁ y) := by ring
    have sq2 : (g x - g y) ^ 2 ≤ 2 * (g x ^ 2 + g y ^ 2) := by nlinarith [sq_nonneg (g x + g y)]
    have t0 : 0 ≤ ind T x + ind T y := add_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg w (sq_nonneg _))]
    calc _ ≤ placeWalk Y x y * (2 * (g x ^ 2 + g y ^ 2)) * (ind T x + ind T y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left sq2 w) a3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have sym : ∑ x, ∑ y, placeWalk Y x y * ind T x * (g x ^ 2 + g y ^ 2) = ∑ x, ∑ y, placeWalk Y x y * ind T y * (g x ^ 2 + g y ^ 2) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [pw_symm y x]; ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x, ∑ y, (2 * (placeWalk Y x y * ind T x * (g x ^ 2 + g y ^ 2)) + 2 * (placeWalk Y x y * ind T y * (g x ^ 2 + g y ^ 2))) := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => key x y)
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum]
        rw [sym, double_sum hY]; ring

/-- The change of the centred terms. -/
lemma rf_change (hY : Bistochastic₂ Y) (p : ℝ) (S S₁ : Finset (α ⊕ β)) (g : α ⊕ β → ℝ) :
    ∑ x, Rf (placeWalk Y) (ind S) p g x ^ 2 ≤ 2 * ∑ x, Rf (placeWalk Y) (ind S₁) p g x ^ 2 + 4 * ∑ x, spread Y (gapSet S S₁) x * g x ^ 2 := by
  set T := gapSet S S₁ with hT
  have d : ∀ x, (Rf (placeWalk Y) (ind S) p g x - Rf (placeWalk Y) (ind S₁) p g x) ^ 2
      ≤ ∑ y, 2 * (placeWalk Y x y * ind T y * (g x ^ 2 + g y ^ 2)) := by
    intro x
    have e : Rf (placeWalk Y) (ind S) p g x - Rf (placeWalk Y) (ind S₁) p g x = ∑ y, placeWalk Y x y * (ind S y - ind S₁ y) * (g x - g y) := by
      unfold Rf
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e]
    have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (r := fun y => placeWalk Y x y * (ind S y - ind S₁ y) * (g x - g y))
      (f := fun y => placeWalk Y x y) (g := fun y => placeWalk Y x y * (ind S y - ind S₁ y) ^ 2 * (g x - g y) ^ 2)
      (fun y _ => pw_nonneg hY _ _) (fun y _ => mul_nonneg (mul_nonneg (pw_nonneg hY _ _) (sq_nonneg _)) (sq_nonneg _)) (fun y _ => by ring)
    rw [pw_sum hY, one_mul] at cs
    refine cs.trans (sum_le_sum fun y _ => ?_)
    have a1 : (ind S y - ind S₁ y) ^ 2 ≤ ind T y := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (ind_diff S S₁ y) 2
      rw [sq_abs] at h1
      refine h1.trans ?_
      rcases ind01 (gapSet S S₁) y with h | h <;> rw [h] <;> norm_num
    have sq2 : (g x - g y) ^ 2 ≤ 2 * (g x ^ 2 + g y ^ 2) := by nlinarith [sq_nonneg (g x + g y)]
    calc _ ≤ placeWalk Y x y * ind T y * (2 * (g x ^ 2 + g y ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a1 (pw_nonneg hY _ _)) sq2 (sq_nonneg _) (mul_nonneg (pw_nonneg hY _ _) (ind_nonneg _ _))
      _ = _ := by ring
  have s : ∑ x, (Rf (placeWalk Y) (ind S) p g x - Rf (placeWalk Y) (ind S₁) p g x) ^ 2 ≤ 2 * ∑ x, spread Y T x * g x ^ 2 := by
    refine (sum_le_sum fun x _ => d x).trans (le_of_eq ?_)
    simp only [← mul_sum]
    rw [double_sum hY]
  calc _ ≤ ∑ x, (2 * Rf (placeWalk Y) (ind S₁) p g x ^ 2 + 2 * (Rf (placeWalk Y) (ind S) p g x - Rf (placeWalk Y) (ind S₁) p g x) ^ 2) :=
        sum_le_sum fun x _ => by nlinarith [sq_nonneg (Rf (placeWalk Y) (ind S) p g x - 2 * Rf (placeWalk Y) (ind S₁) p g x)]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

/-! ## Spreading of the changed places -/

variable {j : ℕ} {r ε b : ℝ}

/-- Mass of the changed places seen after `i ≤ j` steps. -/
lemma Near.step (hY : Bistochastic₂ Y) (h : Near Y j r S S₁) {i : ℕ} (hi : i ≤ j) (he : ∀ u v, (Mw Y ^ i) u v ≤ ε) (ε0 : 0 ≤ ε) (x : α ⊕ β) :
    ((Mw Y ^ i) *ᵥ ind (gapSet S S₁)) x ≤ r * ε := by
  classical
  change ∑ y, (Mw Y ^ i) x y * ind (gapSet S S₁) y ≤ _
  have e : ∑ y, (Mw Y ^ i) x y * ind (gapSet S S₁) y ≤ ∑ _y ∈ univ.filter (fun y => y ∈ ball Y j x ∧ ¬(y ∈ S ↔ y ∈ S₁)), ε := by
    rw [sum_filter]
    refine sum_le_sum fun y _ => ?_
    by_cases c : (Mw Y ^ i) x y = 0
    · rw [c, zero_mul]; split_ifs; exacts [ε0, le_rfl]
    have hb := ball_mono hY hi x (Mpow_ball hY i c)
    by_cases d : y ∈ S ↔ y ∈ S₁
    · have : ind (gapSet S S₁) y = 0 := (ind_zero_iff _ _).2 fun c => (mem_gapSet S S₁ y).1 c d
      rw [this, mul_zero]; split_ifs; exacts [ε0, le_rfl]
    · have : ind (gapSet S S₁) y = 1 := (ind_one_iff _ _).2 ((mem_gapSet S S₁ y).2 d)
      rw [this, mul_one, if_pos ⟨hb, d⟩]; exact he x y
  refine e.trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x) ε0

/-- The same after `i ≥ j` steps. -/
lemma Near.later (hY : Bistochastic₂ Y) (h : Near Y j r S S₁) (he : ∀ u v, (Mw Y ^ j) u v ≤ ε) (ε0 : 0 ≤ ε) (r0 : 0 ≤ r) {i : ℕ} (hi : j ≤ i)
    (x : α ⊕ β) : ((Mw Y ^ i) *ᵥ ind (gapSet S S₁)) x ≤ r * ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add, ← mulVec_mulVec]
  refine (le_abs_self _).trans (walk_contract hY k (fun y => ?_) x)
  have nn : 0 ≤ ((Mw Y ^ j) *ᵥ ind (gapSet S S₁)) y := sum_nonneg fun z _ => mul_nonneg (Mpow_nonneg hY _ _ _) (ind_nonneg _ _)
  rw [abs_of_nonneg nn]
  exact h.step hY le_rfl he ε0 y

lemma spread_eq (T : Finset (α ⊕ β)) : spread Y T = ind T + Mw Y *ᵥ ind T := rfl

lemma Near.spread_later (hY : Bistochastic₂ Y) (h : Near Y j r S S₁) (he : ∀ u v, (Mw Y ^ j) u v ≤ ε) (ε0 : 0 ≤ ε) (r0 : 0 ≤ r) {i : ℕ} (hi : j ≤ i)
    (x : α ⊕ β) : ((Mw Y ^ i) *ᵥ spread Y (gapSet S S₁)) x ≤ 2 * (r * ε) := by
  rw [spread_eq, mulVec_add, Pi.add_apply, mulVec_mulVec, ← pow_succ]
  have a1 := h.later hY he ε0 r0 hi x
  have a2 := h.later hY he ε0 r0 (hi.trans (Nat.le_succ i)) x
  linarith

end

end Decomp.Mask
