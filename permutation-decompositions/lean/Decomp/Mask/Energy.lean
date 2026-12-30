module

public import Decomp.Mask.Statement

@[expose] public section

/-!
# The energy on the active places: all functions

`active_energy` is the main estimate; its proof is adapted from the one of `Realization.Slicing.active_gap`, with a complete
conclusion. Consequences: the gap, the recognition of thin graphs, and the extension of cuts.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Mask

open Finset Matrix Realization Decomp.Sector
open Realization.Slicing hiding ind

variable {N : Type} [Fintype N] [DecidableEq N]

section Walk

variable (P : N → N → ℝ) (hP0 : ∀ x y, 0 ≤ P x y) (hPs : ∀ x y, P x y = P y x) (hP1 : ∀ x, ∑ y, P x y = 1)

include hPs hP0 hP1 in
/-- **The energy on the active places** controls the slow part and the orthogonal part. -/
theorem active_energy (ξ : N → ℝ) (hξ : ∀ x, ξ x = 0 ∨ ξ x = 1) {p τ : ℝ} (hp : 0 < p)
    (hτ : τ ≤ p ^ 3 / 32) (V : Submodule ℝ (N → ℝ))
    (hV : Slow P (p / 4) Set.univ V)
    (hdeg : ∀ x, ξ x = 1 → p / 2 ≤ ∑ y, P x y * ξ y)
    (hQ : ∀ g ∈ V, p ^ 2 / 2 * Qf P 1 g ≤ Qf P ξ g)
    (hR : ∀ g ∈ V, ∑ x, Rf P ξ p g x ^ 2 ≤ τ * Qf P 1 g)
    (f : N → ℝ) : ∃ g ∈ V, ∃ v : N → ℝ, (∀ x, ξ x = 1 → f x = g x + v x) ∧ (∀ x, ξ x = 0 → v x = 0) ∧
      p ^ 2 / 4 * Qf P 1 g + p / 8 * ∑ x, v x ^ 2 ≤ Qf P ξ f := by
  have hQf : ∀ h h' : N → ℝ, (∀ x, ξ x = 1 → h x = h' x) → Qf P ξ h = Qf P ξ h' := by
    intro h h' e
    unfold Qf
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases hξ x with hx | hx
    · rw [hx, mul_zero, zero_mul, zero_mul, zero_mul]
    rcases hξ y with hy | hy
    · rw [hy, mul_zero, zero_mul, zero_mul]
    rw [e x hx, e y hy]
  set f0 : N → ℝ := fun x => ξ x * f x with hf0
  obtain ⟨g, hg, z, hfz, hz0, horth⟩ := decompose V ξ f0 hξ (fun x hx => by simp [hf0, hx])
  have hξz : ∀ x, ξ x * z x = z x := fun x => by
    rcases hξ x with h | h
    · rw [hz0 x h, mul_zero]
    · rw [h, one_mul]
  -- the orthogonal part
  have hzz : p / 4 * ∑ x, z x ^ 2 ≤ Qf P ξ z := by
    have e : Qf P ξ z = (∑ x, z x ^ 2 * ∑ y, P x y * ξ y) - ∑ x, z x * app P z x := by
      have h1 : ∑ x, ∑ y, P x y * ξ x * ξ y * z x ^ 2 = ∑ x, z x ^ 2 * ∑ y, P x y * ξ y := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rcases hξ x with h | h
        · rw [hz0 x h]; ring
        · rw [h]; ring
      have h2 : ∑ x, ∑ y, P x y * ξ x * ξ y * z y ^ 2 = ∑ x, ∑ y, P x y * ξ x * ξ y * z x ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hPs y x]; ring
      have h3 : ∑ x, ∑ y, P x y * ξ x * ξ y * (z x * z y) = ∑ x, z x * app P z x := by
        refine sum_congr rfl fun x _ => ?_
        unfold app
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        calc P x y * ξ x * ξ y * (z x * z y) = P x y * ((ξ x * z x) * (ξ y * z y)) := by ring
          _ = _ := by rw [hξz, hξz]; ring
      have h4 : ∑ x, ∑ y, P x y * ξ x * ξ y * (z x - z y) ^ 2 =
          ∑ x, ∑ y, P x y * ξ x * ξ y * z x ^ 2 + ∑ x, ∑ y, P x y * ξ x * ξ y * z y ^ 2
          - 2 * ∑ x, ∑ y, P x y * ξ x * ξ y * (z x * z y) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      unfold Qf
      rw [h4, h2, h1, h3]; ring
    have h5 : p / 2 * ∑ x, z x ^ 2 ≤ ∑ x, z x ^ 2 * ∑ y, P x y * ξ y := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rcases hξ x with h | h
      · rw [hz0 x h]; simp
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hdeg x h) (sq_nonneg _)
    have h6 := hV.fast z horth
    rw [e]; linarith
  -- expansion
  set C := ∑ x, z x * Rf P ξ p g x with hC
  have hexp : Qf P ξ f = Qf P ξ g + 2 * C + Qf P ξ z := by
    have h1 : Qf P ξ f = Qf P ξ (fun x => g x + z x) := by
      refine hQf _ _ fun x hx => ?_
      have := hfz x
      simp only [hf0, hx, one_mul] at this
      exact this
    have h2 : Qf P ξ (fun x => g x + z x) = Qf P ξ g + Qf P ξ z +
        ∑ x, ∑ y, P x y * ξ x * ξ y * ((g x - g y) * (z x - z y)) := by
      unfold Qf
      have : ∑ x, ∑ y, P x y * ξ x * ξ y * (g x + z x - (g y + z y)) ^ 2 =
          ∑ x, ∑ y, P x y * ξ x * ξ y * (g x - g y) ^ 2 +
          ∑ x, ∑ y, P x y * ξ x * ξ y * (z x - z y) ^ 2 +
          2 * ∑ x, ∑ y, P x y * ξ x * ξ y * ((g x - g y) * (z x - z y)) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      rw [this]; ring
    have h3 : ∑ x, z x * ξ x * ∑ y, P x y * ξ y * (g x - g y) = C := by
      have e : ∀ x, z x * ξ x * ∑ y, P x y * ξ y * (g x - g y) =
          p * (z x * g x - z x * app P g x) + z x * Rf P ξ p g x := by
        intro x
        have : ∑ y, P x y * ξ y * (g x - g y) = p * (∑ y, P x y * (g x - g y)) + Rf P ξ p g x := by
          unfold Rf
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
        have h' : ∑ y, P x y * (g x - g y) = (∑ y, P x y) * g x - app P g x := by
          unfold app
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun y _ => by ring
        rw [h', hP1, one_mul] at this
        rw [this]
        calc z x * ξ x * (p * (g x - app P g x) + Rf P ξ p g x)
            = (ξ x * z x) * (p * (g x - app P g x) + Rf P ξ p g x) := by ring
          _ = _ := by rw [hξz]; ring
      rw [sum_congr rfl fun x _ => e x, sum_add_distrib, ← mul_sum, sum_sub_distrib,
        horth g hg, horth _ (hV.stable g hg), sub_zero, mul_zero, zero_add]
    rw [h1, h2, cross P hPs, h3]; ring
  have hQg0 : 0 ≤ Qf P 1 g := by
    unfold Qf
    refine div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => ?_) zero_le_two
    simp only [Pi.one_apply, mul_one]
    exact mul_nonneg (hP0 _ _) (sq_nonneg _)
  set Z := ∑ x, z x ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hcross : -(p / 8 * Z + p ^ 2 / 4 * Qf P 1 g) ≤ 2 * C := by
    have h1 : -(p / 8 * Z + 8 / p * ∑ x, Rf P ξ p g x ^ 2) ≤ 2 * C := by
      rw [hZ, hC, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
      refine sum_le_sum fun x _ => ?_
      have h0 : 0 ≤ p / 8 * (z x + 8 / p * Rf P ξ p g x) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have e : p / 8 * (z x + 8 / p * Rf P ξ p g x) ^ 2 =
          p / 8 * z x ^ 2 + 8 / p * Rf P ξ p g x ^ 2 + 2 * (z x * Rf P ξ p g x) := by
        field_simp; ring
      linarith
    have h2 : 8 / p * ∑ x, Rf P ξ p g x ^ 2 ≤ p ^ 2 / 4 * Qf P 1 g := by
      refine (mul_le_mul_of_nonneg_left ((hR g hg).trans (mul_le_mul_of_nonneg_right hτ hQg0))
        (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    linarith
  have hlow : p ^ 2 / 4 * Qf P 1 g + p / 8 * Z ≤ Qf P ξ f := by
    have := hQ g hg
    rw [hexp]; linarith
  refine ⟨g, hg, z, fun x hx => ?_, hz0, hlow⟩
  have := hfz x
  simp only [hf0, hx, one_mul] at this
  exact this

end Walk

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {Y : α → β → ℝ}

/-- The estimate `(∗)` for a set `S` of places. -/
def EnergyBound (Y : α → β → ℝ) (p : ℝ) (S : Finset (α ⊕ β)) : Prop :=
  ∀ f : α ⊕ β → ℝ, ∃ g ∈ slowSpace (placeWalk Y) (p / 4), ∃ v : α ⊕ β → ℝ, (∀ x ∈ S, f x = g x + v x) ∧ (∀ x ∉ S, v x = 0) ∧
    p ^ 2 / 4 * En Y g + p / 8 * ∑ x, v x ^ 2 ≤ En (cut Y S) f

lemma ind_one_iff (S : Finset (α ⊕ β)) (x : α ⊕ β) : ind S x = 1 ↔ x ∈ S := by unfold ind; split_ifs with h <;> simp [h]

lemma ind_zero_iff (S : Finset (α ⊕ β)) (x : α ⊕ β) : ind S x = 0 ↔ x ∉ S := by unfold ind; split_ifs with h <;> simp [h]

lemma Qf_one (Y : α → β → ℝ) (f : α ⊕ β → ℝ) : Qf (placeWalk Y) 1 f = En Y f := Q1_eq_En Y f

theorem energyBound_of (hY : Bistochastic₂ Y) {p τ : ℝ} (hp : 0 < p) (hτ : τ ≤ p ^ 3 / 32) (S : Finset (α ⊕ β))
    (hdeg : ∀ x, p / 2 ≤ ∑ y, placeWalk Y x y * ind S y)
    (hQ : ∀ g ∈ slowSpace (placeWalk Y) (p / 4), p ^ 2 / 2 * En Y g ≤ En (cut Y S) g)
    (hR : ∀ g ∈ slowSpace (placeWalk Y) (p / 4), ∑ x, Rf (placeWalk Y) (ind S) p g x ^ 2 ≤ τ * En Y g) : EnergyBound Y p S := by
  intro f
  obtain ⟨g, hg, v, h1, h2, h3⟩ := active_energy (placeWalk Y) (pw_nonneg hY) pw_symm (pw_sum hY) (ind S) (ind01 S) hp hτ
    (slowSpace (placeWalk Y) (p / 4)) (slow_slowSpace _ pw_symm (by positivity)) (fun x _ => hdeg x)
    (fun g hg => by rw [Qf_one, Qf_eq_En]; exact hQ g hg) (fun g hg => by rw [Qf_one]; exact hR g hg) f
  rw [Qf_one, Qf_eq_En] at h3
  exact ⟨g, hg, v, fun x hx => h1 x ((ind_one_iff S x).2 hx), fun x hx => h2 x ((ind_zero_iff S x).2 hx), h3⟩

/-- The gap on the active places. -/
theorem EnergyBound.gap {p l : ℝ} {S : Finset (α ⊕ β)} (H : EnergyBound Y p S) (hY : Bistochastic₂ Y) (hp : 0 < p) (hp1 : p ≤ 1) (l0 : 0 ≤ l)
    (l1 : l ≤ 1) (hg : ∀ f : α ⊕ β → ℝ, ∃ m : ℝ, l * ∑ x, (f x - m) ^ 2 ≤ En Y f) (f : α ⊕ β → ℝ) :
    ∃ m : ℝ, p ^ 2 / 16 * l * ∑ x ∈ S, (f x - m) ^ 2 ≤ En (cut Y S) f := by
  obtain ⟨g, _, v, h1, _, h3⟩ := H f
  obtain ⟨m, hm⟩ := hg g
  refine ⟨m, ?_⟩
  have v0 : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have b1 : ∑ x ∈ S, (f x - m) ^ 2 ≤ 2 * ∑ x, (g x - m) ^ 2 + 2 * ∑ x, v x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    calc ∑ x ∈ S, (f x - m) ^ 2 ≤ ∑ x ∈ S, (2 * (g x - m) ^ 2 + 2 * v x ^ 2) := sum_le_sum fun x hx => by
          rw [h1 x hx]; nlinarith [sq_nonneg (g x - m - v x)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have E0 := En_nonneg hY.nonneg g
  have c1 : p ^ 2 / 16 * l * (2 * ∑ x, v x ^ 2) ≤ p / 8 * ∑ x, v x ^ 2 := by
    have : p ^ 2 * l ≤ p := by nlinarith [mul_nonneg (sq_nonneg p) l0]
    nlinarith
  have c2 : p ^ 2 / 16 * l * (2 * ∑ x, (g x - m) ^ 2) ≤ p ^ 2 / 8 * En Y g := by
    calc _ = p ^ 2 / 8 * (l * ∑ x, (g x - m) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have c3 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ p ^ 2 / 16 * l by positivity)
  have c4 : 0 ≤ p ^ 2 * En Y g := by positivity
  linarith

/-- Thin graphs are recognized on the slow functions. -/
theorem EnergyBound.thin {p : ℝ} {S : Finset (α ⊕ β)} (H : EnergyBound Y p S) (hp : 0 < p) {M : α → β → ℝ} {C : ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (hS : ∀ x y, M x y ≠ 0 → .inl x ∈ S ∧ .inr y ∈ S) (hr : ∀ x, ∑ y, M x y ≤ C) (hc : ∀ y, ∑ x, M x y ≤ C)
    (C0 : 0 ≤ C) (hY : Bistochastic₂ Y) (hg : ∀ g ∈ slowSpace (placeWalk Y) (p / 4), En M g ≤ C * p * En Y g) (f : α ⊕ β → ℝ) :
    En M f ≤ 32 * C / p * En (cut Y S) f := by
  obtain ⟨g, gV, v, h1, _, h3⟩ := H f
  have e : En M f = En M fun x => g x + v x := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases c : M x y = 0
    · rw [c, zero_mul, zero_mul]
    · rw [h1 _ (hS x y c).1, h1 _ (hS x y c).2]
  have b1 := En_add_le hM g v
  have b2 := En_le_norm hM hr hc v
  have b3 := hg g gV
  have v0 : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have E0 := En_nonneg hY.nonneg g
  rw [e, div_mul_eq_mul_div, le_div_iff₀ hp]
  have c1 : En M (fun x => g x + v x) * p ≤ (2 * (C * p * En Y g) + 2 * (2 * C * ∑ x, v x ^ 2)) * p := by gcongr; linarith
  have c2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32 * C by linarith)
  have c3 : 0 ≤ C * (p ^ 2 * En Y g) := by positivity
  nlinarith

/-- **Extension of cuts**, before any correction of the degrees. -/
theorem EnergyBound.extend {p : ℝ} {S : Finset (α ⊕ β)} (H : EnergyBound Y p S) (hY : Bistochastic₂ Y) (hp : 0 < p) (hp1 : p ≤ 1)
    (hdeg : ∀ x, p / 2 ≤ ∑ y, placeWalk Y x y * ind S y) {U : Finset (α ⊕ β)} (hU : U ⊆ S) :
    ∃ U' : Finset (α ⊕ β), U' ∩ S = U ∧ En Y (ind U') ≤ 160 / p ^ 3 * En (cut Y S) (ind U) := by
  classical
  obtain ⟨g, gV, v, h1, h2, h3⟩ := H (ind U)
  set U' : Finset (α ⊕ β) := univ.filter fun x => if x ∈ S then x ∈ U else 1 / 2 < g x with hU'
  have mem : ∀ x, x ∈ U' ↔ if x ∈ S then x ∈ U else 1 / 2 < g x := fun x => by simp [hU']
  refine ⟨U', ?_, ?_⟩
  · ext x
    rw [mem_inter, mem]
    by_cases hx : x ∈ S
    · simp [hx]
    · exact ⟨fun c => absurd c.2 hx, fun c => absurd (hU c) hx⟩
  have v0 : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have E0 := En_nonneg hY.nonneg g
  set w : α ⊕ β → ℝ := fun x => ind U' x - g x with hw
  have wS : ∀ x ∈ S, w x = v x := by
    intro x hx
    have e : ind U' x = ind U x := by
      unfold ind
      exact if_congr (by rw [mem, if_pos hx]) rfl rfl
    simp only [hw, e, h1 x hx]; ring
  -- outside `S` the rounding is at most the distance to any element of `{0, 1}`
  have near : ∀ x ∉ S, ∀ y ∈ S, w x ^ 2 ≤ 2 * (g x - g y) ^ 2 + 2 * v y ^ 2 := by
    intro x hx y hy
    have hy' := h1 y hy
    have key : ∀ b : ℝ, (b = 0 ∨ b = 1) → w x ^ 2 ≤ (g x - b) ^ 2 := by
      intro b hb
      by_cases c : 1 / 2 < g x
      · have e : ind U' x = 1 := (ind_one_iff _ _).2 ((mem x).2 (by rw [if_neg hx]; exact c))
        simp only [hw, e]
        rcases hb with rfl | rfl <;> nlinarith
      · have e : ind U' x = 0 := (ind_zero_iff _ _).2 (fun c' => c (by have := (mem x).1 c'; rwa [if_neg hx] at this))
        simp only [hw, e]
        rcases hb with rfl | rfl <;> nlinarith
    have := key _ (ind01 U y)
    rw [hy'] at this
    nlinarith [sq_nonneg (g x - g y + v y)]
  have out : p / 2 * ∑ x ∈ Sᶜ, w x ^ 2 ≤ 4 * En Y g + 2 * ∑ x, v x ^ 2 := by
    have a1 : ∀ x ∈ Sᶜ, p / 2 * w x ^ 2 ≤ ∑ y, placeWalk Y x y * (2 * (g x - g y) ^ 2 + 2 * v y ^ 2) := by
      intro x hx
      refine (mul_le_mul_of_nonneg_right (hdeg x) (sq_nonneg _)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pw_nonneg hY _ _)
      by_cases hy : y ∈ S
      · rw [(ind_one_iff S y).2 hy, one_mul]; exact near x (mem_compl.1 hx) y hy
      · rw [(ind_zero_iff S y).2 hy, zero_mul]; positivity
    have a2 : ∑ x, ∑ y, placeWalk Y x y * (2 * (g x - g y) ^ 2 + 2 * v y ^ 2) = 4 * En Y g + 2 * ∑ x, v x ^ 2 := by
      have e1 : ∑ x, ∑ y, placeWalk Y x y * (g x - g y) ^ 2 = 2 * En Y g := by rw [← Q1_eq_En, Q1_eq]; ring
      have e2 : ∑ x, ∑ y, placeWalk Y x y * v y ^ 2 = ∑ y, v y ^ 2 := by
        rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [← sum_mul, pw_sum' hY, one_mul]
      have e3 : ∑ x, ∑ y, placeWalk Y x y * (2 * (g x - g y) ^ 2 + 2 * v y ^ 2)
          = 2 * ∑ x, ∑ y, placeWalk Y x y * (g x - g y) ^ 2 + 2 * ∑ x, ∑ y, placeWalk Y x y * v y ^ 2 := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [e3, e1, e2]; ring
    rw [mul_sum, ← a2]
    exact (sum_le_sum a1).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sum_nonneg fun y _ =>
      mul_nonneg (pw_nonneg hY _ _) (by positivity))
  have tot : p * ∑ x, w x ^ 2 ≤ 8 * En Y g + 5 * ∑ x, v x ^ 2 := by
    have s1 : ∑ x, w x ^ 2 = ∑ x ∈ S, w x ^ 2 + ∑ x ∈ Sᶜ, w x ^ 2 := (sum_add_sum_compl S _).symm
    have s2 : ∑ x ∈ S, w x ^ 2 ≤ ∑ x, v x ^ 2 := by
      rw [sum_congr rfl fun x hx => by rw [wS x hx]]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have s3 : p * ∑ x ∈ S, w x ^ 2 ≤ ∑ x, v x ^ 2 := by
      have : 0 ≤ ∑ x ∈ S, w x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    rw [s1]; linarith
  have b1 : En Y (ind U') ≤ 2 * En Y g + 4 * ∑ x, w x ^ 2 := by
    have e : ind U' = fun x => g x + w x := by funext x; simp only [hw]; ring
    have h4 := En_le_norm hY.nonneg (fun x => (hY.row x).le) (fun y => (hY.col y).le) w
    rw [e]
    linarith [En_add_le hY.nonneg g w]
  have b2 : p * En Y (ind U') ≤ 34 * En Y g + 20 * ∑ x, v x ^ 2 := by nlinarith
  have b3 : p ^ 2 * (34 * En Y g + 20 * ∑ x, v x ^ 2) ≤ 160 * En (cut Y S) (ind U) := by
    have : p ^ 2 ≤ p := by nlinarith
    have : p ^ 2 * ∑ x, v x ^ 2 ≤ p * ∑ x, v x ^ 2 := mul_le_mul_of_nonneg_right this v0
    have : 0 ≤ p ^ 2 * En Y g := by positivity
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left b2 (sq_nonneg p)
  nlinarith

end Decomp.Mask
