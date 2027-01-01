module

public import BlockLaws.High.Active
public import BlockLaws.High.Characteristic

@[expose] public section

/-!
# Mean loss conditional on the paired rows

We cap the per-column exponent so that its sum at any fixed symbol
stays uniformly bounded. This yields a linear lower bound in the total
number of active isolated occurrences.
-/

namespace BlockLaws.High

open Finset Exposure Real

noncomputable section

variable {n D i j l : ℕ} {u h L δ : ℝ} {A : Array3 n D} {v : Mark D}
    {T : Pair D i j → ℝ} {q : Colour j → ℝ} {S : Finset (Fin n)} {a : Fin i} {b : Fin j}

/-- The capped exponent for one isolated column. -/
def intensity (L h : ℝ) (l : ℕ) (u : ℝ) : ℝ :=
  gap L * scaleLoss l u / ((l:ℝ) * h^2)

theorem intensity_pos (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (hu : 0 < u) :
    0 < intensity L h l u := by
  have := gap_pos hL
  have := scaleLoss_pos hl hu
  unfold intensity
  positivity

theorem intensity_le (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (u : ℝ) :
    2 * intensity L h l u ≤ 1 / h^2 * (2 * gap L * u^2) := by
  have hg := gap_pos hL
  unfold intensity scaleLoss
  calc
    _ ≤ 2 * (gap L * ((l:ℝ)*u^2) / ((l:ℝ)*h^2)) := by gcongr; exact min_le_right _ _
    _ = _ := by
      have hℓ : 0 < (l:ℝ) := by positivity
      have hh' : 0 < h := by linarith
      field_simp

theorem column_decay (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hq : IsLaw q) (hq' : ∀ c, 1 ≤ h * q c) (hv : v ≠ 0)
    (hsep : 2 * gap L * u^2 ≤ 1 - cos (markPhase v (fun d => T (d,a,b))))
    (A : Array3 n D) (S : Finset (Fin n)) (R : Pairing n i) (z y : Fin n) :
    ‖wave q (column A T S R z y)‖ ≤ exp (-(activeAt A v S a R z y * intensity L h l u)) := by
  apply wave_bound hq _ (some b) none
  rw [column_none, sub_zero]
  rcases activeAt_cases S a R z y A hv T b with he | ⟨he,hc⟩
  · rw [he,zero_mul,mul_zero]
    exact mul_nonneg (mul_nonneg (hq.1 _) (hq.1 _)) (sub_nonneg.mpr (cos_le_one _))
  · rw [he,one_mul,hc]
    exact (intensity_le hL hh hl u).trans
      (mul_le_mul (atom_pair_lower hh hq' _ _) hsep
        (by have := gap_pos hL; positivity) (mul_nonneg (hq.1 _) (hq.1 _)))

theorem intensity_sum_le (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (hu : 0 < u)
    {N : ℝ} (hN : N ≤ (l:ℝ) * L) :
    N * intensity L h l u ≤ gap L * L := by
  have hg := gap_pos hL
  have hℓ : 0 < (l:ℝ) := by positivity
  have hh' : 0 < h := by linarith
  calc
    _ ≤ (l:ℝ) * L * intensity L h l u :=
      mul_le_mul_of_nonneg_right hN (intensity_pos hL hh hl hu).le
    _ ≤ (l:ℝ) * L * (gap L * 1 / ((l:ℝ)*h^2)) := by
      unfold intensity scaleLoss
      gcongr
      exact min_le_left _ _
    _ = gap L * L / h^2 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ hh)

theorem symbol_mean (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (hu : 0 < u)
    (hq : IsLaw q) (hq' : ∀ c, 1 ≤ h * q c) (hv : v ≠ 0)
    (hsep : 2 * gap L * u^2 ≤ 1 - cos (markPhase v (fun d => T (d,a,b))))
    (hA : Bounded A L) (hs : S.card = l) (R : Pairing n i) (z : Fin n) :
    activeCount A v S a R z * (slope L * scaleLoss l u / ((l:ℝ) * h^2)) ≤
      avg (iid q) (fun Y => 1 - cos (drift A T S R z Y)) := by
  have hw := wave_mean hq (column A T S R z)
    (fun y => activeAt A v S a R z y * intensity L h l u)
    (column_decay hL hh hl hq hq' hv hsep A S R z)
  rw [← sum_mul] at hw
  have hnn := mul_nonneg (activeCount_nn S a R z A v) (intensity_pos hL hh hl hu).le
  have hle := activeCount_le S a R z hA hv
  rw [hs] at hle
  refine le_trans ?_ ((linear_loss hnn (intensity_sum_le hL hh hl hu hle)).trans hw)
  unfold slope intensity
  exact le_of_eq (by ring)

theorem coupled_mean (hL : 1 ≤ L) (hh : 1 ≤ h) (hl : 1 ≤ l) (hu : 0 < u)
    (hq : IsLaw q) (hq' : ∀ c, 1 ≤ h * q c) (hv : v ≠ 0)
    (hsep : 2 * gap L * u^2 ≤ 1 - cos (markPhase v (fun d => T (d,a,b))))
    (hA : Bounded A L) (hs : S.card = l) {R : Pairing n i}
    (hr : activeLevel δ * l * n / h^2 ≤ activeWeight A v S a R) :
    meanLevel L δ * n * scaleLoss l u / h^4 ≤ avg (iid q) (coupledLoss A T S R) := by
  have hm := sum_le_sum (s := univ) (fun z _ =>
    symbol_mean hL hh hl hu hq hq' hv hsep hA hs R z)
  rw [← sum_mul, activeCount_sum] at hm
  unfold coupledLoss
  rw [avg_sum]
  have hℓ : 0 < (l:ℝ) := by positivity
  have hh' : 0 < h := by linarith
  have hd := slope_pos hL
  have hu' := scaleLoss_pos hl hu
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hr (by positivity)) hm)
  unfold meanLevel
  apply le_of_eq
  field_simp

end
end BlockLaws.High
