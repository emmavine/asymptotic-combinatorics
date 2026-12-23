module

public import ArcMarginals.Realization.Slicing.Reduction
public import ArcMarginals.Realization.Slicing.Moments

@[expose] public section

/-!
# The gap of the active graph (deterministic part of the slicing)
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Realization.Slicing

open Finset Matrix Filter Topology

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The walk. -/
def app (P : N → N → ℝ) (g : N → ℝ) (x : N) : ℝ := ∑ y, P x y * g y

/-- Dirichlet form, each edge counted once. -/
noncomputable def Qf (P : N → N → ℝ) (ξ g : N → ℝ) : ℝ :=
  (∑ x, ∑ y, P x y * ξ x * ξ y * (g x - g y) ^ 2) / 2

/-- The centered term `R_x(g)`. -/
def Rf (P : N → N → ℝ) (ξ : N → ℝ) (p : ℝ) (g : N → ℝ) (x : N) : ℝ :=
  ∑ y, P x y * (ξ y - p) * (g x - g y)

/-- A subspace of slow functions. -/
structure Slow (P : N → N → ℝ) (β : ℝ) (U : Set (N → ℝ)) (V : Submodule ℝ (N → ℝ)) : Prop where
  stable : ∀ g ∈ V, app P g ∈ V
  fast : ∀ z : N → ℝ, (∀ v ∈ V, ∑ x, z x * v x = 0) → ∑ x, z x * app P z x ≤ β * ∑ x, z x ^ 2

/-- Orthogonal decomposition of a function supported on the active set. -/
lemma decompose (V : Submodule ℝ (N → ℝ)) (ξ f : N → ℝ) (hξ : ∀ x, ξ x = 0 ∨ ξ x = 1)
    (hf : ∀ x, ξ x = 0 → f x = 0) :
    ∃ g ∈ V, ∃ z : N → ℝ, (∀ x, f x = ξ x * g x + z x) ∧ (∀ x, ξ x = 0 → z x = 0) ∧
      ∀ v ∈ V, ∑ x, z x * v x = 0 := by
  let e : (N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ N := (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm
  let M : (N → ℝ) →ₗ[ℝ] (N → ℝ) :=
    { toFun := fun g x => ξ x * g x
      map_add' := fun a b => by funext x; simp [mul_add]
      map_smul' := fun c a => by funext x; simp; ring }
  let K : Submodule ℝ (EuclideanSpace ℝ N) := V.map (e.toLinearMap.comp M)
  obtain ⟨a, ha, b, hb, hab⟩ := K.exists_add_mem_mem_orthogonal (e f)
  obtain ⟨g, hg, hga⟩ := Submodule.mem_map.1 ha
  set z : N → ℝ := fun x => f x - ξ x * g x with hz
  have hb' : b = e z := by
    have : b = e f - a := by rw [hab]; abel
    rw [this, ← hga]
    change e f - e (M g) = e z
    rw [← map_sub]; rfl
  have hz0 : ∀ x, ξ x = 0 → z x = 0 := fun x hx => by simp [hz, hf x hx, hx]
  refine ⟨g, hg, z, fun x => by simp [hz], hz0, fun v hv => ?_⟩
  have h1 : inner ℝ (e (M v)) b = 0 := hb _ (Submodule.mem_map.2 ⟨v, hv, rfl⟩)
  rw [hb', PiLp.inner_apply] at h1
  rw [← h1]
  refine sum_congr rfl fun x _ => ?_
  change z x * v x = z x * (ξ x * v x)
  rcases hξ x with h | h
  · rw [hz0 x h, zero_mul, zero_mul]
  · rw [h, one_mul]

section Walk

variable (P : N → N → ℝ) (hP0 : ∀ x y, 0 ≤ P x y) (hPs : ∀ x y, P x y = P y x) (hP1 : ∀ x, ∑ y, P x y = 1)

include hPs in
/-- The cross term, after symmetrization. -/
lemma cross (ξ a z : N → ℝ) :
    (∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * (z x - z y))) =
      2 * ∑ x, z x * ξ x * ∑ y, P x y * ξ y * (a x - a y) := by
  have h1 : ∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * z y) =
      - ∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * z x) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hPs y x]; ring
  have h2 : ∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * z x) =
      ∑ x, z x * ξ x * ∑ y, P x y * ξ y * (a x - a y) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have e : ∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * (z x - z y)) =
      ∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * z x) -
        ∑ x, ∑ y, P x y * ξ x * ξ y * ((a x - a y) * z y) := by
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e, h1, h2]
  ring

include hPs hP0 hP1 in
/-- **The gap of the active graph.** -/
theorem active_gap (ξ : N → ℝ) (hξ : ∀ x, ξ x = 0 ∨ ξ x = 1) {p l τ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hl : 0 < l) (hl1 : l ≤ 1) (hτ : τ ≤ p ^ 3 / 32) (V : Submodule ℝ (N → ℝ))
    (hV : Slow P (p / 4) Set.univ V)
    (hdeg : ∀ x, ξ x = 1 → p / 2 ≤ ∑ y, P x y * ξ y)
    (hgap : ∀ h : N → ℝ, ∃ m : ℝ, l * ∑ x, (h x - m) ^ 2 ≤ Qf P 1 h)
    (hQ : ∀ g ∈ V, p ^ 2 / 2 * Qf P 1 g ≤ Qf P ξ g)
    (hR : ∀ g ∈ V, ∑ x, Rf P ξ p g x ^ 2 ≤ τ * Qf P 1 g)
    (f : N → ℝ) : ∃ m : ℝ, p ^ 2 / 16 * l * ∑ x, ξ x * (f x - m) ^ 2 ≤ Qf P ξ f := by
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
  obtain ⟨m, hm⟩ := hgap g
  refine ⟨m, ?_⟩
  have hvar : ∑ x, ξ x * (f x - m) ^ 2 ≤ 2 * ∑ x, (g x - m) ^ 2 + 2 * Z := by
    rw [hZ, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rcases hξ x with h | h
    · rw [h, zero_mul]; positivity
    · have := hfz x
      simp only [hf0, h, one_mul] at this
      rw [h, one_mul, this]
      nlinarith [sq_nonneg (g x - m - z x)]
  have h1 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ p ^ 2 / 16 * l by positivity)
  have h2 : p ^ 2 * l * Z ≤ p * Z := by
    refine mul_le_mul_of_nonneg_right ?_ hZ0
    calc p ^ 2 * l ≤ p ^ 2 * 1 := mul_le_mul_of_nonneg_left hl1 (sq_nonneg _)
      _ ≤ p := by rw [mul_one, sq]; exact mul_le_of_le_one_left hp.le hp1
  have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ p ^ 2 / 8 by positivity)
  have h4 : 0 ≤ p ^ 2 * Qf P 1 g := mul_nonneg (sq_nonneg _) hQg0
  linarith

end Walk

end Realization.Slicing
