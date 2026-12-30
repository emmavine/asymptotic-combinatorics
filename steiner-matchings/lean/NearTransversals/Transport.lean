module

public import NearTransversals.Contractions

@[expose] public section

/-!
# Transport of the cubic polynomial

The same bound applies at small and at large radii. The scale d will
be the square root of the total degree of the main power.
-/

namespace NearTransversals.Prox

open Contour

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tensor ι} {η d : ℝ}

def strength (η d : ℝ) : ℝ := (η^14 * d^2)⁻¹

def field (T : Tensor ι) (η d : ℝ) := cubic (quadratic T) (strength η d)

theorem strength_pos (hη : 0 < η) (hd : 0 < d) : 0 < strength η d := by
  unfold strength
  positivity

theorem field_positive (T : Tensor ι) (hη : 0 < η) (hd : 0 < d) :
    PositiveField (field T η d) :=
  (positive_quadratic T).positive (strength_pos hη hd).le

theorem field_symmetric (T : Tensor ι) (η d : ℝ) :
    SymmetricField (field T η d) := (positive_quadratic T).symmetric _

theorem field_growth (T : Tensor ι) (η d : ℝ) :
    LinearGrowth (fderiv ℝ (fderiv ℝ (field T η d))) := cubic_growth _ _

def spanRadius (T : Tensor ι) (η d : ℝ) (z : Space ι) :=
  d + ‖displacement (field T η d) z‖ + η * ‖z‖

theorem quadratic_resolve (T : Tensor ι) (hη : 0 < η) (hd : 0 < d) (z : Space ι) :
    ‖quadratic T (resolve (field T η d) z) (resolve (field T η d) z)‖ ≤
      η^6 * (spanRadius T η d z)^2 := by
  have he := (positive_quadratic T).small (strength_pos hη hd).le z
  change (η^14 * d^2)⁻¹ * ‖quadratic T (resolve (field T η d) z)
    (resolve (field T η d) z)‖^2 ≤ ‖z‖^2 at he
  rw [inv_mul_le_iff₀ (by positivity : 0 < η^14 * d^2)] at he
  have hh : ‖quadratic T (resolve (field T η d) z) (resolve (field T η d) z)‖ ≤
      η^6 * (d * (η * ‖z‖)) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact he.trans_eq (by ring)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sq]
  unfold spanRadius
  apply mul_le_mul <;> first | positivity | linarith [norm_nonneg (displacement (field T η d) z), mul_nonneg hη.le (norm_nonneg z)]

theorem tri_resolve (T : Tensor ι) (hη : 0 < η) (hd : 0 < d)
    (z y w : Space ι) (hy : ‖y‖ ≤ ‖z‖) (hw : ‖w‖ ≤ ‖z‖) :
    ‖tri T (resolve (field T η d) z) y w‖ ≤ η * (spanRadius T η d z)^3 := by
  let R := spanRadius T η d z
  have hR : 0 ≤ R := by unfold R spanRadius; positivity
  have hb : η * ‖z‖ ≤ R := by
    exact le_add_of_nonneg_left (by positivity)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (tri_sq_bound _ _ _ _).trans ?_
  calc
    _ ≤ η^6 * R^2 * ‖z‖^2 * ‖z‖^2 :=
      mul_le_mul (mul_le_mul (quadratic_resolve T hη hd z)
        (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity) (by positivity)
    _ = η^2 * R^2 * (η * ‖z‖)^4 := by ring
    _ ≤ η^2 * R^2 * R^4 := by gcongr
    _ = (η * R^3)^2 := by ring

theorem Contractive.delta (h : Contractive T) (x y : Space ι) {U : ℝ}
    (hu : ∀ b c, (b = x ∨ b = y) → (c = x ∨ c = y) → ‖tri T (x-y) b c‖ ≤ U) :
    ‖tri T x x x - tri T y y y‖ ≤ 3 * U := by
  rw [h.telescope]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu x x (.inl rfl) (.inl rfl))
      (hu x y (.inl rfl) (.inr rfl)))) (hu y y (.inr rfl) (.inr rfl))).trans_eq (by ring))

theorem Contractive.transport (h : Contractive T) (hη : 0 < η) (hη' : η ≤ 1) (hd : 0 < d)
    (z : Space ι) :
    let w := deform (field T η d) (η^2) z
    ‖tri T z z z - tri T w w w‖ ≤ 6 * η * (spanRadius T η d z)^3 := by
  let p := displacement (field T η d) z
  let w := deform (field T η d) (η^2) z
  let R := spanRadius T η d z
  have hp : ‖p‖ ≤ ‖z‖ := ((field_positive T hη hd).bounds z).2
  have hr : R = d + ‖p‖ + η * ‖z‖ := rfl
  have hR : 0 ≤ R := by rw [hr]; positivity
  have hpR : ‖p‖ ≤ R := by rw [hr]; linarith [mul_nonneg hη.le (norm_nonneg z)]
  have hw : w - p = η^2 • z := add_sub_cancel_right _ _
  have hw' : ‖w-p‖ = η^2 * ‖z‖ := by
    rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hwR : ‖w‖ ≤ R := by
    have hu := norm_add_le (w-p) p
    rw [sub_add_cancel, hw'] at hu
    rw [hr]
    linarith [mul_le_mul_of_nonneg_right (pow_le_of_le_one hη.le hη' (by decide : 2 ≠ 0))
      (norm_nonneg z)]
  have hx : z - p = resolve (field T η d) z := sub_sub_cancel _ _
  have h1 : ‖tri T z z z - tri T p p p‖ ≤ 3 * (η * R^3) := by
    apply h.delta
    intro b c hb hc
    rw [hx]
    apply tri_resolve T hη hd
    · rcases hb with rfl | rfl <;> first | exact le_rfl | exact hp
    · rcases hc with rfl | rfl <;> first | exact le_rfl | exact hp
  have h2 : ‖tri T w w w - tri T p p p‖ ≤ 3 * (η * R^3) := by
    apply h.delta
    intro b c hb hc
    have hb' : ‖b‖ ≤ R := hb.elim (fun e => e.symm ▸ hwR) (fun e => e.symm ▸ hpR)
    have hc' : ‖c‖ ≤ R := hc.elim (fun e => e.symm ▸ hwR) (fun e => e.symm ▸ hpR)
    have hu : ‖w-p‖ ≤ η * R := by
      rw [hw', pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hη.le
    refine (h.tri_bound _ _ _).trans ?_
    calc
      _ ≤ η * R * R * R := by gcongr
      _ = η * R^3 := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (tri T p p p) _).trans (by
    rw [norm_sub_rev (tri T p p p)]
    exact (add_le_add h1 h2).trans_eq (by ring))

end

end NearTransversals.Prox
