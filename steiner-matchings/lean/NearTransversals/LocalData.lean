module

public import NearTransversals.Transport
public import NearTransversals.Radial

@[expose] public section

/-!
# Hypotheses on the two polynomials in the localization estimate

A test can be large only at points where the cubic polynomial is small.
The scaling factor A allows a single formulation for the two geometries.
-/

namespace NearTransversals.Prox

open Contour Real

noncomputable section

variable {ι : Type*} [Fintype ι]

structure Located (T : Tensor ι) (δ A C : ℝ) (m e : ℕ) (H P : Vec ι → ℂ) : Prop where
  ctrl : Contractive T
  scale : 1/6 ≤ A
  nonneg : 0 ≤ C
  difference : ∀ x y : Space ι, ‖H (readVec x) - H (readVec y)‖ ≤
    ‖tri T x x x - tri T y y y‖
  cap : ∀ y : Space ι, ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
    b * ‖H (readVec y)‖ ≤ (1-δ)*A*‖y‖^3 ∧
    ‖P (readVec y)‖ ≤ C * (b*A*‖y‖^3)^m * ‖y‖^e

variable {T : Tensor ι} {δ ρ η d A C : ℝ} {m e : ℕ} {H P : Vec ι → ℂ}

theorem Located.apos (h : Located T δ A C m e H P) : 0 < A := by linarith [h.scale]

theorem Gaps.base (g : Gaps δ ρ η) {u r D A b X Y : ℝ} (ha : 1/6 ≤ A)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hu' : u ≤ D) (hr' : r ≤ D) (he : |u-r| ≤ η*D)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hy : b*Y ≤ (1-δ)*A*u^3) (hdiff : X-Y ≤ 6*η*D^3) :
    X * (b*A*u^3) ≤ A^2 * ((1-δ)*r^6 + 42*η*D^6) := by
  have ha' : 0 < A := by linarith
  have hD := hu.trans hu'
  have hn := g.small
  have hX : b * X ≤ (1-δ)*A*u^3 + 36*η*A*D^3 := by
    have hh := (mul_le_mul_of_nonneg_left hdiff hb).trans
      (mul_le_of_le_one_left (by positivity) hb')
    have h6 := mul_le_mul_of_nonneg_right (show 6 ≤ 36*A by linarith) (show 0 ≤ η*D^3 by positivity)
    linarith
  have hu6 := sixth_perturbation hu hr hu' hr' he
  have hu3 := pow_le_pow_left₀ hu hu' 3
  calc
    _ = b * X * (A*u^3) := by ring
    _ ≤ ((1-δ)*A*u^3 + 36*η*A*D^3) * (A*u^3) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    _ = A^2 * ((1-δ)*u^6 + 36*η*D^3*u^3) := by ring
    _ ≤ A^2 * ((1-δ)*(r^6 + 6*η*D^6) + 36*η*D^3*D^3) := by
      have := sub_nonneg.mpr g.le
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith [mul_nonneg g.pos.le (show 0 ≤ η*D^6 by positivity)]

variable [DecidableEq ι]

def endPoint (T : Tensor ι) (η d : ℝ) := deform (field T η d) (η^2)

theorem Gaps.distances (g : Gaps δ ρ η) (hd : 0 < d) (T : Tensor ι) (z : Space ι) :
    let w := endPoint T η d z
    let p := displacement (field T η d) z
    let D := spanRadius T η d z
    ‖w‖ ≤ D ∧ ‖p‖ ≤ D ∧ |‖w‖-‖p‖| ≤ η*D ∧ ‖w‖ ≤ 2*‖z‖ := by
  let p := displacement (field T η d) z
  let w := endPoint T η d z
  have hp : ‖p‖ ≤ ‖z‖ := ((field_positive T g.small hd).bounds z).2
  have he : ‖w-p‖ = η^2 * ‖z‖ := by
    change ‖η^2 • z + p - p‖ = _
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hw := (abs_norm_sub_norm_le w p).trans he.le
  have hη := g.small
  have hs := mul_le_mul_of_nonneg_right (pow_le_of_le_one hη.le g.unit (by decide : 2 ≠ 0))
    (norm_nonneg z)
  have ht := mul_le_mul_of_nonneg_right g.unit (norm_nonneg z)
  have hu := mul_nonneg hη.le (norm_nonneg z)
  have hv := (le_abs_self _).trans hw
  change ‖w‖ ≤ d + ‖p‖ + η*‖z‖ ∧ ‖p‖ ≤ d + ‖p‖ + η*‖z‖ ∧
    |‖w‖-‖p‖| ≤ η*(d + ‖p‖ + η*‖z‖) ∧ ‖w‖ ≤ 2*‖z‖
  refine ⟨by linarith, by linarith, hw.trans ?_, by linarith⟩
  rw [pow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hη.le

theorem Located.base (h : Located T δ A C m e H P) (g : Gaps δ ρ η)
    (hd : 0 < d) (z : Space ι) :
    let w := endPoint T η d z
    let p := displacement (field T η d) z
    let D := spanRadius T η d z
    ‖H (readVec z)‖^m * ‖P (readVec w)‖ ≤
      C * (A^2 * ((1-δ)*‖p‖^6 + 42*η*D^6))^m * ‖w‖^e := by
  let w := endPoint T η d z
  obtain ⟨b,hb,hb',hy,hp⟩ := h.cap w
  obtain ⟨hu,hr,he,_⟩ := g.distances hd T z
  have hdif := (norm_sub_norm_le (H (readVec z)) (H (readVec w))).trans
    ((h.difference z w).trans (h.ctrl.transport g.small g.unit hd z))
  have hbase := g.base h.scale (norm_nonneg _) (norm_nonneg _) hu hr he hb hb' hy hdif
  have ha := h.apos
  have hc := h.nonneg
  refine (mul_le_mul_of_nonneg_left hp (pow_nonneg (norm_nonneg _) m)).trans ?_
  rw [← mul_assoc, mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hbase m) hc) (by positivity)

end

end NearTransversals.Prox
