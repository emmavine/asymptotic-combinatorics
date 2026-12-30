module

public import SteinerMaxima.Kernels.Skeleton
public import SteinerMaxima.Profiles.Bilinear

@[expose] public section

/-! Pointwise and total amplitude control in both arities. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

open SteinerMatchings.Saturation

theorem pointwise (hd : 3 ≤ d) (hn : 0 < n) {w : Laws.Table d n} (hw : Laws.Balanced w)
    (hv : Peak w ε v) (x : Fin n) : value w v * ‖Directions.scaled v x‖ ≤ 1 := by
  rcases hd.eq_or_lt with rfl|hu
  · have he := hv.stationary 0 (spike x)
    rw [spike_evaluation hn,spike_herm] at he
    have hh := Profiles.bilinear hn (hw.tail x) hv.unit
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj] at hh
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans hh
  · exact peak_amplitude hu hn hw hv x

theorem above_unit {x : ℝ} (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hx : 0 ≤ x)
    (hh : a*x ≤ 1) : x^2-1 ≤ 4*(1-a) := by
  have hx' : x ≤ 4/3 := by nlinarith
  have hs : x-1 ≤ (4/3)*(1-a) := by
    nlinarith [mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr ha')]
  have hm := mul_le_mul hs (by linarith : x+1 ≤ 7/3) (by linarith)
    (by linarith : 0 ≤ (4/3)*(1-a))
  nlinarith

theorem total_delta (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hx : ∀ i, a*‖u i‖ ≤ 1)
    (hs : ∑ i, ‖u i‖^2 = (n:ℝ)) : ∑ x, |delta u x| ≤ 10*n*(1-a) := by
  have hz : ∑ x, delta u x = 0 := by
    simp [delta,sum_sub_distrib,hs]
  have hi (x : Fin n) : |delta u x| ≤ delta u x + 8*(1-a) := by
    unfold delta
    rw [abs_le]
    constructor <;> linarith [above_unit ha ha' (norm_nonneg _) (hx x)]
  apply (sum_le_sum (s := univ) (fun x _ => hi x)).trans
  rw [sum_add_distrib,hz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ha')]

theorem point (hn : 10 ≤ n) (hd : 3 ≤ d) (hu : d ≤ 4) (hE : IsDesign d E)
    (he : ε ≤ 1/10^100) (hv : Peak (Laws.completion d E) ε v) :
    Point (Directions.scaled v) (value (Laws.completion d E) v) := by
  have h := Design.completion_balanced (by omega : d ≤ n) hE
  have hhigh : 3/4 ≤ value (Laws.completion d E) v := by linarith [hv.high]
  have hlow := peak_value hd (by omega) h hv
  have hs := sum_amplitude_sq hv.unit
  exact ⟨by omega,hhigh,hlow,by linarith [hv.high],hs,
    Profiles.amplitude_two hd (by omega) h (hv.loosen (by linarith)),
    total_delta hhigh hlow (pointwise hd (by omega) h hv) hs⟩

theorem Point.inner (h : Point u a) : ∑ x, conj (u x) * u x = (n:ℂ) := by
  have he (x : Fin n) : conj (u x)*u x = ((‖u x‖^2:ℝ):ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [he,← Complex.ofReal_sum,h.unit,Complex.ofReal_natCast]

theorem Point.posR (h : Point u a) : (0:ℝ) < n := Nat.cast_pos.mpr h.pos

theorem Point.nonzero (h : Point u a) : (n:ℂ) ≠ 0 := by
  exact_mod_cast h.pos.ne'

theorem Point.norm (h : Point u a) : ‖(a:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [h.high] : 0 ≤ a)]
  exact h.low

end

end SteinerMaxima.Kernels
