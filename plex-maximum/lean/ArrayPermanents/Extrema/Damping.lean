module

public import ArrayPermanents.Extrema.Injection
public import PerfectCovers.Rigidity.Factors
public import PerfectCovers.Rigidity.Weights

@[expose] public section

/-! Weighted version of the damping estimate in PerfectCovers.Rigidity.Factors. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

open PerfectCovers.Rigidity (gap gap_nonneg norm_increment norm_gap penalty)

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {α : ℝ} {E : Finset (Coord d n)} {μ : Coord d n → G} {p : Coord d n} {x : Cell d n}

variable {S : Finset (Cell d n)}

theorem deviation_bound (hw : Polystochastic w) (S : Finset (Cell d n)) (f : Cell d n → G)
    (χ : AddChar G ℂ) :
    ‖∑ x ∈ S, (toss w x:ℂ) * (χ (f x)-1)‖^2 ≤
      (∑ x ∈ S, toss w x) * (2*∑ x ∈ S, toss w x * gap χ (f x)) := by
  let r := fun x => Real.sqrt (toss w x)
  have he (x) : r x ^ 2 = toss w x := Real.sq_sqrt (toss_nonneg hw x)
  have ht (x) : ‖(toss w x:ℂ) * (χ (f x)-1)‖ =
      r x * (r x * ‖χ (f x)-1‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (toss_nonneg hw x),← mul_assoc,← sq,he]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [ht]
  refine (sum_mul_sq_le_sq_mul_sq S r (fun x => r x * ‖χ (f x)-1‖)).trans_eq ?_
  simp only [mul_pow,he,norm_gap,mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem damping (hw : Polystochastic w) (f : Cell d n → G) (χ : AddChar G ℂ)
    (hr : ∑ x ∈ S, toss w x ≤ 1 - α) :
    ‖1 + ∑ x ∈ S, (toss w x:ℂ) * (χ (f x)-1)‖ ≤
      Real.exp (-(α*∑ x ∈ S, toss w x * gap χ (f x))) := by
  let z := ∑ x ∈ S, (toss w x:ℂ)*(χ (f x)-1)
  let H := ∑ x ∈ S, toss w x * gap χ (f x)
  have hz : z.re = -H := by
    simp [z,H,Complex.re_sum,gap,← sum_neg_distrib,← mul_neg,neg_sub]
  have hH : 0 ≤ H := sum_nonneg fun x _ => mul_nonneg (toss_nonneg hw x) (gap_nonneg _ _)
  have hs : ‖z‖^2 ≤ (∑ x ∈ S, toss w x) * (2*H) := deviation_bound hw _ _ _
  change ‖1+z‖ ≤ Real.exp (-(α*H))
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [norm_increment,hz,← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  push_cast
  nlinarith only [hs,mul_le_mul_of_nonneg_right hr hH]

theorem ordinary_damping (hd : 3 ≤ d) (hn : 100 ≤ n) (hw : Polystochastic w)
    (a : Labels d n G) (χ : AddChar G ℂ) (x : Cell d n) :
    ‖1+(toss w x:ℂ)*Local.drift (phase a χ) x‖ ≤
      Real.exp (-(99/100*(toss w x * gap χ (defect a x)))) := by
  have hh : ∑ y ∈ ({x}:Finset (Cell d n)), toss w y ≤ 1 - 99/100 := by
    rw [sum_singleton]
    refine (toss_le hd (by omega) hw x).trans ?_
    have he : (100:ℝ) ≤ n := by exact_mod_cast hn
    linarith [one_div_le_one_div_of_le (by norm_num) he]
  simpa only [sum_singleton,Local.drift,monomial,phase_defect] using damping hw (defect a) χ hh

theorem shift_transform (hn : 2 ≤ d) (hn' : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (χ : AddChar G ℂ) (p : Coord d n) (z : G) :
    ‖transform (star p) (toss w) (defect a) χ‖ =
      ‖1 + ∑ x ∈ (star p).filter (fun x => defect a x ≠ z),
        (toss w x:ℂ) * (χ (defect a x - z)-1)‖ := by
  have he : 1 + ∑ x ∈ (star p).filter (fun x => defect a x ≠ z),
      (toss w x:ℂ) * (χ (defect a x - z)-1) =
      transform (star p) (toss w) (defect a) χ * χ (-z) := by
    have hh : (∑ x ∈ (star p).filter (fun x => defect a x ≠ z),
        (toss w x:ℂ) * (χ (defect a x - z)-1)) =
        ∑ x ∈ star p, (toss w x:ℂ) * (χ (defect a x - z)-1) := by
      exact sum_subset (filter_subset _ _) fun x hx ht => by
        have h : defect a x = z := Classical.byContradiction fun hu => ht (mem_filter.mpr ⟨hx,hu⟩)
        simp [h]
    rw [hh]
    simp only [mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,star_total hn hn' hw p,
      Complex.ofReal_one]
    simp only [sub_eq_add_neg,χ.map_add_eq_mul,← mul_assoc,← sum_mul,transform]
    ring
  rw [he,norm_mul,χ.norm_apply,mul_one]

theorem Shifts.star_damping (hs : Shifts w a E μ α) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (hw : Polystochastic w) (hα : 1/2 ≤ α) (χ : AddChar G ℂ) (hp : p ∈ E) :
    ‖1+Local.center w (phase a χ) p‖ ≤
      Real.exp (-(1/2*∑ x ∈ star p, toss w x * gap χ (defect a x - μ p))) := by
  let S := (star p).filter (fun x => defect a x ≠ μ p)
  have h : ∑ x ∈ S, toss w x ≤ 1-1/2 := by
    have he : ∑ x ∈ S, toss w x = starMiss w a μ p := by
      unfold S starMiss miss
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : defect a x = μ p <;> simp [h]
    rw [he]
    linarith [hs.small _ hp]
  have ht : ∑ x ∈ S, toss w x * gap χ (defect a x - μ p) =
      ∑ x ∈ star p, toss w x * gap χ (defect a x - μ p) := by
    exact sum_subset (filter_subset _ _) fun x hx ht => by
      have h : defect a x = μ p := Classical.byContradiction fun hu => ht (mem_filter.mpr ⟨hx,hu⟩)
      simp [h,gap]
  rw [star_factor hd hn hw,shift_transform (by omega) (by omega) hw a χ p (μ p),← ht]
  exact damping hw (fun x => defect a x - μ p) χ h

end

end ArrayPermanents.Extrema
