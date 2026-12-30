module

public import PerfectCovers.Rigidity.Trials

@[expose] public section

/-! Uniform pointwise damping of an empirical factor with many unit observations. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

open PerfectCovers.Half

theorem norm_increment (z : ℂ) : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im]
  ring

theorem norm_gap (χ : AddChar G ℂ) (h : G) : ‖χ h-1‖^2 = 2*gap χ h := by
  have he := norm_increment (-(χ h))
  rw [← sub_eq_add_neg,norm_sub_rev,Complex.neg_re,norm_neg,χ.norm_apply] at he
  unfold gap
  linarith

theorem square_deviation {ι : Type} (s : Finset ι) (d : ι → G) (χ : AddChar G ℂ) :
    ‖∑ p ∈ s, (χ (d p) - 1)‖^2 ≤ (s.card:ℝ)*(2*∑ p ∈ s, gap χ (d p)) := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa only [one_mul,one_pow,norm_gap,sum_const,nsmul_eq_mul,mul_one,← mul_sum] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun p => ‖χ (d p)-1‖)

theorem factor_norm {ι : Type} (s : Finset ι) (d : ι → G) (χ : AddChar G ℂ)
    (hn : 0 < n) (α : ℝ) (hr : (s.card:ℝ) + α*n ≤ n) :
    ‖1+(∑ p ∈ s, (χ (d p)-1))/(n:ℂ)‖ ≤ Real.exp (-(α*∑ p ∈ s, gap χ (d p))/n) := by
  let z := ∑ p ∈ s, (χ (d p)-1)
  let H := ∑ p ∈ s, gap χ (d p)
  have hz : z.re = -H := by
    simp only [z,H,Complex.re_sum,Complex.sub_re,Complex.one_re,gap,← sum_neg_distrib,
      neg_sub]
  have hH : 0 ≤ H := sum_nonneg fun p _ => gap_nonneg _ _
  have hs : ‖z‖^2 ≤ (s.card:ℝ)*(2*H) := square_deviation _ _ _
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  change ‖1+z/(n:ℂ)‖ ≤ Real.exp (-(α*H)/n)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [norm_increment,Complex.div_natCast_re,hz,norm_div,Complex.norm_natCast,div_pow,
    ← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  push_cast
  field_simp
  nlinarith only [hs,mul_le_mul_of_nonneg_right hr hH]

theorem ordinary_norm (hn : 100 ≤ n) (a : Coord n → G) (p : Cell n) (χ : AddChar G ℂ) :
    ‖cellFactor L a χ p‖ ≤ Real.exp (-((99/100)*gap χ (defect L a p))/n) := by
  have hr : (({p}:Finset (Cell n)).card:ℝ) + (99/100)*n ≤ n := by
    rw [card_singleton,Nat.cast_one]
    linarith [show (100:ℝ) ≤ n by exact_mod_cast hn]
  simpa only [sum_singleton,cellFactor] using
    factor_norm {p} (defect L a) χ (by omega : 0 < n) (99/100) hr

theorem empirical_center {ι : Type} (s : Finset ι) (d : ι → G) (z : G)
    (χ : AddChar G ℂ) : ‖empirical s d χ‖ = ‖empirical s (fun p => d p - z) χ‖ := by
  have he : empirical s (fun p => d p - z) χ = empirical s d χ * χ (-z) := by
    simp only [empirical,sub_eq_add_neg,χ.map_add_eq_mul,← sum_mul,div_mul_eq_mul_div]
  rw [he,norm_mul,χ.norm_apply,mul_one]

theorem star_norm (d : Data L a E C δ) (u : Majorities L a E δ μ)
    (χ : AddChar G ℂ) (v : Coord n) (hv : v ∈ E) :
    ‖starFactor L a χ v‖ ≤
      Real.exp (-((1/2)*∑ p ∈ cells L v, gap χ (defect L a p - μ v))/n) := by
  have hn := d.large
  have hc : ((centered L a μ v).card : ℝ) + (1/2)*n ≤ n := by
    linarith [u.small _ hv, mul_nonneg d.pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have he := factor_norm (centered L a μ v) (fun p => defect L a p - μ v) χ
    (by omega : 0 < n) (1/2) hc
  rw [star_eq d.latin (by omega),empirical_center _ _ (μ v),empirical_eq _ _
    (by rw [card_cells d.latin]; omega),card_cells d.latin]
  have hs : ∑ p ∈ centered L a μ v, (χ (defect L a p - μ v) - 1) =
      ∑ p ∈ cells L v, (χ (defect L a p - μ v) - 1) := by
    exact sum_subset (filter_subset _ _) fun p hp hh => by
      have hh' : defect L a p - μ v = 0 := by
        by_contra h
        exact hh (mem_filter.mpr ⟨hp,h⟩)
      simp [hh']
  have ht : ∑ p ∈ centered L a μ v, gap χ (defect L a p - μ v) =
      ∑ p ∈ cells L v, gap χ (defect L a p - μ v) := by
    exact sum_subset (filter_subset _ _) fun p hp hh => by
      have hh' : defect L a p - μ v = 0 := by
        by_contra h
        exact hh (mem_filter.mpr ⟨hp,h⟩)
      simp [hh',gap]
  rwa [hs,ht] at he

end

end PerfectCovers.Rigidity
