module

public import PlexMaximum.Half.Gather

@[expose] public section

/-! From a sum of powers to the convolution power of the law.
The exceptional set is chosen as in PerfectCovers.Half.Transfer. -/

namespace PlexMaximum.Half

open NearTransversals Finset
open scoped Classical
open PerfectCovers PerfectCovers.Half PerfectCovers.Rigidity
open NearTransversals.Geometry
open PlexMaximum.Rigidity

noncomputable section

variable {n C r : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]
  {a : Coord n → G} {d : ℝ} {p : AddChar G ℂ → Point n}

theorem term_le (hn : 0 < n) (hL : IsLatin L) {E : Finset (Coord n)} (χ : AddChar G ℂ) :
    ‖term L a E χ‖ ≤ 1 := by
  have hs (v : Coord n) : ‖starFactor L a χ v‖ ≤ 1 := by
    have hc : ((cells L v).card : ℝ) + 0*n ≤ n := by simp [card_cells hL]
    simpa [starFactor] using factor_norm (cells L v) (defect L a) χ hn 0 hc
  have ht (x : Cell n) : ‖cellFactor L a χ x‖ ≤ 1 := by
    have hc : (({x} : Finset (Cell n)).card : ℝ) + 0*n ≤ n := by
      simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn)
    simpa [cellFactor] using factor_norm {x} (defect L a) χ hn 0 hc
  rw [term,norm_mul,norm_mul,norm_prod,norm_prod,Complex.norm_conj,χ.norm_apply,one_mul]
  exact mul_le_one₀ (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun v _ => hs v))
    (by positivity) (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun x _ => ht x))

theorem power_lipschitz {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℕ) :
    ‖z^j-w^j‖ ≤ j * ‖z-w‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,show z^j*z-w^j*w = (z^j-w^j)*z + w^j*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

theorem large_law (hd : 0 < d) (hs : d ≤ 1/100) (h : Data r L d C a p)
    {E : Finset (Coord n)} (he : ∀ χ, ‖(weight L (p χ))^r - (term L a E χ)^r‖ ≤ d) :
    1/2+d ≤ powerLaw r L a E := by
  have hh : ‖(∑ χ, (weight L (p χ))^r) - ∑ χ, (term L a E χ)^r‖ ≤ Fintype.card G*d := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun χ _ => he χ).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq]
  have ht := (Complex.re_le_norm _).trans hh
  rw [Complex.sub_re] at ht
  have hn := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)
  have hc : (Fintype.card G:ℝ) ≤ 2*n := by linarith [h.small]
  rw [powerLaw,le_div_iff₀ (by positivity)]
  linarith only [h.mass,ht,h.small,mul_le_mul_of_nonneg_left hc hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]


theorem transfer (hi : 1 ≤ r) (hl : LocalLaw) (hr : PowerRigidity r) : Transfer r := by
  intro d hd hs C hC
  obtain ⟨ρ,hp,hR⟩ := hr d hd
  have hr' : 0 < (r:ℝ) := by positivity
  obtain ⟨b,hq,hV⟩ := hl C hC (d/r) (by positivity)
  let t := min ρ b
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨J,hJ⟩ := exists_nat_ge (3*C/t)
  let B := max C J
  have hc : C ≤ B := le_max_left _ _
  obtain ⟨D,hD,M,hM,g⟩ := hR B
  obtain ⟨N,hN,h⟩ := hV B
  refine ⟨D,hD,max M N,by omega,?_⟩
  intro m hm S H hH hF a p hS hdata
  let E := large S a t
  have hE : E.card ≤ B := by
    have hh := (few_large (n := m) (by omega) ht hdata.bad).trans hJ
    exact (show E.card ≤ J by exact_mod_cast hh).trans (le_max_right _ _)
  have he (w) (hw : w ∉ E) : ((badStar S a w).card:ℝ) ≤ t*m := low_star hw
  have hp' := mul_le_mul_of_nonneg_right (min_le_left ρ b) (Nat.cast_nonneg (α:=ℝ) m)
  have hq' := mul_le_mul_of_nonneg_right (min_le_right ρ b) (Nat.cast_nonneg (α:=ℝ) m)
  have ht' := h _ (by omega : N ≤ m) S H a E hS hE hdata.bad (fun w hw => (he w hw).trans hq')
  exact g m (by omega) S H a E hS (hdata.size.trans (Nat.add_le_add le_rfl hc))
    (fun i => (hdata.support i).trans (Nat.add_le_add le_rfl hc)) hE
    (hdata.bad.trans (Nat.mul_le_mul_right _ hc)) (fun w hw => (he w hw).trans hp')
    (large_law hd hs hdata (fun ψ => (power_lipschitz (weight_le (hdata.peaks ψ))
      (term_le (by omega) hS ψ) r).trans <|
        (mul_le_mul_of_nonneg_left (ht' ψ _ (hdata.peaks ψ) (hdata.close ψ)) hr'.le).trans_eq
          (mul_div_cancel₀ _ hr'.ne')))

theorem stability (hr : 1 ≤ r) (hf : PowerFormula r) (hd : PowerRigidity r) :
    PlexMaximum.HalfStability r :=
  of_transfer hr (gather hr hf fine_separation rounding PerfectCovers.Half.reconstruction)
    (transfer hr local_law hd)

end

end PlexMaximum.Half
