module

public import BlockLaws.Comparison.Local

@[expose] public section

namespace BlockLaws.Comparison

noncomputable section

theorem exp_tail {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 4 / x^2 := by
  have hb : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have he := mul_le_mul hb hb (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show x/2+x/2=x by ring] at he
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

theorem absorb_error {x C c : ℝ} (hx : 1 ≤ x) (hC : 0 < C) (hc : 0 < c) :
    4*(C/x^21) + 2*(C*Real.exp (-(c*x^14))) ≤ (4*C + 8*C/c^2) / x^21 := by
  have hx' : 0 < x := by linarith
  have h : Real.exp (-(c*x^14)) ≤ 4 / (c^2 * x^21) := by
    refine (exp_tail (by positivity : 0 < c*x^14)).trans ?_
    rw [mul_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 21 ≤ 14*2)) (sq_nonneg _))
  calc
    _ ≤ 4*(C/x^21) + 2*(C*(4 / (c^2 * x^21))) := by gcongr
    _ = _ := by field_simp; ring

theorem small_error {n : ℕ} {C : ℝ} (hn : 0 < n) (hC : 0 < C)
    (h : (2*C)^160 ≤ (n:ℝ)) : C / scale n ^ 21 ≤ 1/2 := by
  have hs := scale_pos hn
  have hm := scale_cut (by positivity) h
  have he : scale n ≤ scale n^21 := by
    simpa only [pow_one] using (pow_le_pow_right₀ (scale_ge hn) (by decide : 1 ≤ 21))
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The uniform local estimate suffices on the free coordinates.
    The conclusion quantifies over all events of the complete table. -/
theorem universal_of_local (h : LocalLaw) : UniversalLaw := by
  intro D hD L δ hL hδ
  obtain ⟨C,c,hC,hc,N,hN,hlocal⟩ :=
    h D hD L δ 1 hL hδ zero_lt_one le_rfl
  obtain ⟨N',hN'⟩ := exists_nat_gt ((2*C)^160)
  refine ⟨4*C + 8*C/c^2,by positivity,max N N',le_max_of_le_left hN,?_⟩
  intro n hn i j k s t u hs ht hu A A' l hA hl hg hA' hl' hg' he
  have h₀ : 0 < n := hN.trans ((le_max_left N N').trans hn)
  have h₁ := (le_max_right N N').trans hn
  have herr := small_error h₀ hC (hN'.le.trans (Nat.cast_le.mpr h₁))
  have hs₀ := scale_pos h₀
  have estimates (T : Array3 n D) (hb : Bounded T L) (hlT : Lines T l)
      (hgT : Generates T L δ) :
      Estimate T l s t u (C/scale n^21) (C * Real.exp (-(c*scale n^14))) := by
    obtain ⟨_,hpoint,htail⟩ := hlocal n ((le_max_left _ _).trans hn) s t u hs ht hu
      T l hb hlT hgT
    exact ⟨fun x hx => (hpoint x hx).2,by simpa only [one_mul] using htail⟩
  have cmp := finite_comparison h₀ hs ht hu hl hl' he (by positivity : 0 ≤ C/scale n^21)
    herr (estimates A hA hl hg) (estimates A' hA' hl' hg')
  intro E
  exact (cmp E).trans (absorb_error (scale_ge h₀) hC hc)

theorem transfer : Transfer := universal_of_local

end
end BlockLaws.Comparison
