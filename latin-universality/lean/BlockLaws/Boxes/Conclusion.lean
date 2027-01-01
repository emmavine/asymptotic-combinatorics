module

public import BlockLaws.Boxes.Mass
public import BlockLaws.Boxes.Tail

@[expose] public section

namespace BlockLaws.Boxes

noncomputable section

def bound (d : ℕ) (M L c : ℝ) : ℝ :=
  max 1 (max (4*M) (max (32*Real.exp 2*2^d*M)
    (32*Real.exp 2*2^d*L+tailConstant d L c)))

theorem collect {d : ℕ} {M L c C s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hC : bound d M L c ≤ C) :
    32*Real.exp 2*(M*x + L/s^21)*2^d + tailConstant d L c/s^21 ≤
      C*(x+1/s^21) := by
  simp only [bound,max_le_iff] at hC
  calc
    _ = (32*Real.exp 2*2^d*M)*x +
        (32*Real.exp 2*2^d*L + tailConstant d L c)*(1/s^21) := by ring
    _ ≤ C*x + C*(1/s^21) := add_le_add (mul_le_mul_of_nonneg_right hC.2.2.1 hx)
      (mul_le_mul_of_nonneg_right hC.2.2.2 (by positivity))
    _ = _ := (mul_add _ _ _).symm

/-- Uniform relative error for simultaneous prescribed residues in all
    free blocks of any fixed Latin square on the given order. -/
theorem boxes_of_local (h : LocalLaw) : BoxEstimate := by
  intro i j k hi hj hk η hη
  obtain ⟨L,c,hL,hc,N,hN,hlocal⟩ :=
    h 1 zero_lt_one 1 1 (1/3) le_rfl zero_lt_one (by norm_num) (by norm_num)
  let M := coefficient i j k η
  let C := bound (i*j*k) M L c
  have hC : 1 ≤ C := le_max_left _ _
  have hm : 4*M ≤ C := le_max_of_le_right (le_max_left _ _)
  let T := max 3 (max (1/η) (2*L))
  have ht₀ : 3 ≤ T := le_max_left _ _
  obtain ⟨N',hN'⟩ := exists_nat_gt (T^160)
  refine ⟨C,hC,max 2 (max N N'),le_max_left _ _,?_⟩
  intro n hn Q s t u hQ hs ht hu ℓ hℓ hm' a
  obtain ⟨_,hn₀,hn₁⟩ := (show 2 ≤ n ∧ N ≤ n ∧ N' ≤ n by simpa only [max_le_iff] using hn)
  have hn' : 0 < n := hN.trans hn₀
  have hscale := scale_cut (by linarith : 0 ≤ T) (hN'.le.trans (Nat.cast_le.mpr hn₁))
  simp only [T,max_le_iff] at hscale
  obtain ⟨h₃,hη',hL'⟩ := hscale
  have hs' := hs.valid hi hη hη' hn'
  have ht' := ht.valid hj hη hη' hn'
  have hu' := hu.valid hk hη hη' hn'
  have hp := scale_pos hn'
  have he : L / scale n^21 ≤ 1/2 := by
    have hh : scale n ≤ scale n^21 := le_self_pow₀ (scale_ge hn') (by decide)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpeak : peak ℓ ≤ n := by
    have h' := (le_mul_of_one_le_left (Nat.cast_nonneg (peak ℓ)) hC).trans hm'
    exact_mod_cast h'
  have hb : M * ((peak ℓ:ℝ)/n) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (peak ℓ))]
  obtain ⟨hv,hcenter,htail⟩ := hlocal n hn₀ s t u hs' ht' hu' (incidence Q) _
    hQ.bounded hQ.lines (incidence_generates Q)
  have hdata : Local (incidence Q) (fun _ => 1) s t u (L/scale n^21)
      (L * Real.exp (-(c*scale n^14))) := ⟨hv,fun x hx => (hcenter x hx).2,htail⟩
  apply (finite_estimate hn' hη h₃ hs' ht' hu' hs ht hu hdata (by positivity) he hℓ hb a).trans
  rw [add_assoc]
  apply le_trans (add_le_add le_rfl (absorb_tail (scale_ge hn') hL hc (volume_scale hpeak)))
  exact collect hp (by positivity) (le_refl C)

end
end BlockLaws.Boxes
