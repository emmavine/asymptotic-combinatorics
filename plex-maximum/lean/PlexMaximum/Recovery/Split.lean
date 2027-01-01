module

public import PlexMaximum.Recovery.Scale

@[expose] public section

/-! Small signed main terms and positive main terms require different error estimates. -/

namespace PlexMaximum.Recovery

open LatinPlexes
open NearTransversals (Array3 latinFactor Polystochastic permanent kappa)
open scoped Classical

noncomputable section

variable {n r : ℕ} {L : Square n} {a d ε σ θ η : ℝ}

theorem relative_test (ha : 0 < a) (hd : d ≤ η*a) (h : AdditiveTest L r a d) :
    Test L r (r*n) a η := by
  intro T hp hs
  have he := (h T hp hs).trans hd
  rw [div_mul_eq_div_div_swap,div_sub' ha.ne',mul_comm a (Real.exp _),
    abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact he

theorem small_case {f c k m : ℝ} (hc : 0 < c) (hk : 0 < k) (hm : 0 ≤ m)
    (hf : 0 ≤ f) (h : f*c ≤ k*a + d) (hd : d ≤ k*(θ*m)) (hd' : d ≤ θ*m)
    (he : θ*(k+1+c) ≤ ε*c) (ha : a ≤ θ*m) :
    |f - a| ≤ ε*m := by
  have ha' : -(θ*m) ≤ a := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [mul_nonneg hf hc.le,hd,h]
  have hl := mul_le_mul_of_nonneg_right he hm
  have hx : |a| ≤ θ*m := abs_le.mpr ⟨ha',ha⟩
  apply le_of_mul_le_mul_right _ hc
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hc.le).trans ?_
  rw [abs_of_nonneg hf,add_mul]
  linarith only [hl,h,hd',mul_le_mul_of_nonneg_left ha hk.le,mul_le_mul_of_nonneg_right hx hc.le]

theorem large_case {f m : ℝ} (hf : f ≤ 2*m) (hm : 0 ≤ m) (ha : 0 < a)
    (hs : σ ≤ 1/2) (hs' : σ ≤ ε/4) (h : |f-a| ≤ σ*a) :
    |f-a| ≤ ε*m := by
  have hb : a ≤ 4*m := by
    linarith only [(abs_le.mp h).1,hf,mul_le_mul_of_nonneg_right hs ha.le]
  have hσ : 0 ≤ σ*a := (abs_nonneg _).trans h
  have he := nonneg_of_mul_nonneg_left hσ ha
  exact h.trans ((mul_le_mul_of_nonneg_left hb he).trans (by
    linarith [mul_le_mul_of_nonneg_right hs' hm]))

theorem norm_ratio (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hv : Assembly.Normalized n r (r*n) L σ a) :
    |(full L r:ℝ) / fullScale n r - a| ≤ σ * a := by
  unfold Assembly.Normalized at hv
  rw [Upper.scale_full hn hr] at hv
  have hp := scale_pos hn hr
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm (fullScale n r) a,mul_assoc]
  exact hv

end

end PlexMaximum.Recovery
