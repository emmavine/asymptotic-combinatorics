module

public import ArrayPermanents.Extrema.Spins
public import ArrayPermanents.Extrema.Catalogue

@[expose] public section

/-! Rounding all products and quotients at a fine threshold. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {u v : Point d n} {A : Finset (Point d n)} {M C K : ℝ}

theorem sq_difference (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(conj x*y).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem rays_correlation (hu : ∀ i, ∑ t, ‖u (i,t)‖^2 = (n:ℝ))
    (hv : ∀ i, ∑ t, ‖v (i,t)‖^2 = (n:ℝ)) (h : Rays M u v) (i : Fin d) :
    2*n - M ≤ 2*‖∑ t, conj (u (i,t))*v (i,t)‖ := by
  obtain ⟨c,hc,he⟩ := h i
  simp only [sq_difference,norm_mul,hc,one_mul,sum_sub_distrib,sum_add_distrib,hu,hv,
    ← mul_sum,← Complex.re_sum,mul_left_comm (conj _) c] at he
  have hh := Complex.re_le_norm (c * ∑ t, conj (u (i,t)) * v (i,t))
  rw [norm_mul,hc,one_mul] at hh
  linarith

theorem rays_unique (hd : 0 < d) (hA : Family w C A)
    (hu : u ∈ A) (hv : v ∈ A) (hm : M < n) (h : Rays M u v) : u = v := by
  by_contra hb
  let i : Fin d := ⟨0,hd⟩
  have ha := rays_correlation (hA.frame u hu).square (hA.frame v hv).square h i
  linarith [hA.apart u hu v hv hb i]

theorem keep_mono (w : Weights d n) (A : Finset (Point d n)) (h : M ≤ K) :
    keep w A M ⊆ keep w A K :=
  fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans h⟩

theorem budget_lower (d : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) : 8*K ≤ budget d C K := by
  unfold budget
  exact le_add_of_nonneg_right (by positivity)

theorem pool_of_many (hd : 2 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hA : Family w C A) (hK : 0 < K) (hn' : 2000000 * budget d C K < n)
    (hm : (keep w A (34*budget d C K)).card < 2*(keep w A K).card) :
    Pool (tilt w C) (keep w A (34*budget d C K)) (keep w A K) (budget d C K) := by
  have hC : 0 ≤ C := by linarith [hA.bound]
  have hb := budget_lower d hC hK.le
  refine ⟨by linarith,hn',hm,keep_mono _ _ (by linarith),?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨hv,hk⟩ := mem_filter.mp hu
    exact spin_good hd hw hC (hA.frame u hv) hK.le hk
  · intro u hu
    obtain ⟨hv,hk⟩ := mem_filter.mp hu
    exact (spin_near (hA.frame u hv) hk).mono hb
  · intro u hu v hv R hR hr
    exact rays_unique (by omega) hA (mem_filter.mp hu).1 (mem_filter.mp hv).1 hR hr
  intro R hR hR' u hu
  obtain ⟨v,hv,hr⟩ := nearby (by omega) hn hw hA hR.le (by linarith) hu
  exact ⟨v,keep_mono w A hR' hv,hr.mono (by linarith)⟩

end

end ArrayPermanents.Extrema
