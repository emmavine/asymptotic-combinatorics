module

public import PerfectCovers.Labels.Pivot

@[expose] public section

/-! Passing from average to uniform control by a translation. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

theorem translated_mean (g : H) (T : H → ℝ)
    (ht : ∑ h, T h ≤ 4*M*Fintype.card H) : ∃ h, T h + T (g+h) ≤ 8*M := by
  by_contra! h
  have hh : ∑ _ : H, 8*M < ∑ h, (T h + T (g+h)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => h x
  have he : ∑ x, T (g+x) = ∑ x, T x := Equiv.sum_comp (Equiv.addLeft g) T
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,he] at hh
  linarith

theorem point_decode (s : H → Fin n → ℂ) (hs : ∀ g x, ‖s g x‖ = 1)
    (a : Fin n → AddChar H ℂ) (t : Fin n) (g h : H) (c : ℂ) (hc : ‖c‖ = 1)
    (x : Fin n) :
    ‖s g x - (conj c * (s (g+h) t * conj (s h t))) * a x g‖^2 ≤
      2*(‖s (g+h) x - c*(s g x*s h x)‖^2 +
        2*(‖s (g+h) x-s (g+h) t*a x (g+h)‖^2 + ‖s h x-s h t*a x h‖^2)) := by
  let R := s (g+h) t * conj (s h t) * a x g
  have he : R = (s (g+h) t*a x (g+h)) * conj (s h t*a x h) := by
    rw [(a x).map_add_eq_mul,map_mul]
    conv_lhs => rw [← mul_one R, ← Local.mul_conj_eq ((a x).norm_apply h)]
    unfold R
    ring
  have hv : ‖s (g+h) x - c*(s g x*s h x)‖ =
      ‖c * s g x - s (g+h) x*conj (s h x)‖ := by
    rw [norm_sub_rev]
    conv_lhs => rw [← mul_one ‖_ - _‖,← hs h x,← Complex.norm_conj (s h x),← norm_mul,
      sub_mul, mul_assoc c, mul_assoc (s g x),Local.mul_conj_eq (hs h x),mul_one]
  rw [hv]
  conv_lhs => rw [← one_mul ‖_ - _‖,← hc,← norm_mul,mul_sub,← mul_assoc c,← mul_assoc c,
    Local.mul_conj_eq hc, one_mul]
  change ‖c * s g x - R‖^2 ≤ _
  refine (square_split _ (s (g+h) x * conj (s h x)) _).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (rel_gap (hs (g+h) x) (by simp [norm_mul,hs]))) (by norm_num)

theorem decode : Decode := by
  intro J hJ hF m hm r hr s hs he
  obtain ⟨t,a,ht⟩ := decoded_mean hm hs he
  refine ⟨a,?_⟩
  intro g
  obtain ⟨h,hh⟩ := translated_mean g _ ht
  obtain ⟨c,hc,hv⟩ := he g h
  refine ⟨conj c * (s (g+h) t * conj (s h t)), by simp [norm_mul,hs,hc],?_⟩
  refine (sum_le_sum (fun x _ => point_decode s hs a t g h c hc x)).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  simp only [phase_cost] at hh
  simp only [Pi.mul_apply] at hv
  linarith

end Labelling

end

end PerfectCovers
