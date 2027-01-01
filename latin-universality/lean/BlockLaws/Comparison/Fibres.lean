module

public import BlockLaws.Comparison.Statement

@[expose] public section

namespace BlockLaws.Comparison
open Finset

noncomputable section

variable {Ω Γ : Type} [Fintype Ω] {p : Ω → ℝ} {a b : Ω → Γ}

def fibre (p : Ω → ℝ) (a : Ω → Γ) (x : Γ) : ℝ := mass p (fun w => a w = x)

theorem mass_mono (hp : IsLaw p) {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    mass p E ≤ mass p F := by
  classical
  unfold mass
  apply sum_le_sum
  intro w _
  by_cases hw : E w
  · rw [if_pos hw,if_pos (h w hw)]
  · rw [if_neg hw]
    split <;> first | exact hp.1 _ | exact le_rfl

theorem mass_nonneg (hp : IsLaw p) (E : Ω → Prop) : 0 ≤ mass p E := by
  unfold mass
  exact sum_nonneg fun w _ => by split <;> first | exact hp.1 _ | exact le_rfl

theorem mass_one (hp : IsLaw p) (E : Ω → Prop) : mass p E ≤ 1 := by
  unfold mass
  exact (sum_le_sum (g := p) (fun w _ => by split <;> first | exact hp.1 _ | exact le_rfl)).trans_eq hp.2

theorem fibre_nonneg (hp : IsLaw p) (a : Ω → Γ) (x : Γ) : 0 ≤ fibre p a x := mass_nonneg hp _

theorem fibre_sum (p : Ω → ℝ) (a : Ω → Γ) (S : Finset Γ) :
    ∑ x ∈ S, fibre p a x = mass p (fun w => a w ∈ S) := by
  classical
  unfold fibre mass
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp

/-- All sums are over finite images. No finiteness of the ambient target is needed. -/
theorem fibre_event (p : Ω → ℝ) (a : Ω → Γ) (S : Finset Γ)
    (hS : ∀ w, a w ∈ S) (E : Γ → Prop) [DecidablePred E] :
    ∑ x ∈ S.filter E, fibre p a x = mass p (fun w => E (a w)) := by
  rw [fibre_sum]
  congr 1
  funext w
  exact propext (by simp [hS w])

theorem central_bound {x y r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hx : |x - r| ≤ ε*r) (hy : |y - r| ≤ ε*r) : |x-y| ≤ 4*ε*x := by
  have hh : r ≤ 2*x := by
    linarith [(abs_le.mp hx).1,mul_le_mul_of_nonneg_right he hr]
  have h := abs_sub_le x r y
  rw [abs_sub_comm r y] at h
  linarith [mul_le_mul_of_nonneg_left hh hε]

theorem event_set (hp : IsLaw p) (S : Finset Γ) (B : Γ → Prop) {e T : ℝ} (he : 0 ≤ e)
    (h : ∀ x, B x → |fibre p a x - fibre p b x| ≤ e * fibre p a x)
    (ha : mass p (fun w => ¬ B (a w)) ≤ T) (hb : mass p (fun w => ¬ B (b w)) ≤ T) :
    |(∑ x ∈ S, fibre p a x) - ∑ x ∈ S, fibre p b x| ≤ e + 2*T := by
  classical
  have pointwise (x : Γ) : |fibre p a x - fibre p b x| ≤ e * fibre p a x +
      (if ¬ B x then fibre p a x else 0) + (if ¬ B x then fibre p b x else 0) := by
    by_cases hx : B x
    · simpa only [not_true_eq_false, hx, if_false,add_zero] using h x hx
    · rw [if_pos hx,if_pos hx]
      have h' := abs_sub (fibre p a x) (fibre p b x)
      rw [abs_of_nonneg (fibre_nonneg hp a x),abs_of_nonneg (fibre_nonneg hp b x)] at h'
      linarith [mul_nonneg he (fibre_nonneg hp a x)]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => pointwise x)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,
    fibre_sum,fibre_sum,fibre_sum]
  have h₁ := (mass_mono hp (E := fun w => a w ∈ S.filter (fun x => ¬ B x))
    (F := fun w => ¬ B (a w)) (fun _ hw => (mem_filter.mp hw).2)).trans ha
  have h₂ := (mass_mono hp (E := fun w => b w ∈ S.filter (fun x => ¬ B x))
    (F := fun w => ¬ B (b w)) (fun _ hw => (mem_filter.mp hw).2)).trans hb
  linarith [mul_le_of_le_one_right he (mass_one hp (fun w => a w ∈ S))]

theorem event_difference (hp : IsLaw p) (B : Γ → Prop) (E : Γ → Prop) {e T : ℝ}
    (he : 0 ≤ e) (h : ∀ x, B x → |fibre p a x - fibre p b x| ≤ e * fibre p a x)
    (ha : mass p (fun w => ¬ B (a w)) ≤ T) (hb : mass p (fun w => ¬ B (b w)) ≤ T) :
    |mass p (fun w => E (a w)) - mass p (fun w => E (b w))| ≤ e + 2*T := by
  classical
  let S := univ.image a ∪ univ.image b
  have h₁ (w) : a w ∈ S := mem_union_left _ (mem_image_of_mem a (mem_univ w))
  have h₂ (w) : b w ∈ S := mem_union_right _ (mem_image_of_mem b (mem_univ w))
  rw [← fibre_event p a S h₁ E,← fibre_event p b S h₂ E]
  exact event_set hp (S.filter E) B he h ha hb

end
end BlockLaws.Comparison
