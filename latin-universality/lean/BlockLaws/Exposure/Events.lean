module

public import BlockLaws.Exposure.Average

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {p : α → ℝ} {q : β → ℝ}

theorem mass_mono (hp : IsLaw p) {A B : α → Prop} (h : ∀ x, A x → B x) :
    mass p A ≤ mass p B := by
  classical
  unfold mass
  apply sum_le_sum
  intro x _
  by_cases ha : A x
  · rw [if_pos ha,if_pos (h x ha)]
  · rw [if_neg ha]
    split <;> first | exact hp.1 _ | exact le_rfl

theorem mass_one (hp : IsLaw p) (S : α → Prop) : mass p S ≤ 1 := by
  classical
  unfold mass
  apply le_trans _ hp.2.le
  exact sum_le_sum fun x _ => by split <;> first | exact hp.1 _ | exact le_rfl

theorem mass_cover (hp : IsLaw p) {S A B : α → Prop}
    (h : ∀ x, S x → A x ∨ B x) :
    mass p S ≤ mass p A + mass p B := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hx := hp.1 x
  specialize h x
  split_ifs <;> first | linarith | tauto

theorem mass_cover_sum (hp : IsLaw p) {S : α → Prop} (A : γ → α → Prop)
    (h : ∀ x, S x → ∃ t, A t x) :
    mass p S ≤ ∑ t, mass p (A t) := by
  classical
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have hx (t : γ) : 0 ≤ if A t x then p x else 0 := by
    split <;> first | exact hp.1 _ | exact le_rfl
  by_cases hs : S x
  · obtain ⟨t,ht⟩ := h x hs
    rw [if_pos hs]
    exact (if_pos ht : (if A t x then p x else 0) = p x).symm.le.trans
      (single_le_sum (fun i _ => hx i) (mem_univ t))
  · rw [if_neg hs]
    exact sum_nonneg fun i _ => hx i

theorem mass_cover_uniform (hp : IsLaw p) {S : α → Prop} (A : γ → α → Prop)
    (h : ∀ x, S x → ∃ t, A t x) {u : ℝ} (ha : ∀ t, mass p (A t) ≤ u) :
    mass p S ≤ Fintype.card γ * u := by
  apply (mass_cover_sum hp A h).trans
  exact (sum_le_sum (fun t _ => ha t)).trans_eq (by simp)

theorem conditional_failure (hp : IsLaw p) (hq : IsLaw q)
    {S : α → β → Prop} {A : α → Prop} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x, ¬ A x → mass q (S x) ≤ u) :
    avg p (fun x => mass q (S x)) ≤ mass p A + u := by
  classical
  have one : avg p (fun x => if A x then 1 else 0) = mass p A := by
    unfold avg mass
    apply sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [hx]
  rw [← one]
  have hu' := avg_const hp u
  refine (avg_mono hp (g := fun x => (if A x then 1 else 0) + u) ?_).trans_eq ?_
  · intro x
    by_cases hx : A x
    · rw [if_pos hx]
      exact (mass_one hq _).trans (le_add_of_nonneg_right hu)
    · rw [if_neg hx,zero_add]
      exact h x hx
  · rw [avg_add,hu']

theorem avg_mass_cover_uniform (hp : IsLaw p) (hq : IsLaw q) {S : α → β → Prop}
    (A : γ → α → β → Prop) (h : ∀ x y, S x y → ∃ t, A t x y) {u : ℝ}
    (ha : ∀ t, avg p (fun x => mass q (A t x)) ≤ u) :
    avg p (fun x => mass q (S x)) ≤ Fintype.card γ * u := by
  refine (avg_mono hp (g := fun x => ∑ t, mass q (A t x))
    (fun x => mass_cover_sum hq (fun t => A t x) (h x))).trans ?_
  rw [avg_sum]
  exact (sum_le_sum (fun t _ => ha t)).trans_eq (by simp)

end
end BlockLaws.Exposure
