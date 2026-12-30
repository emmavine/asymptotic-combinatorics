module

public import PositivePermanents.Blocks.Growth
public import PositivePermanents.Blocks.Risk

@[expose] public section

/-! A uniform gap in the set of point masses and its aperiodic quotient. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {Q L : ℕ} {α τ : ℝ} {G H : Type} [AddCommGroup G] [Fintype G]
  [AddCommGroup H] [Fintype H] {S : Finset G}

/-- The slack allows a bounded number of conditional choices to be retained. -/
structure Cut (Q L : ℕ) (α τ : ℝ) : Prop where
  positive : 0 < τ
  size : 1 ≤ Q
  room : (L+1:ℝ)*(Q*τ) < α
  sparse : 3*(Q:ℝ)*(Q*τ) ≤ 1/2
  budget : 6*(Q:ℝ)*(Q*τ) + L*(Q*τ) < 1 / (2*Q)

theorem Cut.pos (h : Cut Q L α τ) : 0 < (Q:ℝ) := by exact_mod_cast h.size

theorem Cut.delta (h : Cut Q L α τ) : 0 < (Q:ℝ)*τ := mul_pos h.pos h.positive

theorem Cut.small (h : Cut Q L α τ) : 3*((Q:ℝ)*τ) ≤ 1/2 := by
  have he : (1:ℝ) ≤ Q := by exact_mod_cast h.size
  nlinarith only [h.sparse,mul_le_mul_of_nonneg_right he h.delta.le]

theorem Cut.tiny (h : Cut Q L α τ) : τ ≤ Q*τ :=
  le_mul_of_one_le_left h.positive.le (by exact_mod_cast h.size)

theorem Cut.half (h : Cut Q L α τ) : τ ≤ 1/2 := by linarith [h.tiny,h.small,h.positive]

theorem Cut.exists (hQ : 1 ≤ Q) (L : ℕ) (hα : 0 < α) : ∃ τ, Cut Q L α τ := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  let r := min (α / ((L+1:ℝ)*Q))
    (min ((1/2:ℝ)/(3*Q*Q)) ((1:ℝ)/(2*Q)/((6*Q+L)*Q)))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨τ,hτ,ht⟩ := exists_between hr
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₂
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂ h₃
  exact ⟨τ,hτ,hQ,by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

/-- At each failed step the number of large atoms increases by at least one. -/
theorem ladder (hQ : 1 ≤ Q) (L k : ℕ) (hα : 0 < α) :
    ∃ η : ℝ, 0 < η ∧ η ≤ α ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (f : G → ℝ), Fintype.card G ≤ Q → Q < (choices f α).card + k →
      ∃ a τ : ℝ, η ≤ a ∧ η ≤ τ ∧ Cut Q L a τ ∧
        ∀ x ∉ choices f a, f x < τ^(L+1)/(Q:ℝ) := by
  induction k generalizing α with
  | zero =>
    refine ⟨α,hα,le_rfl,?_⟩
    intro G _ _ f hg hf
    have hu := (card_le_univ (choices f α)).trans hg
    omega
  | succ k ih =>
    obtain ⟨τ,ht⟩ := Cut.exists hQ L hα
    have hq := ht.pos
    have ht' := ht.positive
    let β := min α (min τ (τ^(L+1)/(Q:ℝ)))
    have hb : 0 < β := by unfold β; positivity
    obtain ⟨η,hη,hη',hi⟩ := ih hb
    have ha : β ≤ α := min_le_left _ _
    have ht'' : β ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
    have hβ : β ≤ τ^(L+1)/(Q:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨η,hη,hη'.trans ha,?_⟩
    intro G _ _ f hg hf
    have hs : choices f α ⊆ choices f β := fun x hx =>
      mem_choices.mpr (ha.trans (mem_choices.mp hx))
    by_cases h : (choices f β).card ≤ (choices f α).card
    · refine ⟨α,τ,hη'.trans ha,hη'.trans ht'',ht,?_⟩
      intro x hx
      rw [eq_of_subset_of_card_le hs h] at hx
      exact (lt_of_not_ge (fun hh => hx (mem_choices.mpr hh))).trans_le hβ
    exact hi G f hg (by omega)

theorem thresholds (hQ : 1 ≤ Q) (L : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G]
      (f : G → ℝ), Fintype.card G ≤ Q →
      ∃ a τ : ℝ, η ≤ a ∧ η ≤ τ ∧ Cut Q L a τ ∧
        ∀ x ∉ choices f a, f x < τ^(L+1)/(Q:ℝ) := by
  obtain ⟨η,hη,_,h⟩ := ladder hQ L (Q+1) (show (0:ℝ) < 1 by norm_num)
  exact ⟨η,hη,fun G _ _ f hg => h G f hg (by omega)⟩

structure Gap (L : ℕ) (α τ : ℝ) (f : H → ℝ) (T : Finset H) : Prop where
  free : Aperiodic T
  high : ∀ z ∈ T, α ≤ f z
  low : ∀ z ∉ T, f z < τ^(L+1)

section Quotient

variable {π : G →+ H}

theorem saturated (hπ : ∀ x y, π x = π y ↔ -x+y ∈ periods S) (x : G) :
    π x ∈ S.image π ↔ x ∈ S := by
  refine ⟨?_,fun hx => mem_image_of_mem π hx⟩
  intro hx
  obtain ⟨a,ha,he⟩ := mem_image.mp hx
  simpa only [add_neg_cancel_left] using mem_periods.mp ((hπ a x).mp he) a ha

theorem image_aperiodic (hsur : Function.Surjective π)
    (hπ : ∀ x y, π x = π y ↔ -x+y ∈ periods S) :
    Aperiodic (S.image π) := by
  intro u hu
  obtain ⟨x,rfl⟩ := hsur u
  have hx : x ∈ periods S := by
    intro a ha
    rw [← saturated hπ,map_add]
    exact mem_periods.mp hu _ (mem_image_of_mem π ha)
  have he := (hπ 0 x).mpr (by simpa using hx)
  simpa using he.symm

theorem image_gap {f : G → ℝ} (hf : Sampling univ f) (hg : Fintype.card G ≤ Q)
    (ht : Cut Q L α τ)
    (hl : ∀ x ∉ choices f α, f x < τ^(L+1)/(Q:ℝ))
    (hsur : Function.Surjective π)
    (hπ : ∀ x y, π x = π y ↔ -x+y ∈ periods (choices f α)) :
    Gap L α τ (imageLaw univ f π) ((choices f α).image π) := by
  refine ⟨image_aperiodic hsur hπ,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine (mem_choices.mp hx).trans ?_
    unfold imageLaw
    refine le_trans ?_ (single_le_sum (f:=fun a => if π a = π x then f a else 0)
      (fun a _ => by split; exact prob_nonneg hf a; exact le_rfl) (mem_univ x))
    rw [if_pos rfl]
  intro y hy
  have hq := ht.pos
  have hτ := ht.positive
  have hu : ∀ x ∈ (univ : Finset G), (if π x = y then f x else 0) < τ^(L+1)/(Q:ℝ) := by
    intro x _
    split
    · rename_i h
      exact hl _ (fun hx => hy (mem_image.mpr ⟨x,hx,h⟩))
    positivity
  refine (sum_lt_sum_of_nonempty univ_nonempty hu).trans_le ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hg : (Fintype.card G:ℝ) ≤ Q)
    (by positivity)).trans_eq (mul_div_cancel₀ _ hq.ne')

end Quotient

end

end PositivePermanents.Blocks
