module

public import SpectralFactors.Hamming.Weights

@[expose] public section

/-! Uniform bounds for fibers and coverings by Hamming balls. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real

namespace Hamming

variable {X Y Z : Type} [Fintype Z] {d : ℕ} {m : ℝ}

/-- A ball in Hamming distance, with an arbitrary set of positions. -/
theorem bound (E : Finset X) (S : Finset Y) (f : Y → X → Z) (g : X → Z)
    (hz : Fintype.card Z ≤ d + 1)
    (hi : ∀ a ∈ S, ∀ b ∈ S, (∀ e ∈ E, f a e = f b e) → a = b)
    (hd : ∀ a ∈ S, ((E.filter (fun e => f a e ≠ g e)).card : ℝ) ≤ m) :
    (S.card : ℝ) ≤ exp (E.card / ((d:ℝ)+1) + 2*m*log ((d:ℝ)+1)) := by
  let w (a : Y) (x : E) := f a x
  let G (x : E) := g x
  let M (t : E → Z) := score d G t univ
  have hn : Set.InjOn w S := by
    intro a ha b hb he
    exact hi a ha b hb (fun e he' => congrFun he ⟨e,he'⟩)
  have hlo (a : Y) (ha : a ∈ S) :
      exp (-(2*m*log ((d:ℝ)+1))) ≤ M (w a) :=
    (score_lower g (f a) E (hd a ha)).trans_eq (score_embed E g (f a)).symm
  have hu : (∑ a ∈ S, M (w a)) ≤ exp (E.card / ((d:ℝ)+1)) := by
    rw [← sum_image hn]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans ?_
    · exact fun _ _ _ => (score_pos _ _ _).le
    · simpa only [Fintype.card_coe] using score_upper G hz
  have hh := (sum_le_sum hlo).trans hu
  rw [sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (exp_pos (-(2*m*log ((d:ℝ)+1))))
  rw [← exp_add,add_neg_cancel_right]
  exact hh

/-- Cover a set of words by balls around a finite family of centers. -/
theorem cover {I : Type} (E : Finset X) (S : Finset Y) (T : Finset I)
    (f : Y → X → Z) (g : I → X → Z)
    (hz : Fintype.card Z ≤ d + 1)
    (hi : ∀ a ∈ S, ∀ b ∈ S, (∀ e ∈ E, f a e = f b e) → a = b)
    (hd : ∀ a ∈ S, ∃ i ∈ T, ((E.filter (fun e => f a e ≠ g i e)).card : ℝ) ≤ m) :
    (S.card : ℝ) ≤ T.card * exp (E.card / ((d:ℝ)+1) + 2*m*log ((d:ℝ)+1)) := by
  let K (i : I) := S.filter fun a => ((E.filter (fun e => f a e ≠ g i e)).card : ℝ) ≤ m
  have hs : S ⊆ T.biUnion K := by
    intro a ha
    obtain ⟨i,hi,hu⟩ := hd a ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hu⟩⟩
  have hb (i : I) (_ : i ∈ T) :
      ((K i).card : ℝ) ≤ exp (E.card / ((d:ℝ)+1) + 2*m*log ((d:ℝ)+1)) :=
    bound E (K i) f (g i) hz (fun a ha b hb =>
      hi _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1) (fun _ ha => (mem_filter.mp ha).2)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  exact hh.trans ((sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end Hamming

end

end SpectralFactors
