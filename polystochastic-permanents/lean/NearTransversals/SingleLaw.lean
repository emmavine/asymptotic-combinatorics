module

public import NearTransversals.SingleMarginal

@[expose] public section

/-! Effective support laws with one common alphabet, including coincident active places. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Reveal

variable {n N : ℕ} {a : Point n} {lam R β : ℝ} {S : Places} {p : Box n → ℝ} {E : System n}

theorem letters_law (h : LineLaw p) (hs : S.Nonempty) (hr : 0 < R)
    (ht : ∀ v, p v ≠ 0 → Shape S.card (letters S v))
    (hb : S.card = 2 → ∑ v, p v ≤ 1/R) : Law n R S.card (push p (letters S)) := by
  refine push_law h.nonneg ht h.total ?_ ?_ ?_ (repeated_total h hs) ?_
  · rintro ⟨⟨⟩,x⟩; exact one_hit h S x
  · rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩ hne
    exact two_hit h S (fun e => hne (Prod.ext rfl e))
  · by_cases he : S.card = 2
    · refine le_trans (sum_le_sum fun v _ => ?_) (hb he)
      exact mul_le_of_le_one_right (h.nonneg v) (flag_le _)
    · have hh (v : Box n) : p v * flag ((letters S v).card = 2) = 0 := by
        by_cases hv : p v = 0
        · rw [hv,zero_mul]
        have hl : (letters S v).card ≠ 2 := by
          rcases (ht v hv).2.2 with he' | hr'
          · omega
          · rw [hr'.2]; decide
        rw [flag_neg hl,mul_zero]
      rw [sum_eq_zero (fun v _ => hh v)]
      positivity
  · rintro ⟨⟨⟩,x⟩
    exact repeated_hit h S x

theorem triple_law (hE : IsSteiner E) (hn : 0 < n) (hr : 0 < R) :
    Law n R 3 (push (probability (incidence E)) (letters univ)) := by
  simpa only [card_univ,Fintype.card_fin] using
    letters_law ((incidence_poly hE).lineLaw hn) (S := univ) univ_nonempty hr
      (fun v hv => by simpa only [card_univ,Fintype.card_fin] using triple_shape hE hv)
      (by simp)

theorem kind_law (hE : IsSteiner E) (h : Frame (incidence E) a lam) (hl : 3/4 ≤ lam)
    (hr : Reserve n N β R (1-lam)) (t : Kind) :
    Law n R t.places.card (push (fun v => ‖Kind.weight (incidence E) a lam t v‖)
      (letters t.places)) := by
  have hw := incidence_poly hE
  refine letters_law (Kind.lines h hw hl t) t.nonempty hr.rpos ?_ ?_
  · intro v hv
    cases t with
    | triple =>
      simp only [Kind.weight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.prob_nonneg _)] at hv
      rw [Kind.triple_card]
      exact triple_shape hE hv
    | pair i => exact small_shape (Kind.pair i).nonempty (by simp) v
    | free i => exact small_shape (Kind.free i).nonempty (by simp) v
  · cases t with
    | triple => simp
    | pair i => exact fun _ => h.pair_mass hw hr i
    | free i => simp

end

end NearTransversals.OneBlock
