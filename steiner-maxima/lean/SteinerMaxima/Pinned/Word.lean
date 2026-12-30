module

public import SteinerMaxima.Pinned.Principal

@[expose] public section

/-! The error of a single line after removing the two complete orderings. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed

namespace Pinned

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R : ℝ} {H S : Site n}
  {l : List (Fin n)} {x y z p q : Fin n} {a : Tail n}

def fee (u : Phase n) (t : Table n) (C E R : ℝ) (H S : Site n)
    (p q y : Fin n) (a : Tail n) : ℝ :=
  (losses u H (y::suffix a) + bad S y a) * E + R +
    C * onlyTwo t p q y a + C * onlyFour p q y a

lemma word (h : Small u F L C E) (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C)
    (r : Resolved t F G L R) (ht : Sym3 (three t)) (hd : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (hs : Disjoint S H) (hl : H.card + S.card + 3 ≤ L) (y : Fin n) (a : Tail n) :
    ‖act (D u) (y :: suffix a) F H S - capture F H S p q (y :: suffix a)‖ ≤
      1000 * fee u t C E R H S p q y a := by
  have hc := h.nonneg
  have he := h.pos
  have hr := r.rn
  have h₂ := onlyTwo_nonneg t p q y a
  have h₄ := onlyFour_nonneg p q y a
  have hl₀ := losses_nonneg u H (y :: suffix a)
  have he₁ := mul_nonneg hl₀ he
  have he₂ := mul_nonneg hc h₂
  have he₄ := mul_nonneg hc h₄
  have hk : (y::suffix a).length ≤ 3 := by
    rw [List.length_cons]; have := suffix_le a; omega
  have hl' : H.card + S.card + (y::suffix a).length ≤ L := by omega
  unfold fee bad
  by_cases ha : Clear S (y :: suffix a)
  · rw [if_pos ha, capture_zero F H p q hp (fun hm => ha.2 p hm hp), sub_zero]
    have hb := many_enough h g r ht hd hp hq hs ha hl
    have h₁ := h.clean ha ⟨p,hp⟩ hl'
    refine (norm_split _ _).trans ((add_le_add h₁ (by
      rw [norm_mul]
      exact mul_le_mul (norm_U h.phase _) hb (norm_nonneg _) (by positivity) :
      ‖U u (y :: suffix a) * F H ((y :: suffix a).toFinset ∪ S)‖ ≤
        2^(y :: suffix a).length * (R+6*C*onlyTwo t p q y a))).trans ?_)
    · have h₅ : 6^(y :: suffix a).length ≤ (216:ℝ) :=
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hk).trans (by norm_num)
      have h₆ : 2^(y :: suffix a).length ≤ (8:ℝ) :=
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right h₅ he₁, mul_le_mul_of_nonneg_right h₆
        (show 0 ≤ R + 6*C*onlyTwo t p q y a by positivity), he₁,he₂,he₄,hr]
  rw [if_neg ha]
  by_cases ha' : ∀ i ∈ S, i ∈ y :: suffix a
  · have hb := ha' p hp
    have hb' := ha' q hq
    by_cases h3 : (y :: suffix a).length = 3
    · have h₇ := onlyFour_hit hd hb hb' h3
      have h₈ : capture F H S p q (y :: suffix a) = 0 := by
        refine if_neg ?_
        rintro ⟨_,hg|hg⟩ <;> simp [hg] at h3
      rw [h₈, sub_zero]
      have h₉ := h.raw hl'
      rw [h3] at h₉
      linarith only [h₉, mul_le_mul_of_nonneg_left h₇ hc,he₁,he₂,he₄,hr,he]
    rcases a with _|⟨z, _|w⟩
    · simp [suffix] at hb hb'
      exact (hd (hb.trans hb'.symm)).elim
    · change ‖act (D u) [y,z] F H S - capture F H S p q [y,z]‖ ≤ _
      refine (release h hd hp hq hs (by omega) ha').trans ?_
      linarith only [he₁,he₂,he₄,hr,he]
    · exact (h3 rfl).elim
  push Not at ha'
  obtain ⟨i,hi,hi'⟩ := ha'
  rw [capture_zero F H p q hi hi', sub_zero]
  have h₃ : 3^(y :: suffix a).length ≤ (27:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans (by norm_num)
  refine (h.survive hl' hi hi').trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₃ he,he₁,he₂,he₄,hr,he]

end Pinned

end

end SteinerMaxima
