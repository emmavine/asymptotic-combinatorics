module

public import SteinerMaxima.FreeRows.Clear

@[expose] public section

/-! A single bound for diagonal, distinct and repeated words. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

def bill (u : Phase n) (H : Site n) (C E R : ℝ) (x y : Fin n) (a : Tail n) : ℝ :=
  10^7 * (loss u H x * loss u H y * C + losses u H (row x y a) * E +
    (losses u H (row x y a) * C + E) * repeats (row x y a) + twoCost a * E +
    R + pile x y a * C)

lemma approx (h : Small u F L C (C/n)) (hm : Mass t)
    (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C) (r : Resolved t F G L R)
    (hl : H.card+4 ≤ L) (x y : Fin n) (a : Tail n) :
    ‖act (D u) (row x y a) F H ∅ - main u t F G H x y a‖ ≤
      bill u H C (C/n) R x y a := by
  have ha := losses_nonneg u H (row x y a)
  have he := h.pos
  have hc := h.nonneg
  have hr := r.rn
  have hb := mul_nonneg (twoCost_nonneg a) he
  have hp := mul_nonneg (pile_nonneg x y a) hc
  have h₁ := mul_nonneg (mul_nonneg (loss_nonneg u H x) (loss_nonneg u H y)) hc
  have h₂ := mul_nonneg ha he
  unfold bill repeats
  by_cases hd : (row x y a).Nodup
  · rw [if_pos hd, mul_zero]
    have hk := suffix_le a
    have hi := h.distinct (H:=H) (x:=x) (y:=y) (l:=suffix a)
      hd (by simp only [List.length_cons]; omega) hk
    have hj := leading h hm g r hl hd
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (U u (row x y a) * F H (row x y a).toFinset) _).trans ?_
    simp only [row] at hj h₂ ⊢
    linarith only [hi,hj,h₁,h₂,hp,hb,hr]
  rw [if_neg hd, mul_one]
  by_cases hn : a = none
  · subst a
    have hxy : x = y := by simpa [row,suffix] using hd
    subst y
    have hh := h.diagonal (H:=H) x (by omega)
    rw [main, if_pos rfl]
    have h₃ := mul_nonneg (loss_nonneg u H x) hc
    simp only [row,suffix,losses_cons,show losses u H [] = 0 by rfl,add_zero] at h₂ ⊢
    linarith only [hh,h₁,h₂,h₃,hp,hb,hr,he]
  refine (norm_sub_le _ _).trans ?_
  have hi := long_repeat h hl x y a hn
  have hj := main_long h hm g hl x y a hn
  linarith only [hi,hj,h₁,h₂,hp,hb,hr,he,mul_nonneg ha hc]

end FreeRows

end

end SteinerMaxima
