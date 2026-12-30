module

public import SteinerMaxima.FreeRows.Single

@[expose] public section

/-! Evaluation of distinct fully marked rows. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace FreeRows

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {F G : Field n} {L : ℕ} {C E R P : ℝ} {H : Site n}
  {l : List (Fin n)} {x y z w : Fin n} {a : Tail n}

lemma touch (h : Small u F L C (C/n)) (hm : Mass t)
    (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C) (hl : H.card+4 ≤ L)
    (hh : ¬(x ∉ H ∧ y ∉ H ∧ z ∉ H)) :
    ‖U u [x,y,z] * F H [x,y,z].toFinset - main u t F G H x y (some (z,none))‖ ≤
      4800000 * (losses u H [x,y,z] * (C/n)) := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ [x,y,z].toFinset, i ∈ H := by
    by_contra! h'
    exact hh ⟨h' x (by simp), h' y (by simp), h' z (by simp)⟩
  rw [h.compatible _ _ i hi' hi, mul_zero, zero_sub, norm_neg]
  refine (main_long h hm g hl x y _ (by simp)).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left h.pos ?_) (by norm_num))
  simp only [losses, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hx := loss_nonneg u H x
  have hy := loss_nonneg u H y
  have hz := loss_nonneg u H z
  have he : 1 ≤ loss u H i := by
    simp [loss, hi']
  simp at hi
  rcases hi with rfl|rfl|rfl <;> linarith

lemma leading (h : Small u F L C (C/n)) (hm : Mass t)
    (g : ∀ I : Site n, I.card ≤ L → ‖G I ∅‖ ≤ C) (r : Resolved t F G L R)
    (hl : H.card+4 ≤ L) (hd : (row x y a).Nodup) :
    ‖U u (row x y a) * F H (row x y a).toFinset - main u t F G H x y a‖ ≤
      4800000 * (losses u H (row x y a) * (C/n)) + 16 * R + 4 * (C/n) * twoCost a := by
  have ha := losses_nonneg u H (row x y a)
  have he := h.pos
  have hr := r.rn
  have ht := twoCost_nonneg a
  have h₀ : (row x y a).length ≤ 4 := by
    have := suffix_le a; simp only [row, List.length_cons]; omega
  have h₁ : H.card + (row x y a).toFinset.card ≤ L := by
    rw [List.toFinset_card_of_nodup hd]
    omega
  have hu := norm_U h.phase (row x y a)
  rcases a with _|⟨z, _|w⟩
  · have hxy : x ≠ y := by simpa [row, suffix] using hd
    have hb := h.marked H (row x y none).toFinset (by exact ⟨x, by simp [row]⟩) h₁
    have hu' : ‖U u (row x y none)‖ ≤ 4 := by convert hu using 1; norm_num [row,suffix]
    rw [main, if_neg hxy, sub_zero, norm_mul, twoCost, if_pos rfl, mul_one]
    exact (mul_le_mul hu' hb (norm_nonneg _) (by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))
  · by_cases hh : x ∉ H ∧ y ∉ H ∧ z ∉ H
    · simp [row, suffix] at hd
      have hb := r.triple H x y z hd.1.1 hd.1.2 hd.2 hh.1 hh.2.1 hh.2.2 (by omega)
      have hu' : ‖U u [x,y,z]‖ ≤ 8 := by convert norm_U h.phase [x,y,z] using 1; norm_num
      have hset : (row x y (some (z,none))).toFinset = {x,y,z} := by simp [row, suffix]
      rw [hset]
      change ‖U u [x,y,z] * F H {x,y,z} - U u [x,y,z] *
        (6 * three t x y z * G (insert x (insert y (insert z H))) ∅)‖ ≤ _
      rw [← mul_sub, norm_mul]
      refine (mul_le_mul hu' hb (norm_nonneg _) (by norm_num)).trans ?_
      linarith only [hr, mul_nonneg ha he, mul_nonneg he ht]
    · refine (touch h hm g hl hh).trans ?_
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ 16*R)).trans
        (le_add_of_nonneg_right (by positivity))
  · have hk : (row x y (some (z,some w))).toFinset.card = 4 :=
      (List.toFinset_card_of_nodup hd).trans rfl
    have hb := r.many H (row x y (some (z,some w))).toFinset hk.ge h₁
    have hu' : ‖U u (row x y (some (z,some w)))‖ ≤ 16 := by
      convert hu using 1; norm_num [row,suffix]
    rw [main, sub_zero, norm_mul]
    exact (mul_le_mul hu' hb (norm_nonneg _) (by norm_num)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end FreeRows

end

end SteinerMaxima
