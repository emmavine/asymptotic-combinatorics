module

public import HamRows.Steps

/-!
# The law of the revealed row

`av G l f`: the mean of `f` over the perfect matchings which agree with the steps `l`. It is a martingale for `rKern G`
(`mean_av`), so its expectation after any number of steps is the mean over all perfect matchings (`E_av`).
-/

@[expose] public section

namespace HamRows.Reveal

open Finset Equiv Intercalates
open Schedules (Kern)
open scoped Classical

noncomputable section

/-! ## Expectations along the histories which can occur -/

section Inv

variable {α : Type} [Fintype α] (K : Kern α)

theorem E_mono_inv {I : List α → Prop} {f g : List α → ℝ} (T : ℕ) :
    ∀ h : List α, I h → (∀ h' a, h'.length < h.length + T → I h' → K.p h' a ≠ 0 → I (h' ++ [a])) →
      (∀ h' : List α, h'.length = h.length + T → I h' → f h' ≤ g h') → K.E T f h ≤ K.E T g h := by
  induction T with
  | zero => intro h ih _ H; exact H h rfl ih
  | succ T hT =>
    intro h ih step H
    simp only [Kern.E, smul_eq_mul]
    refine sum_le_sum fun a _ => ?_
    rcases eq_or_ne (K.p h a) 0 with z | z
    · rw [z, zero_mul, zero_mul]
    · have len : (h ++ [a]).length = h.length + 1 := by simp
      refine mul_le_mul_of_nonneg_left (hT _ (step h a (by omega) ih z) (fun h' b l => step h' b (by omega)) fun h' l i => ?_)
        (K.nonneg h a)
      exact H h' (by omega) i

end Inv

variable {n : ℕ} {G : Fin n → Fin n → Prop}

/-! ## The state -/

theorem st_append (l : List (Stp n)) (a : Stp n) :
    st (l ++ [a]) = a.elim (st l) fun p => ((st l).1.erase p.1, rep (st l).2 p.1 p.2) := by
  unfold st; rw [List.foldl_append]; rfl

theorem bet_append (β : Perm (Fin n)) (l : List (Stp n)) (a : Stp n) :
    bet β (l ++ [a]) = a.elim (bet β l) fun p => rep (bet β l) p.1 p.2 := by
  unfold bet; rw [List.foldl_append]; rfl

@[simp] theorem st_nil : st ([] : List (Stp n)) = (univ, 1) := rfl
@[simp] theorem bet_nil (β : Perm (Fin n)) : bet β [] = β := rfl

/-- The perfect matchings which agree with the steps. -/
def pms (G : Fin n → Fin n → Prop) (l : List (Stp n)) : Finset (Perm (Fin n)) := pm G (st l).1 (st l).2

theorem pms_nil : pms G [] = matchings G := pm_univ 1

theorem pms_none (l : List (Stp n)) : pms G (l ++ [none]) = pms G l := by unfold pms; rw [st_append]; rfl

/-- After a possible step `(x, y)`: the matchings with the symbol `y` in the column `x`. -/
theorem pms_some {l : List (Stp n)} {x y : Fin n} (hx : x ∈ (st l).1) (h : (pmE G (st l).1 (st l).2 x y).Nonempty) :
    pms G (l ++ [some (x, y)]) = (pms G l).filter fun σ => σ x = y := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨h1, h2⟩ := mem_filter.1 hσ
  have hy : y ∈ syms (st l).1 (st l).2 := h2 ▸ pm_apply_mem h1 hx
  have hG : G x y := h2 ▸ (mem_pm.1 h1).2 x hx
  unfold pms
  rw [st_append]
  exact (pmE_eq hx hy hG).symm

/-! ## The mean over the matchings -/

def av (G : Fin n → Fin n → Prop) (l : List (Stp n)) (f : Perm (Fin n) → ℝ) : ℝ := (∑ σ ∈ pms G l, f σ) / (pms G l).card

theorem av_nil (f : Perm (Fin n) → ℝ) : av G [] f = ex G f := by unfold av ex; rw [pms_nil]

/-- The mean of a function of the next step. -/
theorem mean_live {l : List (Stp n)} (hl : Live G l) (φ : Stp n → ℝ) :
    (rKern G).mean φ l = (∑ x ∈ (st l).1, ∑ y, prE G (st l).1 (st l).2 x y * φ (some (x, y))) / (st l).1.card := by
  unfold Kern.mean
  rw [Fintype.sum_option]
  simp only [rKern, if_pos hl, zero_mul, zero_add]
  rw [Fintype.sum_prod_type, sum_div, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ (st l).1)]
  have z : ∑ x ∈ univ.filter (fun x => x ∉ (st l).1), ∑ y, (if (x, y).1 ∈ (st l).1 then
      prE G (st l).1 (st l).2 (x, y).1 (x, y).2 / (st l).1.card else 0) * φ (some (x, y)) = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y _ => ?_
    rw [if_neg (mem_filter.1 hx).2, zero_mul]
  rw [z, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [if_pos hx]; ring

theorem mean_dead {l : List (Stp n)} (hl : ¬Live G l) (φ : Stp n → ℝ) : (rKern G).mean φ l = φ none := by
  unfold Kern.mean
  rw [Fintype.sum_option]
  simp only [rKern, if_neg hl, one_mul, zero_mul, sum_const_zero, add_zero]

/-- **The mean over the matchings is a martingale.** -/
theorem mean_av (l : List (Stp n)) (f : Perm (Fin n) → ℝ) : (rKern G).mean (fun a => av G (l ++ [a]) f) l = av G l f := by
  by_cases hl : Live G l
  · rw [mean_live hl]
    have c0 : ((st l).1.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hl.1).ne'
    have one : ∀ x ∈ (st l).1, ∑ y, prE G (st l).1 (st l).2 x y * av G (l ++ [some (x, y)]) f = av G l f := by
      intro x hx
      have term : ∀ y, prE G (st l).1 (st l).2 x y * av G (l ++ [some (x, y)]) f =
          (∑ σ ∈ (pms G l).filter (fun σ => σ x = y), f σ) / (pms G l).card := by
        intro y
        have e : pmE G (st l).1 (st l).2 x y = (pms G l).filter fun σ => σ x = y := rfl
        by_cases h : (pmE G (st l).1 (st l).2 x y).Nonempty
        · unfold prE av
          rw [pms_some hx h, e]
          have c1 : (((pms G l).filter fun σ => σ x = y).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 h).ne'
          have c2 : pm G (st l).1 (st l).2 = pms G l := rfl
          rw [c2]
          have c3 : ((pms G l).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hl.2).ne'
          field_simp
        · rw [not_nonempty_iff_eq_empty] at h
          unfold prE
          rw [h, card_empty, Nat.cast_zero, zero_div, zero_mul, ← e, h, sum_empty, zero_div]
      rw [sum_congr rfl fun y _ => term y, ← sum_div]
      unfold av
      congr 1
      exact sum_fiberwise (pms G l) (fun σ => σ x) f
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_div_assoc, mul_div_cancel₀ _ c0]
  · rw [mean_dead hl]; unfold av; rw [pms_none]

theorem E_av (T : ℕ) (f : Perm (Fin n) → ℝ) : (rKern G).E T (fun l => av G l f) [] = ex G f := by
  induction T with
  | zero => exact av_nil f
  | succ T ih =>
    rw [Kern.E_succ_real]
    simp only [mean_av]
    exact ih

/-- The mean over the matchings does not depend on the way in which the host is decided. -/
theorem ex_inst (i j : DecidableRel G) (f : Perm (Fin n) → ℝ) : @ex _ _ _ G i f = @ex _ _ _ G j f := by
  rw [Subsingleton.elim i j]

theorem mem_matchings' {G : Fin n → Fin n → Prop} [DecidableRel G] {σ : Perm (Fin n)} : σ ∈ matchings G ↔ ∀ c, G c (σ c) := by
  simp [matchings]

/-! ## The histories which can occur -/

/-- The number of the remaining columns, and there is a perfect matching. -/
def Ok (G : Fin n → Fin n → Prop) (l : List (Stp n)) : Prop := (st l).1.card + l.length = n ∧ (pms G l).Nonempty

theorem ok_nil (h : ∃ σ : Perm (Fin n), ∀ c, G c (σ c)) : Ok G [] :=
  ⟨by simp, by obtain ⟨σ, hσ⟩ := h; rw [pms_nil]; exact ⟨σ, mem_matchings'.2 hσ⟩⟩

theorem Ok.live {l : List (Stp n)} (h : Ok G l) (hl : l.length < n) : Live G l :=
  ⟨card_pos.1 (by have := h.1; omega), h.2⟩

/-- A step of positive probability. -/
theorem step_of_ne {l : List (Stp n)} (h : Ok G l) (hl : l.length < n) {a : Stp n} (ha : (rKern G).p l a ≠ 0) :
    ∃ x y, a = some (x, y) ∧ x ∈ (st l).1 ∧ (pmE G (st l).1 (st l).2 x y).Nonempty := by
  have live := h.live hl
  rcases a with _ | ⟨x, y⟩
  · exact absurd (by simp only [rKern, if_pos live]) ha
  · simp only [rKern, if_pos live] at ha
    by_cases hx : x ∈ (st l).1
    · rw [if_pos hx] at ha
      refine ⟨x, y, rfl, hx, ?_⟩
      by_contra q
      rw [not_nonempty_iff_eq_empty] at q
      exact ha (by unfold prE; rw [q]; simp)
    · exact absurd (if_neg hx) ha

theorem ok_step {l : List (Stp n)} (h : Ok G l) (hl : l.length < n) {a : Stp n} (ha : (rKern G).p l a ≠ 0) : Ok G (l ++ [a]) := by
  obtain ⟨x, y, rfl, hx, hy⟩ := step_of_ne h hl ha
  refine ⟨?_, ?_⟩
  · rw [st_append, List.length_append, List.length_singleton]
    change ((st l).1.erase x).card + _ = n
    rw [card_erase_of_mem hx]
    have := card_pos.2 ⟨x, hx⟩
    have := h.1
    omega
  · rw [pms_some hx hy]; exact hy

end

end HamRows.Reveal
