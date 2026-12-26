module

public import LatinSeq.Main

@[expose] public section

/-!
# Tests of the definitions

* `numLatin` is `1, 2, 12, 576` for `n = 1, 2, 3, 4`;
* for `n = 2` and `n = 3` the two laws are equal (`laws_two`, `laws_three`), hence `relEnt = tvDist = 0`;
* for `n = 4` they are not: the two rows `1, (01)(23)` have probability `1/144` under the uniform law and `1/216` under
  the sequential law (`uniformLaw_four`, `seqLaw_four`).
-/

namespace LatinSeq

open Finset Equiv
open OneFactorizations (Apart cnt natCard_tuples)

/-! ## Counting -/

theorem numLatin_eq_cnt {n : ℕ} (hn : 0 < n) : numLatin n = cnt Apart n (univ : Finset (Perm (Fin n))) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← natCard_tuples Apart (fun _ _ h => h.symm) (fun a h => h (0 : Fin n) rfl)]
  unfold numLatin
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_)
  simp [isLatinSquare_iff, IsPartial]

theorem numLatin_one : numLatin 1 = 1 := by rw [numLatin_eq_cnt one_pos]; decide +kernel
theorem numLatin_two : numLatin 2 = 2 := by rw [numLatin_eq_cnt two_pos]; decide +kernel
theorem numLatin_three : numLatin 3 = 12 := by rw [numLatin_eq_cnt three_pos]; decide +kernel
theorem numLatin_four : numLatin 4 = 576 := by rw [numLatin_eq_cnt four_pos]; decide +kernel

/-! ## The two laws -/

instance {n t : ℕ} (σ : Fin t → Perm (Fin n)) : Decidable (IsRectangle σ) := by unfold IsRectangle; infer_instance

/-- The Latin squares which extend `σ`, counted row by row. -/
def ext {n t : ℕ} (σ : Fin t → Perm (Fin n)) (m : ℕ) : ℕ := cnt Apart m (univ.filter fun τ => ∀ i, Apart (σ i) τ)

/-- `available`, computably. -/
def av {n t : ℕ} (σ : Fin t → Perm (Fin n)) (i : Fin t) : ℕ :=
  (univ.filter fun τ : Perm (Fin n) => ∀ j < i, ∀ c, τ c ≠ σ j c).card

lemma available_eq_av {n t : ℕ} (σ : Fin t → Perm (Fin n)) (i : Fin t) : available σ i = av σ i := by
  unfold available av
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma uniformLaw_eq_ext {n t m : ℕ} (hn : 0 < n) (h : t + m = n) {σ : Fin t → Perm (Fin n)} (hσ : IsRectangle σ) :
    uniformLaw n t σ = ext σ m / numLatin n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [uniformLaw_eq (by omega), pStar_eq h, card_facts_top]
  congr 2
  unfold ext compl
  rw [← natCard_tuples Apart (fun _ _ h => h.symm) (fun a h => h (0 : Fin n) rfl), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, isPartial_append]
  constructor
  · rintro ⟨_, h2, h3⟩; exact ⟨fun i j => h3 j i, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(isRectangle_iff σ).1 hσ, h2, fun i t => h1 t i⟩

lemma laws_eq_of_nat {n t m : ℕ} (hn : 0 < n) (h : t + m = n)
    (H : ∀ σ : Fin t → Perm (Fin n), IsRectangle σ → ext σ m * ∏ i, av σ i = numLatin n) (σ : Fin t → Perm (Fin n)) :
    uniformLaw n t σ = seqLaw n t σ := by
  by_cases hσ : IsRectangle σ
  · have hL : (0 : ℝ) < numLatin n := by exact_mod_cast numLatin_pos n
    have H' : (ext σ m : ℝ) * ∏ i, (av σ i : ℝ) = numLatin n := by exact_mod_cast H σ hσ
    have h0 : ∏ i, (av σ i : ℝ) ≠ 0 := fun h => by rw [h, mul_zero] at H'; exact hL.ne H'
    rw [uniformLaw_eq_ext hn h hσ, seqLaw, if_pos hσ, prod_inv_distrib, div_eq_iff hL.ne', eq_comm,
      inv_mul_eq_div, div_eq_iff (by simpa only [available_eq_av] using h0), ← H']
    simp only [available_eq_av]
  · have h1 : ¬ IsPartial σ := fun h => hσ ((isRectangle_iff σ).2 h)
    rw [uniformLaw_eq (by omega), seqLaw_eq]
    simp [pStar, qW, h1]

lemma zero_of_laws {n t : ℕ} (h : ∀ σ : Fin t → Perm (Fin n), uniformLaw n t σ = seqLaw n t σ) :
    relEnt n t = 0 ∧ tvDist n t = 0 := by
  constructor
  · refine sum_eq_zero fun σ _ => ?_
    rw [h σ]
    rcases eq_or_ne (seqLaw n t σ) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [div_self h0, Real.log_one, mul_zero]
  · simp [tvDist, h]

theorem laws_two : ∀ t ≤ 2, relEnt 2 t = 0 ∧ tvDist 2 t = 0 := by
  intro t ht
  refine zero_of_laws (laws_eq_of_nat two_pos (Nat.add_sub_cancel' ht) ?_)
  rw [numLatin_two]
  interval_cases t <;> decide +kernel

theorem laws_three : ∀ t ≤ 3, relEnt 3 t = 0 ∧ tvDist 3 t = 0 := by
  intro t ht
  refine zero_of_laws (laws_eq_of_nat three_pos (Nat.add_sub_cancel' ht) ?_)
  rw [numLatin_three]
  interval_cases t <;> decide +kernel

/-- The rows `1` and `(01)(23)`. -/
def twoRows : Fin 2 → Perm (Fin 4) := ![1, swap 0 1 * swap 2 3]

theorem uniformLaw_four : uniformLaw 4 2 twoRows = 1 / 144 := by
  rw [uniformLaw_eq_ext four_pos (m := 2) rfl (by decide +kernel), numLatin_four,
    show ext twoRows 2 = 4 by decide +kernel]
  norm_num

theorem seqLaw_four : seqLaw 4 2 twoRows = 1 / 216 := by
  rw [seqLaw, if_pos (by decide +kernel), Fin.prod_univ_two, available_eq_av, available_eq_av,
    show av twoRows 0 = 24 by decide +kernel, show av twoRows 1 = 9 by decide +kernel]
  norm_num

/-! ## The admissible words exist, and give the intercalates -/

/-- The word `a b a b`: for two rows `a ≠ b`, the cycles are the intercalates of these rows, each one counted twice. -/
def intercalateWord : Word := ⟨2, 2, ![0, 0], ![1, 1]⟩

theorem intercalateWord_admissible : intercalateWord.Admissible := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> decide
  · intro t; fin_cases t <;> decide
  · have h : ∀ a : Fin 2, 2 ≤ (univ.filter fun t : Fin 2 => (![0, 0] : Fin 2 → Fin 2) t = a).card +
        (univ.filter fun t : Fin 2 => (![1, 1] : Fin 2 → Fin 2) t = a).card := by decide
    intro a
    have e : ∀ (f : Fin 2 → Fin 2) (d : DecidablePred fun t => f t = a),
        (@Finset.filter _ (fun t => f t = a) d univ).card = (univ.filter fun t => f t = a).card := by
      intro f d; congr
    exact (h a).trans_eq (congrArg₂ (· + ·) (e _ _).symm (e _ _).symm)

end LatinSeq
