module

public import RS.Prob
public import RS.Basic

/-!
# Sums of degrees
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

namespace WP3

variable {α : Type*} [Fintype α] [DecidableEq α]

end WP3

open WP3

namespace WP3

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma card_filter_mem_eq_two {e : Sym2 α} (he : ¬ e.IsDiag) :
    (univ.filter (fun v => v ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have : univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [this, card_pair hab]

lemma sum_deg {F : Finset (Sym2 α)} (hF : IsLoopless F) : ∑ v, deg F v = 2 * F.card := by
  unfold deg
  calc ∑ v, (F.filter (fun e => v ∈ e)).card
      = ∑ v, ∑ e ∈ F, (if v ∈ e then 1 else 0) := by simp only [card_filter]
    _ = ∑ e ∈ F, ∑ v, (if v ∈ e then 1 else 0) := sum_comm
    _ = ∑ e ∈ F, (univ.filter (fun v => v ∈ e)).card := by simp only [card_filter]
    _ = ∑ _e ∈ F, 2 := sum_congr rfl (fun e he => card_filter_mem_eq_two (hF e he))
    _ = 2 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]

end WP3

namespace WP3

variable {α : Type*} [Fintype α] [DecidableEq α]

end WP3

end RuskeySavage
