module

public import ArcMarginals.Realization.Steps

@[expose] public section

/-!
# Short products of a dispersed walk
-/

set_option linter.unusedSectionVars false

namespace Realization.System

open Finset Toolbox

variable {γ : Type} [Fintype γ] [DecidableEq γ]

open Classical in
/-- One step of neighbourhood in the support of `Q`. -/
noncomputable def nb (Q : γ → γ → ℝ) (S : Finset γ) : Finset γ :=
  S.biUnion fun x => univ.filter fun y => Q x y ≠ 0

lemma mem_nb {Q : γ → γ → ℝ} {S : Finset γ} {y : γ} : y ∈ nb Q S ↔ ∃ x ∈ S, Q x y ≠ 0 := by
  simp [nb]

lemma nb_card (Q : γ → γ → ℝ) {d : ℕ} (hd : ∀ x, (univ.filter fun y => Q x y ≠ 0).card ≤ d)
    (S : Finset γ) : (nb Q S).card ≤ S.card * d := by
  classical
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun x _ => hd x).trans_eq ?_
  rw [sum_const, smul_eq_mul]

lemma short_sum {Q : γ → γ → ℝ} {d M : ℕ} {b : ℝ} (hd : ∀ x, (univ.filter fun y => Q x y ≠ 0).card ≤ d)
    (d1 : 1 ≤ d) (loc : ∀ S T : Finset γ, S.card ≤ M → T.card ≤ M → LocalNormLE Q S T b) (f : γ → ℝ) :
    ∀ (j : ℕ) (S : Finset γ), S.card * d ^ j ≤ M →
      ∑ w ∈ S, iterP Q j f w ^ 2 ≤ (b ^ 2) ^ j * ∑ w ∈ (nb Q)^[j] S, f w ^ 2
  | 0, S, _ => by simp [iterP]
  | j + 1, S, hS => by
    have hS1 : S.card * d ≤ M := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero j) d)) hS
    have hSM : S.card ≤ M := le_trans (Nat.le_mul_of_pos_right _ d1) hS1
    have hT : (nb Q S).card ≤ M := (nb_card Q hd S).trans hS1
    have hTj : (nb Q S).card * d ^ j ≤ M := by
      refine le_trans (Nat.mul_le_mul_right _ (nb_card Q hd S)) ?_
      rwa [mul_assoc, ← pow_succ']
    have ih := short_sum hd d1 loc f j (nb Q S) hTj
    set g := iterP Q j f with hg
    set u := iterP Q (j + 1) f with hu
    have row : ∀ w ∈ S, u w = ∑ y ∈ nb Q S, Q w y * g y := by
      intro w hw
      change ∑ y, Q w y * g y = _
      refine (sum_subset (subset_univ _) fun y _ hy => ?_).symm
      have : Q w y = 0 := by
        by_contra c
        exact hy (mem_nb.2 ⟨w, hw, c⟩)
      rw [this, zero_mul]
    have e : ∑ x ∈ S, ∑ y ∈ nb Q S, Q x y * u x * g y = ∑ w ∈ S, u w ^ 2 := by
      refine sum_congr rfl fun w hw => ?_
      rw [sq]
      conv_rhs => arg 2; rw [row w hw]
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have h := loc S (nb Q S) hSM hT u g
    rw [e] at h
    have U0 : 0 ≤ ∑ w ∈ S, u w ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have G0 : 0 ≤ ∑ w ∈ nb Q S, g w ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have step : ∑ w ∈ S, u w ^ 2 ≤ b ^ 2 * ∑ w ∈ nb Q S, g w ^ 2 := by
      rcases eq_or_lt_of_le U0 with h0 | h0
      · rw [← h0]; exact mul_nonneg (sq_nonneg _) G0
      · refine le_of_mul_le_mul_left ?_ h0
        rw [← sq]
        exact h.trans_eq (by ring)
    refine step.trans ?_
    rw [pow_succ' (b ^ 2) j, mul_assoc, Function.iterate_succ_apply]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

/-- Pointwise form. -/
lemma short_point {Q : γ → γ → ℝ} {d M : ℕ} {b : ℝ} (hd : ∀ x, (univ.filter fun y => Q x y ≠ 0).card ≤ d)
    (d1 : 1 ≤ d) (loc : ∀ S T : Finset γ, S.card ≤ M → T.card ≤ M → LocalNormLE Q S T b) (f : γ → ℝ)
    (j : ℕ) (v : γ) (hM : d ^ j ≤ M) :
    iterP Q j f v ^ 2 ≤ (b ^ 2) ^ j * ∑ w ∈ (nb Q)^[j] {v}, f w ^ 2 := by
  have h := short_sum hd d1 loc f j {v} (by rwa [card_singleton, one_mul])
  rwa [sum_singleton] at h

end Realization.System
