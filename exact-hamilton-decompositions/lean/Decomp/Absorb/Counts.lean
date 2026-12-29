module

public import Decomp.Absorb.Tests
public import Decomp.Sector.Counts

@[expose] public section

/-!
# The global counts for the final outcome
-/

set_option linter.unusedSectionVars false

namespace Decomp.Absorb

open Finset Function ArcMarginals Decomp.Color Decomp.Sector Realization Realization.Slicing Realization.Witness

noncomputable section

open Classical in
/-- **Counting events** with polynomial dependencies, after the tests. -/
theorem count_events (e CC L L' : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : FinProd) (J : P.Outcome × P.Outcome × Finset P.ι → ℝ),
    PolyLaw e ρ n P J → ∀ (K : Type) [Fintype K] (A : K → P.Outcome → Prop) (reads : K → Finset P.ι) (m : ℝ),
      (∀ x, P.DependsOn (A x) ↑(reads x)) → PolyReads CC n reads → (Fintype.card K : ℝ) ≤ m * (n : ℝ) ^ CC →
        (n : ℝ) ^ (3 * CC + 2 * L + L' + 1) ≤ m →
          finalProb J (fun ω => m * (n : ℝ) ^ (-L) < |(#{x | A x ω} : ℝ) - ∑ x, P.prob (A x)|) ≤ (n : ℝ) ^ (-L') := by
  obtain ⟨n₀, h₀⟩ := global_count e CC L L' hρ
  refine ⟨n₀, fun n hn P J hJ K _ A reads m hd hr hK hm => ?_⟩
  have h1 := h₀ n hn P J hJ K (fun x ω => if A x ω then 1 else 0) reads m (fun x ω => by split_ifs <;> norm_num) (fun x ω => by split_ifs <;> norm_num)
    (fun x ω ω' h => if_congr (iff_of_eq (hd x ω ω' h)) rfl rfl) hr hK hm
  have e1 : ∀ ω, (∑ x, if A x ω then (1 : ℝ) else 0) = #{x | A x ω} := fun ω => by rw [card_filter]; push_cast; rfl
  have e2 : (P.expect fun ω => ∑ x, if A x ω then (1 : ℝ) else 0) = ∑ x, P.prob (A x) := by
    rw [expect_sum]
    exact sum_congr rfl fun x _ => (FinProd.prob_eq_expect P (A x)).symm
  simp only [e1] at h1 e2
  rw [e2] at h1
  exact h1

section

variable {P : FinProd}

lemma dependsOn_and {A : P.Outcome → Prop} {S : Set P.ι} (h : P.DependsOn A S) (p : Prop) : P.DependsOn (fun ω => p ∧ A ω) S := fun ω ω' hω => by
  simp only [h ω ω' hω]

lemma prob_and_const (p : Prop) [Decidable p] (A : P.Outcome → Prop) : P.prob (fun ω => p ∧ A ω) = if p then P.prob A else 0 := by
  split_ifs with h
  · simp [h]
  · simp only [h, false_and]; exact FinProd.prob_false P

/-- The mean of a count of events with the same probability, up to a small error. -/
lemma sum_prob_close {K : Type} [Fintype K] (p : K → Prop) [DecidablePred p] (A : K → P.Outcome → Prop) {x δ : ℝ} (h : ∀ i, p i → |P.prob (A i) - x| ≤ δ) :
    |∑ i, P.prob (fun ω => p i ∧ A i ω) - #{i | p i} * x| ≤ #{i | p i} * δ := by
  have e1 : ∑ i, P.prob (fun ω => p i ∧ A i ω) - #{i | p i} * x = ∑ i ∈ univ.filter p, (P.prob (A i) - x) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_filter]
    congr 1
    exact sum_congr rfl fun i _ => prob_and_const (p i) (A i)
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun i hi => h i (mem_filter.1 hi).2).trans ?_)
  rw [nsmul_eq_mul]

lemma sum_prob_ge {K : Type} [Fintype K] (p : K → Prop) [DecidablePred p] (A : K → P.Outcome → Prop) {x : ℝ} (h : ∀ i, p i → x ≤ P.prob (A i)) :
    #{i | p i} * x ≤ ∑ i, P.prob (fun ω => p i ∧ A i ω) := by
  have e1 : ∑ i, P.prob (fun ω => p i ∧ A i ω) = ∑ i ∈ univ.filter p, P.prob (A i) := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => prob_and_const (p i) (A i)
  rw [e1, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun i hi => h i (mem_filter.1 hi).2

end

section

variable {W E κ Λ : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype Λ] [DecidableEq Λ] {G : OGraph W E} {R d n : ℕ} {q : W × κ → Λ → ℝ} {q0 : ∀ l b, 0 ≤ q l b} {q1 : ∀ l, ∑ b, q l b = 1} {CC : ℝ}

/-- The dependencies of the boxes are polynomial, for each colour. -/
lemma poly_reading (hG : G.DegLE d) (h : (readBd d R : ℝ) ≤ (n : ℝ) ^ CC) (c : κ) {V : Type} [Fintype V] (f : V → W) (hf : Injective f) :
    PolyReads (P := space R E q q0 q1) CC n fun x => reading G R c (f x) := by
  refine ⟨fun x => le_trans (by exact_mod_cast card_reading' hG c (f x)) h, fun i => le_trans ?_ h⟩
  have h2 : #(univ.filter fun z => i ∈ reading G R c (f z)) ≤ #{x | i ∈ reading G R c x} :=
    card_le_card_of_injOn f (fun z hz => by simpa using hz) hf.injOn
  exact_mod_cast h2.trans (card_readers hG c i)

/-- The dependencies of the arcs are polynomial. -/
lemma poly_arcVars (hG : G.DegLE d) (h : (arcBd d R : ℝ) ≤ (n : ℝ) ^ CC) {r : ℕ} (hr : r ≤ R + 1) :
    PolyReads (P := space R E q q0 q1) CC n fun e => arcVars κ G R r e :=
  ⟨fun e => le_trans (by exact_mod_cast card_arcVars hG hr e) h, fun i => le_trans (by exact_mod_cast card_arcReaders hG hr i) h⟩

end

end

end Decomp.Absorb
