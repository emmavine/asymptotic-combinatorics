module

public import Decomp.Sector.Resample
public import Decomp.Sector.Asymp

@[expose] public section

/-!
# Polynomial families of tests and their final laws

A family `Te : Tests P` is admissible if `PolyTests e ρ n Te`. Several families are put together, and `exists_final` then gives a law `J` of
(initial outcome, final outcome, redrawn variables) with `PolyLaw e ρ n P J`. A statement "after the tests" holds for every law `PolyLaw`
whose outcomes pass the tests; a global statement is a bound for its probability `finalProb J`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Sector

open Finset Filter Topology ArcMarginals Realization.Witness Realization.Slicing

noncomputable section

variable {P : FinProd}

/-- Polynomial dependencies, in both directions. -/
structure PolyReads (e : ℝ) (n : ℕ) {κ : Type} [Fintype κ] (reads : κ → Finset P.ι) : Prop where
  card : ∀ k, (#(reads k) : ℝ) ≤ (n : ℝ) ^ e
  deg : ∀ i, (#(univ.filter fun k => i ∈ reads k) : ℝ) ≤ (n : ℝ) ^ e

/-- **Admissible tests**: each test reads at most `n ^ e` variables, and the risk per variable is at most `exp (-n ^ ρ)`. -/
structure PolyTests (e ρ : ℝ) (n : ℕ) (Te : Tests P) : Prop where
  card : ∀ t, (#(Te.vars t) : ℝ) ≤ (n : ℝ) ^ e
  half : ∀ t, P.prob (Te.fails t) ≤ 1 / 2
  risk : ∀ i, ∑ t ∈ univ.filter (fun t => i ∈ Te.vars t), P.prob (Te.fails t) ≤ Real.exp (-(n : ℝ) ^ ρ)

/-- **The final laws**: `J` is the law of a resampling with polynomial tests and very small risk. -/
def PolyLaw (e ρ : ℝ) (n : ℕ) (P : FinProd) (J : P.Outcome × P.Outcome × Finset P.ι → ℝ) : Prop :=
  ∃ (s : ℕ) (G : ℝ), 0 < s ∧ (s : ℝ) ≤ (n : ℝ) ^ e ∧ 0 ≤ G ∧ G ≤ Real.exp (-(n : ℝ) ^ ρ) ∧ Resampled P s G J

/-- The union of families of tests. -/
def _root_.Realization.Witness.Tests.sigma {κ : Type} [Fintype κ] [DecidableEq κ] (Te : κ → Tests P) : Tests P where
  T := Σ k, (Te k).T
  vars t := (Te t.1).vars t.2
  fails t := (Te t.1).fails t.2
  local_ t := (Te t.1).local_ t.2

lemma PolyTests.mono {e e' ρ ρ' : ℝ} {n : ℕ} (hn : 1 ≤ n) {Te : Tests P} (h : PolyTests e ρ n Te) (he : e ≤ e') (hρ : ρ' ≤ ρ) :
    PolyTests e' ρ' n Te :=
  ⟨fun t => (h.card t).trans (rpow_mono hn he), h.half, fun i => (h.risk i).trans (Real.exp_le_exp.2 (neg_le_neg (rpow_mono hn hρ)))⟩

lemma PolyLaw.mono {e e' ρ ρ' : ℝ} {n : ℕ} (hn : 1 ≤ n) {J : P.Outcome × P.Outcome × Finset P.ι → ℝ} (h : PolyLaw e ρ n P J) (he : e ≤ e')
    (hρ : ρ' ≤ ρ) : PolyLaw e' ρ' n P J := by
  obtain ⟨s, G, s0, hs, G0, hG, R⟩ := h
  exact ⟨s, G, s0, hs.trans (rpow_mono hn he), G0, hG.trans (Real.exp_le_exp.2 (neg_le_neg (rpow_mono hn hρ))), R⟩

lemma PolyReads.mono {e e' : ℝ} {n : ℕ} (hn : 1 ≤ n) {κ : Type} [Fintype κ] {reads : κ → Finset P.ι} (h : PolyReads e n reads) (he : e ≤ e') :
    PolyReads e' n reads :=
  ⟨fun k => (h.card k).trans (rpow_mono hn he), fun i => (h.deg i).trans (rpow_mono hn he)⟩

/-- **Enlarging a set of tests**: a union of at most `n ^ c` admissible families is admissible. -/
theorem polyTests_sigma (e c : ℝ) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ' < ρ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : FinProd) (κ : Type) [Fintype κ] [DecidableEq κ]
    (Te : κ → Tests P), (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ c → (∀ k, PolyTests e ρ n (Te k)) → PolyTests e ρ' n (Tests.sigma Te) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ev_exp_exp 1 c h0 h)
  refine ⟨n₀, fun n hn P κ _ _ Te hκ hT => ⟨fun t => (hT t.1).card t.2, fun t => (hT t.1).half t.2, fun i => ?_⟩⟩
  have e1 : ∑ t ∈ univ.filter (fun t => i ∈ (Tests.sigma Te).vars t), P.prob ((Tests.sigma Te).fails t)
      = ∑ k, ∑ t ∈ univ.filter (fun t => i ∈ (Te k).vars t), P.prob ((Te k).fails t) := by
    simp only [sum_filter]
    exact Fintype.sum_sigma _
  rw [e1]
  refine (sum_le_sum fun k _ => (hT k).risk i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine le_trans ?_ (hn₀ n hn)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right hκ (Real.exp_pos _).le

/-- **Existence of the final law**, for large `n`. -/
theorem exists_final (e : ℝ) {ρ : ℝ} (h0 : 0 < ρ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : FinProd) (Te : Tests P), PolyTests e ρ n Te →
    ∃ J, PolyLaw (max e 0 + 1) ρ n P J ∧ Passes J Te := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((ev_exp 16 (max e 0 + 1) h0).and ev_two)
  refine ⟨n₀, fun n hn P Te hT => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  have n1 : 1 ≤ n := by omega
  set s : ℕ := ⌊(n : ℝ) ^ (max e 0)⌋₊ + 1 with hs
  have p1 : (1 : ℝ) ≤ (n : ℝ) ^ (max e 0) := Real.one_le_rpow (by exact_mod_cast n1) (le_max_right _ _)
  have hs1 : (s : ℝ) ≤ (n : ℝ) ^ (max e 0 + 1) := degN_le' (le_max_right _ _) h2
  have hE := Real.exp_pos (-(n : ℝ) ^ ρ)
  obtain ⟨J, R, hJ⟩ := tests_final P Te s (Real.exp (-(n : ℝ) ^ ρ)) hE.le
    (fun t => (Nat.le_floor ((hT.card t).trans (rpow_mono n1 (le_max_left _ _)))).trans (Nat.le_succ _))
    (fun t => (hT.half t).trans_lt (by norm_num)) hT.risk
    (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hE.le) h1)
  exact ⟨J, ⟨s, _, Nat.succ_pos _, hs1, hE.le, le_rfl, R⟩, hJ⟩
where
  degN_le' {F : ℝ} (hF : 0 ≤ F) {n : ℕ} (hn : 2 ≤ n) : ((⌊(n : ℝ) ^ F⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (F + 1) := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ) < n := by linarith
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ F := Real.one_le_rpow (by linarith) hF
    have h3 := Nat.floor_le (Real.rpow_nonneg h0.le F)
    rw [Real.rpow_add h0, Real.rpow_one]
    push_cast
    nlinarith

/-! ## Calculus of final probabilities -/

variable {J : P.Outcome × P.Outcome × Finset P.ι → ℝ} {s : ℕ} {G : ℝ}

lemma finalProb_mono (J0 : ∀ o, 0 ≤ J o) {A B : P.Outcome → Prop} (h : ∀ o, J o ≠ 0 → A o.2.1 → B o.2.1) : finalProb J A ≤ finalProb J B := by
  classical
  refine sum_le_sum fun o _ => ?_
  by_cases c : J o = 0
  · simp [c]
  by_cases a : A o.2.1
  · rw [if_pos a, if_pos (h o c a)]
  · rw [if_neg a]; split_ifs; exacts [J0 o, le_rfl]

lemma finalProb_or (J0 : ∀ o, 0 ≤ J o) (A B : P.Outcome → Prop) : finalProb J (fun ω => A ω ∨ B ω) ≤ finalProb J A + finalProb J B := by
  classical
  unfold finalProb
  rw [← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  have := J0 o
  by_cases a : A o.2.1 <;> by_cases b : B o.2.1 <;> simp [a, b, this]

/-- The union bound. -/
lemma finalProb_exists (J0 : ∀ o, 0 ≤ J o) {κ : Type} [Fintype κ] (A : κ → P.Outcome → Prop) :
    finalProb J (fun ω => ∃ k, A k ω) ≤ ∑ k, finalProb J (A k) := by
  classical
  unfold finalProb
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  have nn : ∀ k ∈ (univ : Finset κ), 0 ≤ if A k o.2.1 then J o else 0 := fun k _ => by split_ifs; exacts [J0 o, le_rfl]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    exact (if_pos hk).symm.le.trans (single_le_sum nn (mem_univ k))
  · exact sum_nonneg nn

/-- An outcome with several properties exists if the failure probabilities add up to less than one. -/
theorem Resampled.exists_outcome (R : Resampled P s G J) (A : P.Outcome → Prop) (h : finalProb J (fun ω => ¬ A ω) < 1) :
    ∃ o, J o ≠ 0 ∧ A o.2.1 := by
  classical
  by_contra c
  push Not at c
  have : finalProb J (fun ω => ¬ A ω) = 1 := by
    unfold finalProb
    rw [← R.total]
    refine sum_congr rfl fun o _ => ?_
    by_cases z : J o = 0
    · simp [z]
    · rw [if_pos (c o z)]
  linarith

open Classical in
/-- The probability of an event on the set of the redrawn variables. -/
def redrawnProb (J : P.Outcome × P.Outcome × Finset P.ι → ℝ) (T : Finset P.ι → Prop) : ℝ := ∑ o, if T o.2.2 then J o else 0

open Classical in
/-- Comparison of the final outcome with the initial one. -/
theorem Resampled.compare (R : Resampled P s G J) (A B : P.Outcome → Prop) (T : Finset P.ι → Prop)
    (h : ∀ o, J o ≠ 0 → A o.2.1 → B o.1 ∨ T o.2.2) :
    finalProb J A ≤ P.prob B + redrawnProb J T := by
  unfold redrawnProb
  have e : P.prob B = ∑ o, if B o.1 then J o else 0 := by
    unfold FinProd.prob
    have e1 : ∀ ω, (if B ω then P.weight ω else 0) = ∑ o, if o.1 = ω then (if B o.1 then J o else 0) else 0 := by
      intro ω
      split_ifs with hB
      · rw [← R.initial]
        exact sum_congr rfl fun o _ => by
          split_ifs with c c'
          · rfl
          · exact absurd (c ▸ hB) c'
          · rfl
      · exact (sum_eq_zero fun o _ => by
          split_ifs with c c'
          · exact absurd (c ▸ c') hB
          · rfl
          · rfl).symm
    rw [sum_congr rfl fun ω _ => e1 ω, sum_comm]
    exact sum_congr rfl fun o _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  rw [e, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  have J0 := R.nonneg o
  by_cases z : J o = 0
  · simp [z]
  by_cases a : A o.2.1
  · rcases h o z a with hb | ht
    · rw [if_pos a, if_pos hb]; split_ifs <;> linarith
    · rw [if_pos a, if_pos ht]; split_ifs <;> linarith
  · rw [if_neg a]; split_ifs <;> linarith

/-- A given variable is redrawn with probability at most `4 G`. -/
lemma Resampled.redrawn (R : Resampled P s G J) (s0 : 0 < s) (i : P.ι) : ∑ o, (if i ∈ o.2.2 then J o else 0) ≤ 4 * G :=
  prob_touched R.nonneg R.total R.touched s0 i

/-- An event reading few variables has almost its initial probability. -/
lemma Resampled.local_event (R : Resampled P s G J) (s0 : 0 < s) (U : Finset P.ι) (A : P.Outcome → Prop) (hA : P.DependsOn A ↑U) :
    finalProb J A ≤ P.prob A + 4 * G * #U := by
  classical
  refine (R.compare A A (fun T => ¬ Disjoint T U) fun o ho a => ?_).trans (add_le_add le_rfl ?_)
  · by_cases d : Disjoint o.2.2 U
    · refine Or.inl ((hA o.2.1 o.1 fun i hi => R.agree o ho i fun c => disjoint_left.1 d c hi) ▸ a)
    · exact Or.inr d
  · unfold redrawnProb
    refine le_trans (le_of_eq (sum_congr rfl fun o _ => ?_)) (prob_touches R.nonneg R.total R.touched s0 U)
    by_cases d : Disjoint o.2.2 U <;> simp [d]

end

end Decomp.Sector
