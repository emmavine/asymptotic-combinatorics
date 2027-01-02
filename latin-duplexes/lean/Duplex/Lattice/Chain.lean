module

public import Duplex.Lattice.Lifts
public import Duplex.Scales.Logarithmic

@[expose] public section

/-!
# Lists of phases far from the earlier words

The phases `φ 0, …, φ (p-1)` have small lifts on the domain, and each of them is far from the words with coefficients `0, 1, -1`
in the earlier ones. All the sums over subsets are then far from each other, so `2 ^ p` is at most a constant times `n`.
If some phase of small quadratic cost is far from all the words, the list can be extended, after a small loss of cells.
-/

namespace Duplex.Lattice
open Finset ProperPlex Duplex.Dense Scales

noncomputable section

variable {n : ℕ} {L : Square n} {C C' : Finset (Cell n)} {hot : Finset (Letter n)} {r δ₀ η Q c : ℝ} {φ : ℕ → Phase n}
  {δ : ℕ → Cell n → ℝ} {p : ℕ}

/-- A word in the phases of index below `p`. -/
def word (φ : ℕ → Phase n) (p : ℕ) (c : ℕ → ℤ) : Phase n := ∑ i ∈ range p, c i • φ i

structure Chain (L : Square n) (C : Finset (Cell n)) (r : ℝ) (φ : ℕ → Phase n) (δ : ℕ → Cell n → ℝ) (p : ℕ) : Prop where
  lift : ∀ j < p, Lift L C r (φ j) (δ j)
  far : ∀ j < p, ∀ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) → ¬ Near (φ j - word φ j c)

/-- Every phase of small quadratic cost, outside the stars of few letters, is close to a word of the list. -/
def Closed (L : Square n) (C : Finset (Cell n)) (φ : ℕ → Phase n) (p : ℕ) (m T : ℝ) : Prop :=
  ∀ A : Finset (Letter n), (#A : ℝ) ≤ m → ∀ θ : Phase n,
    ∑ e ∈ C with Disjoint (latin L e) A, ‖cellSum (latin L) θ e‖ ^ 2 ≤ T →
      ∃ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) ∧ Near (θ - word φ p c)

namespace Chain

theorem empty : Chain L C r φ δ 0 := ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem mono (h : Chain L C r φ δ p) (hC : C' ⊆ C) : Chain L C' r φ δ p :=
  ⟨fun j hj => (h.lift j hj).mono hC le_rfl, h.far⟩

theorem shorten (h : Chain L C r φ δ p) {p' : ℕ} (hp : p' ≤ p) : Chain L C r φ δ p' :=
  ⟨fun j hj => h.lift j (hj.trans_le hp), fun j hj => h.far j (hj.trans_le hp)⟩

/-- The sums over two subsets are far from each other. -/
theorem far_words (h : Chain L C r φ δ p) {A B : Finset ℕ} (hA : A ⊆ range p) (hB : B ⊆ range p) (hne : A ≠ B) :
    ¬ Near (∑ i ∈ A, φ i - ∑ i ∈ B, φ i) := by
  let a (i : ℕ) : ℤ := (if i ∈ A then 1 else 0) - if i ∈ B then 1 else 0
  have hS : (symmDiff A B).Nonempty := by rwa [nonempty_iff_ne_empty, ← bot_eq_empty, ne_eq, symmDiff_eq_bot]
  let j := (symmDiff A B).max' hS
  have hj : j ∈ symmDiff A B := max'_mem _ _
  have hjp : j < p := by
    rcases mem_symmDiff.mp hj with h1 | h1
    · exact mem_range.mp (hA h1.1)
    · exact mem_range.mp (hB h1.1)
  have h0 : ∀ i, j < i → a i = 0 := fun i hi => by
    have h1 : i ∉ symmDiff A B := fun hm => absurd (le_max' _ _ hm) (not_le.mpr hi)
    rw [mem_symmDiff, not_or, not_and_not_right, not_and_not_right] at h1
    by_cases h2 : i ∈ A
    · simp [a, h2, h1.1 h2]
    · have h3 : i ∉ B := fun h3 => h2 (h1.2 h3)
      simp [a, h2, h3]
  have h1 {S : Finset ℕ} (hS : S ⊆ range p) : ∑ i ∈ S, φ i = ∑ i ∈ range p, (if i ∈ S then (1 : ℤ) else 0) • φ i := by
    simp only [ite_smul, one_smul, zero_smul, sum_ite_mem]
    rw [inter_eq_right.mpr hS]
  have h2 : ∑ i ∈ A, φ i - ∑ i ∈ B, φ i = a j • φ j + word φ j a := by
    rw [h1 hA, h1 hB, ← sum_sub_distrib, word, add_comm, ← sum_range_succ]
    simp only [← sub_smul]
    refine (sum_subset (range_subset_range.mpr hjp) fun i _ hi => ?_).symm
    have h3 : a i = 0 := h0 i (by simpa using hi)
    change a i • φ i = 0
    rw [h3, zero_smul]
  have hb : ∀ i, |a i| ≤ 1 := fun i => by
    simp only [a]
    split_ifs <;> simp
  have h3 : word φ j (-a) = - word φ j a := by simp [word]
  rw [h2]
  rcases mem_symmDiff.mp hj with h4 | h4
  · have h5 : a j = 1 := by simp [a, h4.1, h4.2]
    have h6 := h.far j hjp (-a) fun i => by rw [Pi.neg_apply, abs_neg]; exact hb i
    rwa [h3, sub_neg_eq_add, ← one_smul ℤ (φ j), ← h5] at h6
  · have h5 : a j = -1 := by simp [a, h4.1, h4.2]
    intro hn
    refine h.far j hjp a hb ?_
    convert hn.neg using 1
    rw [h5, neg_smul, one_smul]
    abel

/-- **The number of phases**, in exponential form. -/
theorem two_pow_le (h : Chain L C r φ δ p) (hh : Hot L hot C δ₀) (hr : 0 ≤ r) (hp : p * r ≤ δ₀) {J : ℕ} (hJ : 0 < J)
    (hδ : (10 ^ 13 * J * δ₀) ^ J * n ≤ 1) : (2 : ℝ) ^ p ≤ 8 * 12 ^ J * n := by
  have h1 := hh.card_le_family (fun A : (range p).powerset => ∑ i ∈ A.1, φ i) (fun A => ?_)
    (fun A B hne => h.far_words (mem_powerset.mp A.2) (mem_powerset.mp B.2) fun he => hne (Subtype.ext he)) hJ hδ
  · rw [Fintype.card_coe, card_powerset, card_range] at h1
    exact_mod_cast h1
  have hA := mem_powerset.mp A.2
  have h2 : IsLift L C (∑ i ∈ A.1, φ i) (∑ i ∈ A.1, δ i) :=
    IsLift.sum A.1 fun i hi => .of_lift (h.lift i (mem_range.mp (hA hi)))
  refine h2.cost_le.trans ((norm₁_le_card (M := p * r) (by positivity) fun e he => ?_).trans ?_)
  · rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i hi => (h.lift i (mem_range.mp (hA hi))).le e he).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hr
    exact_mod_cast (card_le_card hA).trans_eq (card_range p)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hp (by positivity)

/-- **The list has less than `4 log n` phases.** -/
theorem length_lt (h : Chain L C r φ δ p) (hL : Large η Q n) (hη : η ≤ 1) (hh : Hot L hot C (n ^ᵣ (-c))) (hr : 0 ≤ r)
    (hr' : r ≤ n ^ᵣ (-c - 2 * η)) {J : ℕ} (hQ : 10 ^ 13 * (J : ℝ) ≤ Q) (hQ' : 8 * 12 ^ J ≤ Q) (hJ : 1 ≤ J * (c - η)) :
    (p : ℝ) < 4 * Real.log n := by
  by_contra! hp
  have h0 := hL.log_pos
  have hJ0 : 0 < J := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hJ; norm_num at hJ
  let p' := ⌈4 * Real.log n⌉₊
  have h1 : p' ≤ p := Nat.ceil_le.mpr hp
  have h2 : (p' : ℝ) < 4 * Real.log n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 : (4 : ℝ) ≤ Q := by
    have : (1 : ℝ) ≤ 12 ^ J := one_le_pow₀ (by norm_num)
    linarith
  have h5 : (p' : ℝ) * r ≤ n ^ᵣ (-c) := by
    have h6 : (p' : ℝ) ≤ n ^ᵣ (2 * η) := by
      have h7 := hL.absorb (a := η) (b := 2 * η) h4 (by linarith)
      linarith [hL.log]
    exact hL.le_mul h6 hr' hr (by linarith)
  have h6 := (h.shorten h1).two_pow_le hh hr h5 hJ0 (steps_ok hL hQ hJ)
  exact absurd (hL.length_lt hη (by positivity) hQ' h6) (not_lt.mpr (Nat.le_ceil _))

/-- **Extension of the list.** If the list is not closed, a phase can be added, on the domain which loses the stars of a set `A`
of few letters, and few other cells. -/
theorem exists_extension (h : Chain L C r φ δ p) (hr : 0 < r) {m T : ℝ} (hc : ¬ Closed L C φ p m T) :
    ∃ (A : Finset (Letter n)) (θ : Phase n) (z : Cell n → ℝ), (#A : ℝ) ≤ m ∧
      Chain L {e ∈ C | Disjoint (latin L e) A ∧ ‖cellSum (latin L) θ e‖ ≤ r} r (Function.update φ p θ)
        (Function.update δ p z) (p + 1) ∧
      (#{e ∈ C | Disjoint (latin L e) A ∧ ¬ ‖cellSum (latin L) θ e‖ ≤ r} : ℝ) * r ^ 2 ≤ T := by
  simp only [Closed, not_forall, not_exists, not_and] at hc
  obtain ⟨A, hA, θ, hT, hf⟩ := hc
  have hw (j : ℕ) (hj : j ≤ p) (c : ℕ → ℤ) : word (Function.update φ p θ) j c = word φ j c :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (by have := mem_range.mp hi; omega)]
  refine ⟨A, θ, fun e => rep (cellSum (latin L) θ e), hA, ⟨fun j hj => ?_, fun j hj c hc => ?_⟩, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
    · rw [Function.update_of_ne h1.ne, Function.update_of_ne h1.ne]
      exact (h.lift j h1).mono (filter_subset _ _) le_rfl
    · rw [Function.update_self, Function.update_self]
      exact Lift.principal fun e he => (mem_filter.mp he).2.2
  · rw [hw j (Nat.lt_succ_iff.mp hj)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
    · rw [Function.update_of_ne h1.ne]
      exact h.far j h1 c hc
    · rw [Function.update_self]
      exact hf c hc
  · refine le_trans ?_ hT
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => sq_nonneg _)
    · exact pow_le_pow_left₀ hr.le (not_le.mp (mem_filter.mp he).2.2).le 2
    · exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩

end Chain

end

end Duplex.Lattice
