module

public import Splitting.Crossing.Quadrangle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Charged cuts carry all the net crossing of a light star -/

namespace Splitting.Crossing
open Finset ProperPlex.LatinParity

variable {n : ℕ} [NeZero n] {E : Type} [Fintype E]

namespace Labels

variable (d : Labels E n) {a b c : Fin 3} {R K : ℕ}

/-- Cuts crossed by at least n / R cells in the position of type a. -/
def charged (R : ℕ) (a : Fin 3) : Finset (ZMod n) :=
  univ.filter fun s => n ≤ R * d.load a s

theorem not_charged {s : ZMod n} (h : s ∉ d.charged R a) : R * d.load a s < n := by
  simpa [charged] using h

theorem charged_card (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ)) (R : ℕ) (a : Fin 3) :
    (d.charged R a).card ≤ R * K := by
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos n)
  calc
    _ = ∑ _s ∈ d.charged R a, n := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ s ∈ d.charged R a, R * d.load a s :=
      sum_le_sum fun s hs => (mem_filter.mp hs).2
    _ ≤ ∑ s, R * d.load a s :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ R * (n * K) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (d.load_total hK a)
    _ = _ := by ring

/-- The part of the jump of e that crosses charged cuts in the position of type a. -/
def part (R : ℕ) (a : Fin 3) (e : E) : ℤ := ∑ s ∈ d.charged R a, d.at_ a e s

/-- The part that crosses, in the star of type c, a charged cut in one of the positions. -/
def joint (R : ℕ) (a b c : Fin 3) (e : E) : ℤ :=
  ∑ s, if s ∈ d.charged R a ∨ 1 - s - d.ψ c (d.p c e) ∈ d.charged R b then d.at_ a e s else 0

/-- The part that crosses charged cuts in both positions. -/
def both (R : ℕ) (a b c : Fin 3) (e : E) : ℤ :=
  ∑ s, if s ∈ d.charged R a ∧ 1 - s - d.ψ c (d.p c e) ∈ d.charged R b then d.at_ a e s else 0

theorem part_align (h : Triple c a b) (e : E) :
    d.part R b e =
      ∑ s, if 1 - s - d.ψ c (d.p c e) ∈ d.charged R b then d.at_ a e s else 0 := by
  unfold part
  rw [← filter_mem_eq_of_subset (subset_univ (d.charged R b)), sum_filter,
    ← Equiv.sum_comp (Equiv.subLeft (1 - d.ψ c (d.p c e)))]
  refine sum_congr rfl fun s _ => ?_
  have he : Equiv.subLeft (1 - d.ψ c (d.p c e)) s = 1 - s - d.ψ c (d.p c e) := by
    simp only [Equiv.subLeft_apply]
    ring
  rw [he, d.align h]
  simp only [mem_filter, mem_univ, true_and]

theorem joint_eq (h : Triple c a b) (e : E) :
    d.joint R a b c e = d.part R a e + d.part R b e - d.both R a b c e := by
  rw [d.part_align h]
  unfold joint part both
  rw [← filter_mem_eq_of_subset (subset_univ (d.charged R a)), sum_filter, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h₁ : s ∈ d.charged R a <;>
    by_cases h₂ : 1 - s - d.ψ c (d.p c e) ∈ d.charged R b <;> simp [h₁, h₂]

/-- In a light star the parts that cross charged cuts add up to the full star sum. -/
theorem joint_star (h : Triple c a b) {μ T : ℕ}
    (hK : (∑ e, |d.j e|) ≤ (n * K : ℕ))
    (hμ : ∀ t, (univ.filter fun x => d.ψ c x = t).card ≤ μ) (x : Fin n)
    (hT : (univ.filter fun e => d.j e ≠ 0 ∧ d.p c e = x).card ≤ T)
    (hR : 8 ≤ R) (hTn : 8 * T ≤ n) (hKn : 32 * K ≤ n) (hμn : 8 * (μ * K) ≤ n) :
    ∑ e ∈ line d.p c x, d.joint R a b c e = d.J := by
  unfold joint
  rw [sum_comm, ← d.sum_net c a x]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun e he => by rw [mem_line.mp he]]
  by_cases hs : s ∈ d.charged R a ∨ 1 - s - d.ψ c x ∈ d.charged R b
  · simp only [hs, if_true]
    rfl
  · simp only [hs, if_false, sum_const_zero]
    rw [not_or] at hs
    exact (d.net_zero h hK hμ x s hT (d.not_charged hs.1) (d.not_charged hs.2)
      hR hTn hKn hμn).symm

/-- Parts never exceed the jump and have its sign. -/
theorem part_nonneg {e : E} (he : 0 ≤ d.j e) : 0 ≤ d.part R a e :=
  sum_nonneg fun s _ => cr_nonneg he _ s

theorem part_nonpos {e : E} (he : d.j e ≤ 0) : d.part R a e ≤ 0 :=
  sum_nonpos fun s _ => cr_nonpos he _ s

theorem part_abs (e : E) : |d.part R a e| ≤ |d.j e| := by
  rw [← sum_abs_cr (d.ψ a (d.p a e)) (d.j e)]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)

theorem both_part (h : Triple c a b) (e : E) :
    |d.both R a b c e| ≤ |d.part R a e| ∧ |d.both R a b c e| ≤ |d.part R b e| := by
  have key (P Q : ZMod n → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ s, P s → Q s) :
      |∑ s, if P s then d.at_ a e s else 0| ≤ |∑ s, if Q s then d.at_ a e s else 0| := by
    rcases le_total 0 (d.j e) with hj | hj
    · have hp (s) : 0 ≤ d.at_ a e s := cr_nonneg hj _ s
      rw [abs_of_nonneg (sum_nonneg fun s _ => by split_ifs <;> simp [hp]),
        abs_of_nonneg (sum_nonneg fun s _ => by split_ifs <;> simp [hp])]
      refine sum_le_sum fun s _ => ?_
      by_cases h₁ : P s
      · simp [h₁, hPQ s h₁]
      · simp only [h₁, if_false]
        split_ifs <;> simp [hp]
    · have hp (s) : d.at_ a e s ≤ 0 := cr_nonpos hj _ s
      rw [abs_of_nonpos (sum_nonpos fun s _ => by split_ifs <;> simp [hp]),
        abs_of_nonpos (sum_nonpos fun s _ => by split_ifs <;> simp [hp]), neg_le_neg_iff]
      refine sum_le_sum fun s _ => ?_
      by_cases h₁ : P s
      · simp [h₁, hPQ s h₁]
      · simp only [h₁, if_false]
        split_ifs <;> simp [hp]
  constructor
  · have := key _ (fun s => s ∈ d.charged R a) (fun s (hs : s ∈ d.charged R a ∧
      1 - s - d.ψ c (d.p c e) ∈ d.charged R b) => hs.1)
    simpa only [both, part, ← sum_filter, filter_mem_eq_of_subset (subset_univ _)] using this
  · rw [d.part_align h]
    exact key _ _ (fun s (hs : s ∈ d.charged R a ∧
      1 - s - d.ψ c (d.p c e) ∈ d.charged R b) => hs.2)

end Labels

end Splitting.Crossing
