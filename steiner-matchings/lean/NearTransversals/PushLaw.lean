module

public import NearTransversals.MixedAverage
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Marginalizing the labels inside independent rows. -/

namespace NearTransversals.Reveal

open Finset Real
open scoped BigOperators Classical

noncomputable section

variable {Ω L I : Type*} [Fintype L] [DecidableEq L]

def push {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (s : Ω → Finset L) (S : Finset L) :=
  ∑ x, if s x = S then p x else 0

variable [Fintype Ω] {p : Ω → ℝ} {s : Ω → Finset L} {n k : ℕ} {R : ℝ}

theorem push_sum (p : Ω → ℝ) (s : Ω → Finset L) (f : Finset L → ℝ) :
    ∑ S, push p s S * f S = ∑ x, p x * f (s x) := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem push_total (p : Ω → ℝ) (s : Ω → Finset L) : ∑ S, push p s S = ∑ x, p x := by
  simpa only [mul_one] using push_sum p s (fun _ => 1)

theorem push_law
    (hn : ∀ x, 0 ≤ p x) (hs : ∀ x, p x ≠ 0 → Shape k (s x)) (ht : ∑ x, p x ≤ 6)
    (ha : ∀ a, ∑ x, p x * flag (a ∈ s x) ≤ 18/n)
    (hb : ∀ a b, a ≠ b → ∑ x, p x * flag (a ∈ s x ∧ b ∈ s x) ≤ 36/(n:ℝ)^2)
    (hp : ∑ x, p x * flag ((s x).card = 2) ≤ 1/R)
    (hr : ∑ x, p x * flag (Repeated k (s x)) ≤ 6/n)
    (hd : ∀ a, ∑ x, p x * flag (Repeated k (s x)) * flag (a ∈ s x) ≤ 6/(n:ℝ)^2) :
    Law n R k (push p s) where
  nonneg S := sum_nonneg fun x _ => by split <;> simp [hn]
  shape S hS := by
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hS
    split at hx
    · subst S; exact hs x hx
    · contradiction
  total := (push_total p s).le.trans ht
  marginal a := (push_sum p s (fun S => flag (a ∈ S))).le.trans (ha a)
  two a b h := (push_sum p s (fun S => flag (a ∈ S ∧ b ∈ S))).le.trans (hb a b h)
  pairMass := (push_sum p s (fun S => flag (S.card = 2))).le.trans hp
  repeated := (push_sum p s (fun S => flag (Repeated k S))).le.trans hr
  repeatedAt a := by
    simp only [mul_assoc, push_sum]
    simpa only [mul_assoc] using hd a

variable [Fintype I] [DecidableEq I] {Ω' : I → Type*} [∀ i, Fintype (Ω' i)]

theorem prod_push (p : ∀ i, Ω' i → ℝ) (s : ∀ i, Ω' i → Finset L)
    (f : (I → Finset L) → ℝ) :
    ∑ A, mass (fun i => push (p i) (s i)) A * f A =
      ∑ x : ∀ i, Ω' i, (∏ i, p i (x i)) * f (fun i => s i (x i)) := by
  simp only [mass, push, Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun i => s i (x i))]
  · simp
  · intro A _ hA
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hA
    rw [prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi)), zero_mul]
  · simp

theorem mixed_rows {β : ℝ} {D : L → ℝ} {K : I → ℕ}
    (p : ∀ i, Ω' i → ℝ) (s : ∀ i, Ω' i → Finset L)
    (h : ∀ i, Law n R (K i) (push (p i) (s i))) (b : Budget n (Fintype.card I) β R D) :
    ∑ x : ∀ i, Ω' i, (∏ i, p i (x i)) * chargeProduct β D K (fun i => s i (x i)) ≤
      (2^20:ℝ)^Fintype.card I * β^(∑ i, width (K i)) / exp (log R/6)^(∑ i, active (K i)) := by
  rw [← prod_push p s (chargeProduct β D K)]
  exact mixed_average h b

end

end NearTransversals.Reveal
