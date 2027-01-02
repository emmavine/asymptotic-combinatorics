module

public import NearTransversals.MomentBounds
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Products of affine factors in the moment variable

Three bounds are used: one with arbitrary coefficients, one with
forced factors of X-1, and one for the error at the value X=1.
-/

namespace NearTransversals.Moments

open Polynomial Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι] {n N : ℕ} {β : ℝ} {s : Finset ι}

def affine (a b : ℂ) : ℂ[X] := C b * (X-1) + C a

def expansion (s : Finset ι) (a b : ι → ℂ) (f : ℕ → ℂ) : ℂ :=
  ∑ t ∈ s.powerset, (∏ i ∈ t, b i) * (∏ i ∈ s \ t, a i) * f t.card

theorem affine_average (n : ℕ) (s : Finset ι) (a b : ι → ℂ) :
    average n (∏ i ∈ s, affine (a i) (b i)) = expansion s a b (centered n) := by
  simp only [affine, Finset.prod_add, map_sum, expansion]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib, prod_const, ← map_prod, ← map_prod, mul_right_comm,
    ← map_mul, average_scalar]
  rfl

theorem expansion_bound (a b : ι → ℂ) (f : ℕ → ℂ) {M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r)
    (hf : ∀ t ⊆ s, (∀ i ∈ s \ t, a i ≠ 0) → ‖f t.card‖ ≤ M * r^t.card) :
    ‖expansion s a b f‖ ≤ M * ∏ i ∈ s, (r * ‖b i‖ + ‖a i‖) := by
  rw [expansion, Finset.prod_add, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [norm_mul, norm_mul, norm_prod, norm_prod, prod_mul_distrib, prod_const]
  by_cases hh : ∀ i ∈ s \ t, a i ≠ 0
  · exact (mul_le_mul_of_nonneg_left (hf t (mem_powerset.mp ht) hh)
      (by positivity)).trans_eq (by ring)
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  rw [prod_eq_zero hi (show ‖a i‖ = 0 by rw [he, norm_zero]), mul_zero, zero_mul, mul_zero,
    mul_zero]

theorem affine_geometric (h : SmallScale n N β) (hs : s.card ≤ 3*N) (a b : ι → ℂ) :
    ‖average n (∏ i ∈ s, affine (a i) (b i))‖ ≤ ∏ i ∈ s, (5*β * ‖b i‖ + ‖a i‖) := by
  have hp := h.pos
  rw [affine_average]
  simpa only [one_mul] using expansion_bound (s := s) a b (centered n) zero_le_one
    (by positivity : 0 ≤ 5*β) (fun _ ht _ => by
      rw [one_mul]; exact geometric h ((card_le_card ht).trans hs))

theorem affine_forced (h : SmallScale n N β) (hs : s.card ≤ 3*N) (a b : ι → ℂ)
    {u : Finset ι} (hu : u ⊆ s) (hz : ∀ i ∈ u, a i = 0) :
    ‖average n (∏ i ∈ s, affine (a i) (b i))‖ ≤
      (24*β^2)^upHalf u.card * ∏ i ∈ s, (‖b i‖ + ‖a i‖) := by
  rw [affine_average]
  have hh (t : Finset ι) (ht : t ⊆ s) (hn : ∀ i ∈ s \ t, a i ≠ 0) :
      ‖centered n t.card‖ ≤ (24*β^2)^upHalf u.card * 1^t.card := by
    have hu' : u ⊆ t := fun i hi => by
      by_contra he
      exact hn i (mem_sdiff.mpr ⟨hu hi, he⟩) (hz i hi)
    rw [one_pow, mul_one]
    refine (bound h ((card_le_card ht).trans hs)).trans ?_
    have hc := card_le_card hu'
    exact pow_le_pow_of_le_one (by positivity) h.pay (by unfold upHalf; omega)
  simpa only [one_mul] using expansion_bound a b (centered n) (by positivity) zero_le_one hh

theorem affine_error (h : SmallScale n N β) (hs : s.card ≤ 3*N) (a b : ι → ℂ) :
    ‖average n (∏ i ∈ s, affine (a i) (b i)) - ∏ i ∈ s, a i‖ ≤
      24*β^2 * ∏ i ∈ s, (‖b i‖ + ‖a i‖) := by
  let f (i : ℕ) := centered n i - if i = 0 then 1 else 0
  have he : expansion s a b f = expansion s a b (centered n) - ∏ i ∈ s, a i := by
    simp only [expansion, f, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      card_eq_zero, sum_ite_eq']
    simp
  rw [affine_average, ← he]
  have hh (t : Finset ι) (ht : t ⊆ s) (_ : ∀ i ∈ s \ t, a i ≠ 0) :
      ‖f t.card‖ ≤ 24*β^2 * 1^t.card := by
    rw [one_pow, mul_one]
    by_cases hz : t.card = 0
    · simp [f, hz]; positivity
    simpa [f, hz] using positive_degree h ((card_le_card ht).trans hs) (Nat.pos_of_ne_zero hz)
  simpa only [one_mul] using expansion_bound a b f (by positivity) zero_le_one hh

end

end NearTransversals.Moments
