module

public import ProperPlex.Targets.Incidence
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace ProperPlex
open Finset

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {m ρ : ℕ} {k : Fin m → ℕ} {c : E → Fin m}

def mass (A : E → Finset V) (k : Fin m → ℕ) (p : E → Fin m → ℝ) : ℝ :=
  ∑ c ∈ univ.filter (Partition A k), ∏ e, p e (c e)

theorem sum_colours {R : Type} [CommSemiring R] (p : E → Fin m → R) :
    ∑ c : E → Fin m, ∏ e, p e (c e) = ∏ e, ∑ i, p e i := by
  rw [prod_univ_sum (κ := fun _ => Fin m) (fun _ => univ) p]
  simp

theorem mass_le_one {p : E → Fin m → ℝ} (h : ∀ e i, 0 ≤ p e i)
    (hs : ∀ e, ∑ i, p e i = 1) : mass A k p ≤ 1 := by
  unfold mass
  calc
    _ ≤ ∑ c : E → Fin m, ∏ e, p e (c e) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        prod_nonneg fun _ _ => h _ _
    _ = _ := by rw [sum_colours]; simp [hs]

theorem Partition.fibre_mul (h : Partition A k c) (ht : triples A) (hr : regular A ρ)
    (i : Fin m) : (univ.filter fun e => c e = i).card * ρ = k i * Fintype.card E := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  rw [← mul_assoc, (h i).size ht, mul_left_comm 3, hr.size ht]
  ac_rfl

theorem Partition.fibre_ratio (h : Partition A k c) (ht : triples A) (hr : regular A ρ)
    (hρ : 0 < ρ) (i : Fin m) :
    ((univ.filter fun e => c e = i).card : ℝ) =
      ((k i : ℝ) / ρ) * Fintype.card E := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (ρ : ℝ) ≠ 0)]
  exact_mod_cast h.fibre_mul ht hr i

theorem Partition.uniform_weight (h : Partition A k c) (ht : triples A)
    (hr : regular A ρ) (hρ : 0 < ρ) (hk : ∀ i, 0 < k i) :
    (∏ e, ((k (c e) : ℝ) / ρ)) = Real.exp (-(entropy ρ k) * Fintype.card E) := by
  let q := fun i => (k i : ℝ) / ρ
  have hp (i) : 0 < q i := div_pos (by exact_mod_cast hk i) (by positivity)
  have he : ∑ e, Real.log (q (c e)) = -(entropy ρ k) * Fintype.card E := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := c)
      (fun _ _ => mem_univ _) (fun e => Real.log (q (c e)))]
    simp only [entropy, neg_neg, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have he : (∑ e ∈ univ.filter (fun e => c e = i), Real.log (q (c e))) =
        ∑ _e ∈ univ.filter (fun e => c e = i), Real.log (q i) :=
      sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    rw [he, sum_const, nsmul_eq_mul, h.fibre_ratio ht hr hρ]
    dsimp [q]
    ring
  rw [← he, Real.exp_sum]
  exact prod_congr rfl fun e _ => (Real.exp_log (hp _)).symm

/-- This upper bound has no asymptotic loss and no parity assumption. -/
theorem partition_upper (ht : triples A) (hr : regular A ρ) (hρ : 0 < ρ)
    (hs : ∑ i, k i = ρ) (hk : ∀ i, 0 < k i) :
    (partitionCount A k : ℝ) ≤ Real.exp (entropy ρ k * Fintype.card E) := by
  let p := fun (_ : E) i => (k i : ℝ) / ρ
  have hnorm (e : E) : ∑ i, p e i = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hs, mul_inv_cancel₀ (by positivity : (ρ : ℝ) ≠ 0)]
  have heq : mass A k p =
      (partitionCount A k : ℝ) * Real.exp (-(entropy ρ k) * Fintype.card E) := by
    unfold mass partitionCount
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro c hc
    exact Partition.uniform_weight (mem_filter.mp hc).2 ht hr hρ hk
  have hh : mass A k p ≤ 1 :=
    mass_le_one (fun _ i => (div_nonneg (by positivity) (by positivity))) hnorm
  rwa [heq, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at hh

end

end ProperPlex
