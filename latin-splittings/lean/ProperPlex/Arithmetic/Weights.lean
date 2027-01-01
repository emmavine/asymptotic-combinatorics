module

public import ProperPlex.Targets.Regular
public import ProperPlex.Arithmetic.Pairs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProperPlex
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {ρ q w n : ℕ}

/-- The diagonal subtraction gives the integer weights for both families. -/
def weight (A : E → Finset V) (q : ℕ) (f e : E) : ℤ :=
  ((A f ∩ A e).card : ℤ) - if f = e then (q : ℤ) else 0

theorem weight_symm (A : E → Finset V) (q : ℕ) (f e : E) :
    weight A q f e = weight A q e f := by
  simp [weight, inter_comm, eq_comm]

theorem overlaps (A : E → Finset V) (f : E) (s : Finset E) :
    ∑ e ∈ s, (A f ∩ A e).card =
      ∑ u ∈ A f, (s.filter fun e => u ∈ A e).card := by
  simp_rw [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]

theorem WeightLaw.sum (h : WeightLaw A q w) (f : E) (v : V) :
    starSum A (weight A q f) v = (w : ℤ) := by
  unfold starSum weight
  rw [sum_sub_distrib, ← Nat.cast_sum, overlaps, sum_ite_eq]
  simp only [mem_star]
  have hv := h v f
  unfold codegree at hv
  rw [hv]
  split <;> simp [add_comm]

theorem weight_norm (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (f : E) : ∑ e, |weight A q f e| ≤ 4 * (n : ℤ) := by
  have hc : ∑ e, (A f ∩ A e).card = 3 * ρ := by
    rw [overlaps, sum_const_nat (fun u _ => show
      (univ.filter fun e => u ∈ A e).card = ρ from hr u), ht f]
  calc
    _ ≤ ∑ e, (((A f ∩ A e).card : ℤ) + if f = e then (q : ℤ) else 0) := by
      apply sum_le_sum
      intro e _
      unfold weight
      apply (abs_sub _ _).trans
      split <;> simp
    _ ≤ _ := by
      rw [sum_add_distrib, ← Nat.cast_sum, hc, sum_ite_eq, if_pos (mem_univ f)]
      omega

theorem weight_row_norm (ht : triples A) (hr : regular A ρ)
    (hq : q ≤ n) (hρ : ρ ≤ n) (e : E) : ∑ f, |weight A q f e| ≤ 4 * (n : ℤ) := by
  simpa only [weight_symm A q e] using weight_norm ht hr hq hρ e

section RealSums

noncomputable def psi (A : E → Finset V) (q : ℕ) (δ : E → ℝ) (f : E) : ℝ :=
  ∑ e, (weight A q f e : ℝ) * δ e

theorem psi_expansion (A : E → Finset V) (q : ℕ) (δ : E → ℝ) (f : E) :
    psi A q δ f = cellSum A (starSum A δ) f - (q : ℝ) * δ f := by
  have h (e) : (((A f ∩ A e).card : ℝ) * δ e) =
      ∑ u ∈ A f, if u ∈ A e then δ e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  simp only [psi,weight,Int.cast_sub,Int.cast_natCast,apply_ite Int.cast, Int.cast_zero,
    sub_mul,ite_mul,zero_mul, sum_sub_distrib,sum_ite_eq,mem_univ, ↓reduceIte,h]
  rw [sum_comm]
  simp [cellSum, starSum, star, sum_filter]

theorem WeightLaw.real_sum (h : WeightLaw A q w) (f : E) (v : V) :
    ∑ e ∈ star A v, (weight A q f e : ℝ) = (w : ℝ) := by
  have hv := h.sum f v
  unfold starSum at hv
  exact_mod_cast hv

theorem WeightLaw.psi_letters (h : WeightLaw A q w) (b : V → ℝ) (f : E) :
    psi A q (cellSum A b) f = (w : ℝ) * ∑ v, b v := by
  simp only [psi,cellSum,mul_sum]
  rw [← swap_stars A (fun e v => (weight A q f e : ℝ) * b v)]
  apply sum_congr rfl
  intro v _
  rw [← sum_mul, h.real_sum]

theorem WeightLaw.psi_star (h : WeightLaw A q w) (δ : E → ℝ) (v : V) :
    starSum A (psi A q δ) v = (w : ℝ) * ∑ e, δ e := by
  rw [starSum]
  simp only [psi]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul]
  simp_rw [fun f => weight_symm A q f e]
  rw [h.real_sum]

end RealSums

end ProperPlex
