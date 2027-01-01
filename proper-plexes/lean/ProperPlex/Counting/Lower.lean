module

public import ProperPlex.Counting.Upper
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProperPlex
open Finset

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {A : E → Finset V} {m ρ : ℕ} {k : Fin m → ℕ} {η : ℝ}

/-- The two quantitative inputs needed from the choice of cell probabilities
and the central probability estimate. They do not refer to the number of partitions. -/
def ProductWitness (A : E → Finset V) (ρ : ℕ) (k : Fin m → ℕ) (η : ℝ) : Prop :=
  ∃ (p : E → Fin m → ℝ) (d : E → ℝ),
    (∀ e i, 0 ≤ p e i) ∧ (∀ e, ∑ i, p e i = 1) ∧
    (∀ e i, p e i ≤ ((k i : ℝ) / ρ) * Real.exp (d e)) ∧
    (∑ e, d e) ≤ η * Fintype.card E ∧
    Real.exp (-η * Fintype.card E) ≤ mass A k p

theorem Partition.weight_le {c : E → Fin m} (h : Partition A k c) (ht : triples A)
    (hr : regular A ρ) (hρ : 0 < ρ) (hk : ∀ i, 0 < k i)
    {p : E → Fin m → ℝ} {d : E → ℝ} (hp : ∀ e i, 0 ≤ p e i)
    (he : ∀ e i, p e i ≤ ((k i : ℝ) / ρ) * Real.exp (d e))
    (hd : ∑ e, d e ≤ η * Fintype.card E) :
    (∏ e, p e (c e)) ≤ Real.exp ((η - entropy ρ k) * Fintype.card E) := by
  calc
    _ ≤ ∏ e, ((k (c e) : ℝ) / ρ) * Real.exp (d e) :=
      prod_le_prod₀ (fun _ _ => hp _ _) (fun _ _ => he _ _)
    _ = Real.exp (-(entropy ρ k) * Fintype.card E + ∑ e, d e) := by
      rw [prod_mul_distrib, h.uniform_weight ht hr hρ hk, ← Real.exp_sum, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem ProductWitness.lower (h : ProductWitness A ρ k η) (ht : triples A)
    (hr : regular A ρ) (hρ : 0 < ρ) (hk : ∀ i, 0 < k i) :
    Real.exp ((entropy ρ k - 2*η) * Fintype.card E) ≤ (partitionCount A k : ℝ) := by
  obtain ⟨p,d,hp,_,he,hd,hm⟩ := h
  have hc : mass A k p ≤
      (partitionCount A k : ℝ) * Real.exp ((η - entropy ρ k) * Fintype.card E) := by
    unfold mass partitionCount
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro c hc
    exact Partition.weight_le (mem_filter.mp hc).2 ht hr hρ hk hp he hd
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((η - entropy ρ k) * Fintype.card E))).mp
  rw [← Real.exp_add]
  convert hm.trans hc using 2
  ring

theorem partition_exists_of_pos (hc : 0 < partitionCount A k) : ∃ c, Partition A k c := by
  obtain ⟨c,hc⟩ := card_pos.mp hc
  exact ⟨c,(mem_filter.mp hc).2⟩

theorem ProductWitness.conclusion {ε : ℝ} (h : ProductWitness A ρ k (ε / 2))
    (hε : 0 < ε) (ht : triples A) (hr : regular A ρ) (hρ : 0 < ρ)
    (hs : ∑ i, k i = ρ) (hk : ∀ i, 0 < k i) : PartConclusion A ε ρ k := by
  have hl := h.lower ht hr hρ hk
  rw [show 2 * (ε/2) = ε by ring] at hl
  have hc : (0 : ℝ) < partitionCount A k := (Real.exp_pos _).trans_le hl
  refine ⟨partition_exists_of_pos (by exact_mod_cast hc),hl,?_⟩
  apply (partition_upper ht hr hρ hs hk).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hε.le) (by positivity))

theorem PartSizes.positive {α : ℝ} {ok : ℕ → Prop} (h : PartSizes α ρ ok k)
    (ha : 0 < α) (hρ : 0 < ρ) (i : Fin m) : 0 < k i := by
  have hh : (0 : ℝ) < k i := (mul_pos ha (by positivity : 0 < (ρ : ℝ))).trans_le (h.2.1 i).1
  exact_mod_cast hh

end

end ProperPlex
