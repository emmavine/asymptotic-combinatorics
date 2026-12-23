module

public import Ruskey.Statement
public import ArcMarginals.Applications.Counting.Graphs

/-!
# Necessity of the parity conditions, and Hamiltonian paths from circuits with one more vertex
-/

@[expose] public section

namespace Ruskey

open Finset SimpleGraph Realization

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ## Necessity -/

lemma alternating_sum {χ : V → ℝ} (hG : ∀ x y, G.Adj x y → χ y = -χ x) {x y : V} (p : G.Walk x y) :
    ((p.support.map χ).sum = 0 ∧ χ y = -χ x) ∨ ((p.support.map χ).sum = χ x ∧ χ y = χ x) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h1 := hG _ _ h
    rw [Walk.support_cons, List.map_cons, List.sum_cons]
    rcases ih with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · right; rw [h2, h3, h1]; constructor <;> ring
    · left; rw [h2, h3, h1]; constructor <;> ring

lemma sum_of_count_one {l : List V} (hl : ∀ v, l.count v = 1) (χ : V → ℝ) : (l.map χ).sum = ∑ v, χ v := by
  have hnd : l.Nodup := List.nodup_iff_count_le_one.2 fun v => (hl v).le
  have h1 : l.toFinset = univ := eq_univ_of_forall fun v =>
    List.mem_toFinset.2 (List.count_pos_iff.1 (by rw [hl v]; exact one_pos))
  rw [← h1, List.sum_toFinset χ hnd]

lemma abs_sum_le_of_path {χ : V → ℝ} (hχ : ∀ x, χ x = 1 ∨ χ x = -1) (hG : ∀ x y, G.Adj x y → χ y = -χ x)
    (h : HasHamiltonianPath G) : |∑ v, χ v| ≤ 1 := by
  obtain ⟨x, y, p, hp⟩ := h
  have h1 := sum_of_count_one (l := p.support) (fun v => by convert hp v) χ
  rw [← h1]
  rcases alternating_sum hG p with ⟨h2, -⟩ | ⟨h2, -⟩
  · rw [h2]; simp
  · rw [h2]; rcases hχ x with h | h <;> rw [h] <;> simp

lemma sum_eq_zero_of_cycle {χ : V → ℝ} (hχ : ∀ x, χ x = 1 ∨ χ x = -1) (hG : ∀ x y, G.Adj x y → χ y = -χ x)
    {x : V} (p : G.Walk x x) (hp : p.IsHamiltonianCycle) : ∑ v, χ v = 0 := by
  have h0 := (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2
  have h1 := sum_of_count_one (l := p.support.tail) (fun v => by convert h0 v) χ
  rw [← h1]
  have h2 : (p.support.map χ).sum = χ x + (p.support.tail.map χ).sum := by
    conv_lhs => rw [← Walk.cons_tail_support]
    rw [List.map_cons, List.sum_cons]
  rcases alternating_sum hG p with ⟨-, h3⟩ | ⟨h3, -⟩
  · rcases hχ x with h | h <;> rw [h] at h3 <;> norm_num at h3
  · linarith

lemma path_of_cycle {x : V} (p : G.Walk x x) (hp : p.IsHamiltonianCycle) : HasHamiltonianPath G :=
  ⟨_, _, p.tail, by convert hp.isHamiltonian_tail⟩

/-! ## From a circuit on `Option V` to a path in `V` -/

lemma walk_of_perm {σ : Equiv.Perm (Option V)} (hG : ∀ x y, σ (some x) = some y → G.Adj x y) (k : ℕ) :
    ∀ u : V, (∀ i ≤ k, (σ ^ i) (some u) ≠ none) → ∃ (v : V) (p : G.Walk u v),
      p.support.map some = (List.range (k + 1)).map fun i => (σ ^ i) (some u) := by
  induction k with
  | zero => exact fun u _ => ⟨u, Walk.nil, by simp⟩
  | succ k ih =>
    intro u hu
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hu 1 (by omega))
    rw [pow_one] at hw
    have hs : ∀ i, (σ ^ (i + 1)) (some u) = (σ ^ i) (some w) := fun i => by
      rw [pow_succ, Equiv.Perm.mul_apply, hw]
    obtain ⟨v, p, hp⟩ := ih w fun i hi => by rw [← hs]; exact hu (i + 1) (by omega)
    refine ⟨v, Walk.cons (hG u w hw) p, ?_⟩
    rw [Walk.support_cons, List.map_cons, hp, List.range_succ_eq_map (n := k + 1), List.map_cons, List.map_map]
    simp only [pow_zero, Equiv.Perm.one_apply]
    congr 1
    exact List.map_congr_left fun i _ => (hs i).symm

lemma path_of_circuit (hV : 2 ≤ Fintype.card V) {σ : Equiv.Perm (Option V)} (hσ : IsCircuit σ)
    (hG : ∀ x y, σ (some x) = some y → G.Adj x y) : HasHamiltonianPath G := by
  have h3 : 3 ≤ Fintype.card (Option V) := by rw [Fintype.card_option]; omega
  have hN : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (Applications.Counting.circuit_apply_ne hσ h3 none)
  have hs : ∀ i, (σ ^ i) (some u) = (σ ^ (i + 1)) none := fun i => by
    rw [pow_succ, Equiv.Perm.mul_apply, hu]
  obtain ⟨v, p, hp⟩ := walk_of_perm hG (Fintype.card V - 1) u fun i hi hc => by
    rw [hs, Applications.Counting.circuit_pow_apply_eq hσ h3, hN] at hc
    have := Nat.le_of_dvd (by omega) hc
    omega
  rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega] at hp
  refine ⟨u, v, p, ?_⟩
  have hnd : p.support.Nodup := by
    refine List.Nodup.of_map some ?_
    rw [hp]
    refine (List.nodup_map_iff_inj_on List.nodup_range).2 fun i hi j hj e => ?_
    rw [List.mem_range] at hi hj
    exact (Applications.Counting.circuit_pow_inj hσ h3 _ e).eq_of_lt_of_lt (by omega) (by omega)
  intro a
  have hmem : a ∈ p.support := by
    obtain ⟨i, hi, hia⟩ := (hσ (some u) (some a)).exists_pow_eq'
    rw [Applications.Counting.circuit_orderOf hσ h3, hN] at hi
    have hiN : i ≠ Fintype.card V := by
      rintro rfl
      rw [hs, ← hN, (Applications.Counting.circuit_pow_apply_eq hσ h3 none _).2 dvd_rfl] at hia
      exact Option.some_ne_none a hia.symm
    have : some a ∈ p.support.map some := by
      rw [hp]
      exact List.mem_map.2 ⟨i, List.mem_range.2 (by omega), hia⟩
    simpa using this
  convert List.count_eq_one_of_mem hnd hmem

end Ruskey
