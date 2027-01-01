module

public import PlexMaximum.Rare.Weighted.Averages

@[expose] public section

/-! Reindex a row by the owners of its columns and symbols. Charge the three coincidences separately. -/

namespace PlexMaximum.Rare.Weighted

open Finset
open scoped Classical

noncomputable section

variable {m : ℕ} {w : Weight m} {S : Finset (Matching m)}

variable {p : Matching m}

/-- Count all coincidences, including their overlap. -/
def surcharge (i j k : Fin m) : ℝ :=
  (if j = i then 1 else 0) + (if k = i then 1 else 0) + (if j = k then 1 else 0)

theorem reindex (p : Matching m) (F : Pair m → ℝ) :
    (∑ z, F z) = ∑ j, ∑ k, F (p.1 j,p.2 k) := by
  have he := (Equiv.prodCongr p.1 p.2).sum_comp F
  rw [Fintype.sum_prod_type] at he
  exact he.symm

theorem pool_owners (w : Weight m) (q : Priorities m) (p : Matching m) (i : Fin m) :
    pool w q p i = ∑ j, ∑ k,
      gate (q j) (q i) * (gate (q k) (q i) * w i (p.1 j) (p.2 k)) := by
  rw [pool,available,sum_filter,reindex p]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Equiv.symm_apply_apply,gate]
  by_cases hj : q j ≤ q i <;> by_cases hk : q k ≤ q i <;> simp [hj,hk]

theorem owner_total (h : Regular w S) (p : Matching m) (i : Fin m) :
    (∑ j, ∑ k, w i (p.1 j) (p.2 k)) ≤ 2*(m:ℝ) := by
  have he := reindex p (fun z => w i z.1 z.2)
  rw [Fintype.sum_prod_type] at he
  exact he.symm.le.trans (h.total i)

theorem surcharge_total (h : Regular w S) (hp : p ∈ S) (i : Fin m) :
    (∑ j, ∑ k, surcharge i j k * w i (p.1 j) (p.2 k)) ≤ 12 := by
  have hj : (∑ j, ∑ k, if j = i then w i (p.1 j) (p.2 k) else 0) =
      ∑ k, w i (p.1 i) (p.2 k) := by rw [sum_comm]; simp
  have hc : (∑ k, w i (p.1 i) (p.2 k)) ≤ 4 :=
    (Equiv.sum_comp p.2 (fun b => w i (p.1 i) b)).le.trans (h.column i (p.1 i))
  have hs : (∑ j, w i (p.1 j) (p.2 i)) ≤ 4 :=
    (Equiv.sum_comp p.1 (fun a => w i a (p.2 i))).le.trans (h.symbol i (p.2 i))
  simp only [surcharge,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib]
  rw [hj]
  simp only [sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  linarith only [hc,hs,h.collision p hp i]

/-- At fixed priority the two distinct owners cost the square of the rate.
The column, symbol and matching constraints cover all exceptions. -/
theorem envelope (h : Regular w S) (hp : p ∈ S) (i t : Fin m) :
    (∑ j, ∑ k, ((rate t)^2 + surcharge i j k) *
      (w i (p.1 j) (p.2 k) / allowance t)) ≤ 1 := by
  simp only [← mul_div_assoc,← sum_div,add_mul,sum_add_distrib,← mul_sum]
  rw [div_le_iff₀ (allowance_pos _),one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (owner_total h p i) (sq_nonneg _))
    (surcharge_total h hp i)).trans ?_
  rw [mul_comm,allowance]

theorem gate_bound (hm : 0 < m) (i j k : Fin m) (F : Fin m → ℝ) (hf : ∀ t, 0 ≤ F t) :
    (∑ q : Priorities m, gate (q j) (q i) * (gate (q k) (q i) * F (q i))) ≤
      ∑ q : Priorities m, ((rate (q i))^2 + surcharge i j k) * F (q i) := by
  by_cases hd : j ≠ i ∧ k ≠ i ∧ j ≠ k
  · obtain ⟨hj,hk,hjk⟩ := hd
    rw [two_gate_average hm hj hk hjk]
    simp [surcharge,hj,hk,hjk]
  have hx : 1 ≤ surcharge i j k := by
    unfold surcharge
    split_ifs <;> norm_num
    exact (hd (by tauto)).elim
  refine sum_le_sum fun q _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  have he := mul_le_one₀ (gate_le (q j) (q i)) (gate_nonneg (q k) (q i))
    (gate_le (q k) (q i))
  linarith [sq_nonneg (rate (q i))]

theorem pool_ratio (hm : 0 < m) (h : Regular w S) (hp : p ∈ S) (i : Fin m) :
    (∑ q : Priorities m, pool w q p i / allowance (q i)) ≤
      ∑ _q : Priorities m, (1:ℝ) := by
  simp only [pool_owners,sum_div,mul_div_assoc]
  rw [sum_comm]
  refine le_trans (b := ∑ j, ∑ k, ∑ q : Priorities m,
    ((rate (q i))^2 + surcharge i j k) * (w i (p.1 j) (p.2 k) / allowance (q i))) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun k _ => gate_bound hm i j k
      (fun t => w i (p.1 j) (p.2 k) / allowance t)
      (fun t => div_nonneg (h.nonneg _ _ _) (allowance_pos t).le)
  calc
    _ = ∑ j, ∑ q : Priorities m, ∑ k,
        ((rate (q i))^2 + surcharge i j k) * (w i (p.1 j) (p.2 k) / allowance (q i)) :=
      sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun q _ => envelope h hp i (q i)

end

end PlexMaximum.Rare.Weighted
