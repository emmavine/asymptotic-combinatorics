module

public import Discrepancy.Matching

@[expose] public section

/-!
# The weights of the partners of a vertex

`decomp`: a random matching between `A` and `B - w` is decomposed by the partner `u` of a symbol `w'`; `weight_le`: each
partner has weight at most `4 / n`; `sum_abs_sub_le`: two almost equal restrictions of the same weights give almost the same
probability. These are the lemmas needed here from the file `Discrepancy/Remove.lean` of latin-trilinear-norm/lean.
-/

namespace Discrepancy

open Finset Equiv

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {A B : Finset (Fin n)} {d : ℕ}

/-- The edges of `Y × Z` in the matching of the columns of `A`. -/
def cnt (A Y Z : Finset (Fin n)) (σ : Perm (Fin n)) : ℕ := ((A ∩ Y).filter fun c => σ c ∈ Z).card

/-- Its mean. -/
noncomputable def gv (G : Fin n → Fin n → Prop) [DecidableRel G] (A B Y Z : Finset (Fin n)) : ℝ :=
  av G A B fun σ => cnt A Y Z σ

theorem cnt_congr (A Y Z : Finset (Fin n)) {σ τ : Perm (Fin n)} (h : ∀ c ∈ A, σ c = τ c) :
    cnt A Y Z σ = cnt A Y Z τ := by
  unfold cnt
  congr 1
  exact filter_congr fun c hc => by rw [h c (mem_inter.1 hc).1]

theorem cnt_insert {a : Fin n} (ha : a ∈ A) (Y Z : Finset (Fin n)) (σ : Perm (Fin n)) :
    cnt A Y Z σ = cnt (A.erase a) Y Z σ + if a ∈ Y ∧ σ a ∈ Z then 1 else 0 := by
  have e : ∀ A' : Finset (Fin n), cnt A' Y Z σ = ∑ c ∈ A', if c ∈ Y ∧ σ c ∈ Z then 1 else 0 := by
    intro A'
    unfold cnt
    rw [← card_filter]
    congr 1
    ext c
    simp only [mem_filter, mem_inter, and_assoc]
  rw [e, e, sum_erase_add _ _ ha]

/-- Two almost equal restrictions of the same weights give almost the same probability. -/
theorem sum_abs_sub_le {ι : Type*} (s : Finset ι) (W : ι → ℝ) (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (W0 : ∀ u ∈ s, 0 ≤ W u) {S T c : ℝ} {d : ℕ} (hS : S = ∑ u ∈ s, if P u then W u else 0)
    (hT : T = ∑ u ∈ s, if Q u then W u else 0) (S0 : 0 < S) (T0 : 0 < T) (c0 : 0 ≤ c)
    (hp : ∀ u ∈ s, (if P u then W u else 0) / S ≤ c) (hq : ∀ u ∈ s, (if Q u then W u else 0) / T ≤ c)
    (dP : (s.filter fun u => ¬P u).card ≤ d) (dQ : (s.filter fun u => ¬Q u).card ≤ d) :
    ∑ u ∈ s, |(if P u then W u else 0) / S - (if Q u then W u else 0) / T| ≤ 3 * (c * d) := by
  set I := ∑ u ∈ s, if P u ∧ Q u then W u else 0 with hI
  set α := ∑ u ∈ s, if ¬Q u then (if P u then W u else 0) / S else 0 with hα
  set β := ∑ u ∈ s, if ¬P u then (if Q u then W u else 0) / T else 0 with hβ
  have part : ∀ (R : ι → Prop) [DecidablePred R] (f : ι → ℝ), (s.filter fun u => ¬R u).card ≤ d →
      (∀ u ∈ s, f u ≤ c) → ∑ u ∈ s, (if ¬R u then f u else 0) ≤ c * d := by
    intro R _ f card le
    rw [← sum_filter]
    refine (sum_le_sum fun u hu => le u (mem_filter.1 hu).1).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card) c0
  have α1 : α ≤ c * d := part Q _ dQ hp
  have β1 : β ≤ c * d := part P _ dP hq
  have nn : ∀ (R : ι → Prop) [DecidablePred R] (V : ℝ), 0 < V → ∀ u ∈ s, 0 ≤ (if R u then W u else 0) / V := by
    intro R _ V V0 u hu
    refine div_nonneg ?_ V0.le
    split_ifs
    exacts [W0 u hu, le_rfl]
  have α0 : 0 ≤ α := sum_nonneg fun u hu => by
    split_ifs with h h'
    exacts [le_rfl, div_nonneg (W0 u hu) S0.le, div_nonneg le_rfl S0.le]
  have β0 : 0 ≤ β := sum_nonneg fun u hu => by
    split_ifs with h h'
    exacts [le_rfl, div_nonneg (W0 u hu) T0.le, div_nonneg le_rfl T0.le]
  have split : ∑ u ∈ s, |(if P u then W u else 0) / S - (if Q u then W u else 0) / T| =
      I * |1 / S - 1 / T| + α + β := by
    rw [hI, hα, hβ, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have w := W0 u hu
    by_cases p : P u <;> by_cases q : Q u
    · rw [if_pos p, if_pos q, if_pos ⟨p, q⟩, if_neg (not_not.2 q), if_neg (not_not.2 p), add_zero, add_zero,
        show W u / S - W u / T = W u * (1 / S - 1 / T) by ring, abs_mul, abs_of_nonneg w]
    · rw [if_pos p, if_neg q, if_neg (fun h => q h.2), if_pos q, if_neg (not_not.2 p), zero_div, sub_zero,
        zero_mul, zero_add, add_zero, abs_of_nonneg (div_nonneg w S0.le)]
    · rw [if_neg p, if_pos q, if_neg (fun h => p h.1), if_neg (not_not.2 q), if_pos p, zero_div, zero_sub,
        zero_mul, zero_add, zero_add, abs_neg, abs_of_nonneg (div_nonneg w T0.le)]
    · rw [if_neg p, if_neg q, if_neg (fun h => p h.1), if_pos q, if_pos p]
      simp
  have eS : I / S = 1 - α := by
    have : I + α * S = S := by
      rw [hα, sum_mul]
      conv_rhs => rw [hS]
      rw [hI, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases p : P u <;> by_cases q : Q u <;> simp [p, q, S0.ne']
    rw [div_eq_iff S0.ne']; linear_combination this
  have eT : I / T = 1 - β := by
    have : I + β * T = T := by
      rw [hβ, sum_mul]
      conv_rhs => rw [hT]
      rw [hI, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases p : P u <;> by_cases q : Q u <;> simp [p, q, T0.ne']
    rw [div_eq_iff T0.ne']; linear_combination this
  have I0 : 0 ≤ I := sum_nonneg fun u hu => by split_ifs <;> [exact W0 u hu; exact le_rfl]
  have mid : I * |1 / S - 1 / T| ≤ c * d := by
    rw [← abs_of_nonneg I0, ← abs_mul, mul_sub, mul_one_div, mul_one_div, eS, eT, abs_le]
    constructor <;> linarith
  rw [split]
  linarith

/-- One step: the decomposition of a matching between `A` and `B - w` by the partner of `w'`. -/
theorem decomp (D : Deg G d) {w w' : Fin n} {Y Z : Finset (Fin n)} (card : A.card = (B.erase w).card)
    (hw' : w' ∈ B.erase w) (big : 2 * d + 1 < A.card) :
    ∃ S : ℝ, 0 < S ∧ S = (∑ u ∈ A, if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) ∧
      (∀ u ∈ A, (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S =
        if G u w' then ((fib G A (B.erase w) u w').card : ℝ) / (pms G A (B.erase w)).card else 0) ∧
      gv G A (B.erase w) Y Z = ∑ u ∈ A,
        (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S *
          ((if u ∈ Y ∧ w' ∈ Z then 1 else 0) + gv G (A.erase u) ((B.erase w).erase w') Y Z) := by
  set F : ℝ := ((univ \ (B.erase w).erase w').card : ℝ) with hF
  have F0 : 0 < F := factor_pos hw'
  have T0 : (0 : ℝ) < (pms G A (B.erase w)).card := by
    exact_mod_cast card_pos.2 (nonempty_pms D card (by omega))
  set T : ℝ := ((pms G A (B.erase w)).card : ℝ) with hT
  have Wf : ∀ u ∈ A, G u w' →
      ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) = F * (fib G A (B.erase w) u w').card :=
    fun u hu g => card_erase_pms hu hw' card g
  have total : T = ∑ u ∈ A, if G u w' then ((fib G A (B.erase w) u w').card : ℝ) else 0 := by
    have := sum_sym (G := G) (A := A) hw' (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [hT, this, sum_filter]
  have S_eq : (∑ u ∈ A, if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) = F * T := by
    rw [total, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    split_ifs with g
    exacts [Wf u hu g, (mul_zero _).symm]
  have each : ∀ u ∈ A, (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / (F * T) =
      if G u w' then ((fib G A (B.erase w) u w').card : ℝ) / T else 0 := by
    intro u hu
    split_ifs with g
    · rw [Wf u hu g, mul_div_mul_left _ _ F0.ne']
    · rw [zero_div]
  refine ⟨F * T, mul_pos F0 T0, S_eq.symm, each, ?_⟩
  have dec : ∑ σ ∈ pms G A (B.erase w), (cnt A Y Z σ : ℝ) = ∑ u ∈ A, if G u w' then
      ((fib G A (B.erase w) u w').card : ℝ) *
        ((if u ∈ Y ∧ w' ∈ Z then 1 else 0) + gv G (A.erase u) ((B.erase w).erase w') Y Z) else 0 := by
    rw [sum_sym hw', sum_filter]
    refine sum_congr rfl fun u hu => ?_
    by_cases g : G u w'
    swap
    · rw [if_neg g, if_neg g]
    rw [if_pos g, if_pos g]
    · have e : ∀ σ ∈ fib G A (B.erase w) u w', (cnt A Y Z σ : ℝ) =
          (cnt (A.erase u) Y Z σ : ℝ) + (if u ∈ Y ∧ w' ∈ Z then 1 else 0) := by
        intro σ hσ
        rw [cnt_insert hu, (mem_filter.1 hσ).2]
        push_cast; rfl
      have r := sum_erase hu hw' card g (fun σ => (cnt (A.erase u) Y Z σ : ℝ)) (fun σ τ h => by
        rw [cnt_congr _ _ _ h])
      have W0 : (0 : ℝ) < (pms G (A.erase u) ((B.erase w).erase w')).card := by
        have c3 : (A.erase u).card = ((B.erase w).erase w').card := by
          rw [card_erase_of_mem hu, card_erase_of_mem hw', card]
        have c4 : 2 * d < (A.erase u).card := by
          rw [card_erase_of_mem hu]; omega
        exact_mod_cast card_pos.2 (nonempty_pms D c3 c4)
      have fb : (0 : ℝ) < (fib G A (B.erase w) u w').card := by
        rw [Wf u hu g] at W0
        exact pos_of_mul_pos_right W0 F0.le
      have gval : gv G (A.erase u) ((B.erase w).erase w') Y Z =
          (∑ σ ∈ fib G A (B.erase w) u w', (cnt (A.erase u) Y Z σ : ℝ)) / (fib G A (B.erase w) u w').card := by
        unfold gv av
        rw [r, Wf u hu g, ← hF, mul_div_mul_left _ _ F0.ne']
      rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, gval]
      have fb' : ((fib G A (B.erase w) u w').card : ℝ) ≠ 0 := fb.ne'
      rw [mul_add, mul_div_cancel₀ _ fb', add_comm]
  have gdef : gv G A (B.erase w) Y Z = (∑ σ ∈ pms G A (B.erase w), (cnt A Y Z σ : ℝ)) / T := rfl
  rw [gdef, dec, sum_div]
  refine sum_congr rfl fun u hu => ?_
  rw [each u hu]
  split_ifs <;> ring

theorem weight_le (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) {B₀ : Finset (Fin n)}
    (cB : A.card = B₀.card) (size : n ≤ 3 * A.card) {u x : Fin n} (hu : u ∈ A) (hx : x ∈ B₀) :
    (if G u x then ((fib G A B₀ u x).card : ℝ) / (pms G A B₀).card else 0) ≤ 4 / n := by
  split_ifs with gx
  swap
  · positivity
  have T0 : (0 : ℝ) < (pms G A B₀).card := by
    exact_mod_cast card_pos.2 (nonempty_pms D cB (by omega))
  rw [div_le_iff₀ T0]
  exact card_fib_le D hu hx gx (by omega) hd size

theorem pow_le_exp_factorial (k : ℕ) : (k : ℝ) ^ k ≤ Real.exp k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg _) k
  rwa [div_le_iff₀ (by exact_mod_cast k.factorial_pos)] at h

end Discrepancy
