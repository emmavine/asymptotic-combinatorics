module

public import Discrepancy.Matching

/-!
# Lemma 3: removing a vertex

`|A| + 1 = |B|` and `w, w'` two symbols of `B`: the mean number of edges of `Y × Z` in a matching between `A` and
`B - w` hardly depends on `w`. The proof is an induction on `|A|`, which uses the statement with the two sides
exchanged.
-/

@[expose] public section


namespace Discrepancy

open Finset Equiv

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {A B : Finset (Fin n)} {d : ℕ}

/-- The edges of `Y × Z` in the matching of the columns of `A`. -/
def cnt (A Y Z : Finset (Fin n)) (σ : Perm (Fin n)) : ℕ := ((A ∩ Y).filter fun c => σ c ∈ Z).card

/-- Its mean. -/
noncomputable def gv (G : Fin n → Fin n → Prop) [DecidableRel G] (A B Y Z : Finset (Fin n)) : ℝ :=
  av G A B fun σ => cnt A Y Z σ

theorem cnt_le (A Y Z : Finset (Fin n)) (σ : Perm (Fin n)) : cnt A Y Z σ ≤ n :=
  (card_le_univ _).trans (Fintype.card_fin n).le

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

theorem gv_nonneg (A B Y Z : Finset (Fin n)) : 0 ≤ gv G A B Y Z :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem gv_le (A B Y Z : Finset (Fin n)) : gv G A B Y Z ≤ n := by
  unfold gv av
  rcases Nat.eq_zero_or_pos (pms G A B).card with z | z
  · rw [z, Nat.cast_zero, div_zero]; exact Nat.cast_nonneg _
  rw [div_le_iff₀ (by exact_mod_cast z), mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun σ _ => by exact_mod_cast cnt_le A Y Z σ

theorem cnt_symm {H : Fin n → Fin n → Prop} [DecidableRel H] (Y Z : Finset (Fin n)) {σ : Perm (Fin n)}
    (hσ : σ ∈ pms H B A) : cnt A Y Z σ.symm = cnt B Z Y σ := by
  unfold cnt
  refine card_bij' (fun c _ => σ.symm c) (fun s _ => σ s) (fun c hc => ?_) (fun s hs => ?_)
    (fun c _ => apply_symm_apply σ c) (fun s _ => symm_apply_apply σ s)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hc
    obtain ⟨cA, cY⟩ := mem_inter.1 h1
    refine mem_filter.2 ⟨mem_inter.2 ⟨symm_mem hσ cA, h2⟩, ?_⟩
    rw [apply_symm_apply]; exact cY
  · obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨sB, sZ⟩ := mem_inter.1 h1
    refine mem_filter.2 ⟨mem_inter.2 ⟨apply_mem hσ sB, h2⟩, ?_⟩
    rw [symm_apply_apply]; exact sZ

theorem gv_swap (A B Y Z : Finset (Fin n)) : gv G A B Y Z = gv (fun s c => G c s) B A Z Y := by
  have e : gv G A B Y Z = av (fun s c => G c s) B A (fun σ => (cnt A Y Z σ.symm : ℝ)) := av_swap _
  rw [e]
  unfold gv av
  have h : ∀ σ ∈ pms (fun s c => G c s) B A, (cnt A Y Z σ.symm : ℝ) = (cnt B Z Y σ : ℝ) := by
    intro σ hσ
    rw [cnt_symm Y Z hσ]
  rw [sum_congr rfl h]

/-! ## The weights of the partners -/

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

/-! ## Lemma 3 -/

/-- The bound, at depth `k`, for one graph. -/
def Bound (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) : Prop :=
  ∀ A B Y Z : Finset (Fin n), A.card + 1 = B.card → n + 3 * k ≤ 3 * A.card → ∀ w ∈ B, ∀ w' ∈ B,
    |gv G A (B.erase w) Y Z - gv G A (B.erase w') Y Z| ≤
      4 * ((if w ∈ Z then 1 else 0) + (if w' ∈ Z then 1 else 0)) * Y.card / n +
        33 * (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 + n * (1 / 2) ^ k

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

/-- The numerical part of the step: two weights on the partners, and a function which hardly varies. -/
theorem weights_bound (A Y : Finset (Fin n)) (p q g : Fin n → ℝ) (u0 : Fin n) (P Q : Prop) [Decidable P]
    [Decidable Q] (y z e : ℝ) (n0 : (0 : ℝ) < n) (z0 : 0 ≤ z) (e0 : 0 ≤ e)
    (pb : ∀ u ∈ A, 0 ≤ p u ∧ p u ≤ 4 / n) (qb : ∀ u ∈ A, 0 ≤ q u ∧ q u ≤ 4 / n)
    (sumS : ∑ u ∈ A, p u = 1) (sumT : ∑ u ∈ A, q u = 1) (D12 : ∑ u ∈ A, |p u - q u| ≤ 12 / 1000)
    (card : ∑ u ∈ A, (if u ∈ Y then (1 : ℝ) else 0) ≤ y) (big : u0 ∈ Y → (n : ℝ) ≤ 3 * y)
    (left : ∀ u ∈ A, |g u - g u0| ≤ 4 * z / n * ((if u ∈ Y then 1 else 0) + (if u0 ∈ Y then 1 else 0)) +
      (33 * y * z / (n : ℝ) ^ 2 + e)) :
    |((∑ u ∈ A, p u * (if u ∈ Y ∧ P then 1 else 0)) + ∑ u ∈ A, p u * g u) -
        ((∑ u ∈ A, q u * (if u ∈ Y ∧ Q then 1 else 0)) + ∑ u ∈ A, q u * g u)| ≤
      4 * ((if Q then 1 else 0) + (if P then 1 else 0)) * y / n + 33 * y * z / (n : ℝ) ^ 2 + e / 2 := by
  have y0 : 0 ≤ y := le_trans (sum_nonneg fun u _ => by split_ifs <;> norm_num) card
  have D10 : 0 ≤ ∑ u ∈ A, |p u - q u| := sum_nonneg fun _ _ => abs_nonneg _
  have M4 : ∑ u ∈ A, |p u - q u| * (if u ∈ Y then (1 : ℝ) else 0) ≤ 4 / n * y := by
    have : ∑ u ∈ A, |p u - q u| * (if u ∈ Y then (1 : ℝ) else 0) ≤
        ∑ u ∈ A, 4 / (n : ℝ) * (if u ∈ Y then 1 else 0) := by
      refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
      have a := pb u hu
      have b := qb u hu
      exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    refine this.trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left card (by positivity)
  have first : ∀ (r : Fin n → ℝ), (∀ u ∈ A, 0 ≤ r u ∧ r u ≤ 4 / n) → ∀ (R : Prop) [Decidable R],
      0 ≤ ∑ u ∈ A, r u * (if u ∈ Y ∧ R then 1 else 0) ∧
      ∑ u ∈ A, r u * (if u ∈ Y ∧ R then 1 else 0) ≤ 4 * (if R then 1 else 0) * y / n := by
    intro r rb R _
    refine ⟨sum_nonneg fun u hu => mul_nonneg (rb u hu).1 (by split_ifs <;> norm_num), ?_⟩
    by_cases xz : R
    swap
    · simp [xz]
    have : ∑ u ∈ A, r u * (if u ∈ Y ∧ R then 1 else 0) ≤ ∑ u ∈ A, 4 / (n : ℝ) * (if u ∈ Y then 1 else 0) := by
      refine sum_le_sum fun u hu => ?_
      simp only [xz, and_true]
      exact mul_le_mul_of_nonneg_right (rb u hu).2 (by split_ifs <;> norm_num)
    refine this.trans ?_
    rw [← mul_sum, if_pos xz, mul_one, show 4 * y / (n : ℝ) = 4 / n * y by ring]
    exact mul_le_mul_of_nonneg_left card (by positivity)
  have diff : |∑ u ∈ A, (p u - q u) * g u| ≤ 33 * y * z / (n : ℝ) ^ 2 + e / 2 := by
    have z' : ∑ u ∈ A, (p u - q u) * g u = ∑ u ∈ A, (p u - q u) * (g u - g u0) := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sumS, sumT, sub_self, zero_mul, sub_zero]
    rw [z']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ u ∈ A, |(p u - q u) * (g u - g u0)| ≤ ∑ u ∈ A, |p u - q u| *
        (4 * z / n * ((if u ∈ Y then 1 else 0) + (if u0 ∈ Y then 1 else 0)) + (33 * y * z / (n : ℝ) ^ 2 + e)) := by
      refine sum_le_sum fun u hu => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (left u hu) (abs_nonneg _)
    have h2 : ∑ u ∈ A, |p u - q u| *
        (4 * z / n * ((if u ∈ Y then 1 else 0) + (if u0 ∈ Y then 1 else 0)) + (33 * y * z / (n : ℝ) ^ 2 + e)) =
        4 * z / n * (∑ u ∈ A, |p u - q u| * (if u ∈ Y then (1 : ℝ) else 0)) +
        4 * z / n * ((if u0 ∈ Y then 1 else 0) * ∑ u ∈ A, |p u - q u|) +
        (33 * y * z / (n : ℝ) ^ 2 + e) * ∑ u ∈ A, |p u - q u| := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    refine h1.trans (h2.le.trans ?_)
    have t0 : 0 ≤ y * z / (n : ℝ) ^ 2 := by positivity
    have e33 : 33 * y * z / (n : ℝ) ^ 2 = 33 * (y * z / (n : ℝ) ^ 2) := by ring
    rw [e33]
    have a1 : 4 * z / n * (∑ u ∈ A, |p u - q u| * (if u ∈ Y then (1 : ℝ) else 0)) ≤ 16 * (y * z / (n : ℝ) ^ 2) := by
      refine (mul_le_mul_of_nonneg_left M4 (by positivity)).trans (le_of_eq ?_)
      ring
    have a2 : (33 * (y * z / (n : ℝ) ^ 2) + e) * (∑ u ∈ A, |p u - q u|) ≤
        (33 * (y * z / (n : ℝ) ^ 2) + e) * (12 / 1000) := mul_le_mul_of_nonneg_left D12 (by linarith)
    have a3 : 4 * z / n * ((if u0 ∈ Y then 1 else 0) * ∑ u ∈ A, |p u - q u|) ≤ 16 * (y * z / (n : ℝ) ^ 2) := by
      by_cases h : u0 ∈ Y
      swap
      · rw [if_neg h, zero_mul, mul_zero]; linarith
      rw [if_pos h, one_mul]
      refine (mul_le_mul_of_nonneg_left D12 (by positivity)).trans ?_
      have key : z / n ≤ 3 * (y * z / (n : ℝ) ^ 2) := by
        rw [show 3 * (y * z / (n : ℝ) ^ 2) = (z / n) * (3 * y / n) by ring]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [one_le_div n0]; exact big h
      rw [show 4 * z / (n : ℝ) * (12 / 1000) = 48 / 1000 * (z / n) by ring]
      linarith
    linarith
  have f1 := first p pb P
  have f2 := first q qb Q
  have split : ((∑ u ∈ A, p u * (if u ∈ Y ∧ P then 1 else 0)) + ∑ u ∈ A, p u * g u) -
        ((∑ u ∈ A, q u * (if u ∈ Y ∧ Q then 1 else 0)) + ∑ u ∈ A, q u * g u) =
      ((∑ u ∈ A, p u * (if u ∈ Y ∧ P then 1 else 0)) - ∑ u ∈ A, q u * (if u ∈ Y ∧ Q then 1 else 0)) +
        ∑ u ∈ A, (p u - q u) * g u := by
    simp only [sub_mul]
    rw [sum_sub_distrib]; ring
  have sides : 4 * ((if Q then (1 : ℝ) else 0) + (if P then 1 else 0)) * y / n =
      4 * (if P then 1 else 0) * y / n + 4 * (if Q then 1 else 0) * y / n := by ring
  rw [split, sides, abs_le]
  have m' := abs_le.1 diff
  constructor <;> linarith [f1.1, f1.2, f2.1, f2.2, m'.1, m'.2]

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

theorem bound_succ (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) {k : ℕ}
    (ih : Bound (fun s c => G c s) k) : Bound G (k + 1) := by
  intro A B Y Z card size w hw w' hw'
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases ww : w = w'
  · subst ww
    rw [sub_self, abs_zero]
    have : 0 ≤ (if w ∈ Z then (1 : ℝ) else 0) + (if w ∈ Z then 1 else 0) := by
      split_ifs <;> norm_num
    positivity
  have m1 : w' ∈ B.erase w := mem_erase.2 ⟨Ne.symm ww, hw'⟩
  have m2 : w ∈ B.erase w' := mem_erase.2 ⟨ww, hw⟩
  have c1 : A.card = (B.erase w).card := by rw [card_erase_of_mem hw]; omega
  have c2 : A.card = (B.erase w').card := by rw [card_erase_of_mem hw']; omega
  have big : 2 * d + 1 < A.card := by omega
  have s3 : n ≤ 3 * A.card := by omega
  obtain ⟨S, S0, hS, hp, g1⟩ := decomp (Y := Y) (Z := Z) D c1 m1 big
  obtain ⟨T, T0, hT, hq, g2⟩ := decomp (Y := Y) (Z := Z) D c2 m2 big
  have comm : (B.erase w').erase w = (B.erase w).erase w' := erase_right_comm
  rw [comm] at hT hq g2
  have cB' : ((B.erase w).erase w').card + 1 = A.card := by
    rw [card_erase_of_mem m1, card_erase_of_mem hw]; omega
  have pb : ∀ u ∈ A, 0 ≤ (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S ∧
      (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S ≤ 4 / n := by
    intro u hu
    refine ⟨div_nonneg (by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) S0.le, ?_⟩
    rw [hp u hu]; exact weight_le D hn hd c1 s3 hu m1
  have qb : ∀ u ∈ A, 0 ≤ (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T ∧
      (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T ≤ 4 / n := by
    intro u hu
    refine ⟨div_nonneg (by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) T0.le, ?_⟩
    rw [hq u hu]; exact weight_le D hn hd c2 s3 hu m2
  have sumS : ∑ u ∈ A, (if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S = 1 := by
    rw [← sum_div, ← hS, div_self S0.ne']
  have sumT : ∑ u ∈ A, (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T = 1 := by
    rw [← sum_div, ← hT, div_self T0.ne']
  have D12 : ∑ u ∈ A, |(if G u w' then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / S -
      (if G u w then ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ) else 0) / T| ≤ 12 / 1000 := by
    have r := sum_abs_sub_le A (fun u => ((pms G (A.erase u) ((B.erase w).erase w')).card : ℝ))
      (fun u => G u w') (fun u => G u w) (fun _ _ => Nat.cast_nonneg _) hS hT S0 T0 (c := 4 / n) (d := d)
      (by positivity) (fun u hu => (pb u hu).2) (fun u hu => (qb u hu).2)
      ((card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩).trans (D.sym w'))
      ((card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩).trans (D.sym w))
    refine r.trans ?_
    have h1 : (1000 : ℝ) * d ≤ n := by exact_mod_cast hd
    rw [show 3 * (4 / (n : ℝ) * d) = 12 * d / n by ring, div_le_div_iff₀ n0 (by norm_num)]
    linarith
  obtain ⟨u0, u0A, u0Y⟩ : ∃ u0 ∈ A, u0 ∈ Y → A ⊆ Y := by
    by_cases h : A ⊆ Y
    · obtain ⟨u, hu⟩ := card_pos.1 (show 0 < A.card by omega)
      exact ⟨u, hu, fun _ => h⟩
    · obtain ⟨u, hu, hn⟩ := not_subset.1 h
      exact ⟨u, hu, fun c => absurd c hn⟩
  -- the left version of the lemma compares the graphs obtained by removing `u` and `u0`
  have left : ∀ u ∈ A, |gv G (A.erase u) ((B.erase w).erase w') Y Z - gv G (A.erase u0) ((B.erase w).erase w') Y Z| ≤
      4 * (Z.card : ℝ) / n * ((if u ∈ Y then 1 else 0) + (if u0 ∈ Y then 1 else 0)) +
      (33 * (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 + n * (1 / 2) ^ k) := by
    intro u hu
    have s4 : n + 3 * k ≤ 3 * ((B.erase w).erase w').card := by omega
    have r := ih ((B.erase w).erase w') A Z Y cB' s4 u hu u0 u0A
    rw [gv_swap (A.erase u), gv_swap (A.erase u0)]
    refine r.trans (le_of_eq ?_)
    ring
  have card' : ∑ u ∈ A, (if u ∈ Y then (1 : ℝ) else 0) ≤ Y.card := by
    rw [sum_boole]
    exact_mod_cast card_le_card fun u hu => (mem_filter.1 hu).2
  have yn : u0 ∈ Y → (n : ℝ) ≤ 3 * Y.card := by
    intro h
    have sub := card_le_card (u0Y h)
    exact_mod_cast (show n ≤ 3 * Y.card by omega)
  have W := weights_bound A Y _ _ (fun u => gv G (A.erase u) ((B.erase w).erase w') Y Z) u0 (w' ∈ Z) (w ∈ Z)
    Y.card Z.card (n * (1 / 2) ^ k) n0 (Nat.cast_nonneg _) (by positivity) pb qb sumS sumT D12 card' yn left
  have half : (n : ℝ) * (1 / 2) ^ (k + 1) = n * (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
  rw [half, g1, g2]
  have dist : ∀ r s t : Fin n → ℝ, ∑ u ∈ A, r u * (s u + t u) = ∑ u ∈ A, r u * s u + ∑ u ∈ A, r u * t u := by
    intro r s t
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => mul_add _ _ _
  rw [dist, dist]
  exact W

/-- **Lemma 3**, at every depth. -/
theorem bound_all (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) (k : ℕ) : ∀ (G : Fin n → Fin n → Prop) [DecidableRel G],
    Deg G d → Bound G k := by
  induction k with
  | zero =>
    intro G _ _ A B Y Z _ _ w _ w' _
    have a := gv_nonneg (G := G) A (B.erase w) Y Z
    have b := gv_nonneg (G := G) A (B.erase w') Y Z
    have c := gv_le (G := G) A (B.erase w) Y Z
    have c' := gv_le (G := G) A (B.erase w') Y Z
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : 0 ≤ 4 * ((if w ∈ Z then (1 : ℝ) else 0) + (if w' ∈ Z then 1 else 0)) * Y.card / n +
        33 * (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 := by
      have : 0 ≤ (if w ∈ Z then (1 : ℝ) else 0) + (if w' ∈ Z then 1 else 0) := by split_ifs <;> norm_num
      positivity
    rw [pow_zero, mul_one, abs_le]
    constructor <;> linarith
  | succ k ih =>
    intro G _ D
    exact bound_succ D hn hd (ih (fun s c => G c s) D.swap)

/-- **Lemma 3.** -/
theorem remove (D : Deg G d) (hn : 1000 ≤ n) (hd : 1000 * d ≤ n) {Y Z : Finset (Fin n)} (Y0 : Y.Nonempty)
    (Z0 : Z.Nonempty) (card : A.card + 1 = B.card) (size : n + 3 * Nat.clog 2 (n ^ 3) ≤ 3 * A.card) {w w' : Fin n}
    (hw : w ∈ B) (hw' : w' ∈ B) :
    |gv G A (B.erase w) Y Z - gv G A (B.erase w') Y Z| ≤
      4 * ((if w ∈ Z then 1 else 0) + (if w' ∈ Z then 1 else 0)) * Y.card / n +
        34 * (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 := by
  have r := bound_all hn hd (Nat.clog 2 (n ^ 3)) G D A B Y Z card size w hw w' hw'
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have small : (n : ℝ) * (1 / 2) ^ Nat.clog 2 (n ^ 3) ≤ (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 := by
    have p : n ^ 3 ≤ 2 ^ Nat.clog 2 (n ^ 3) := Nat.le_pow_clog one_lt_two _
    have p' : (n : ℝ) ^ 3 ≤ 2 ^ Nat.clog 2 (n ^ 3) := by exact_mod_cast p
    have one : (1 : ℝ) ≤ (Y.card : ℝ) * Z.card := by
      have a : (1 : ℝ) ≤ Y.card := by exact_mod_cast card_pos.2 Y0
      have b : (1 : ℝ) ≤ Z.card := by exact_mod_cast card_pos.2 Z0
      exact one_le_mul_of_one_le_of_one_le a b
    refine le_trans ?_ (div_le_div_of_nonneg_right one (sq_nonneg _))
    rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (pow_pos n0 2), one_mul,
      ← pow_succ']
    exact p'
  have e : 34 * (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 =
      33 * (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 + (Y.card : ℝ) * Z.card / (n : ℝ) ^ 2 := by ring
  rw [e]
  linarith

end Discrepancy
