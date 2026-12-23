module

public import RuskeySavage.Flow.Assembly

@[expose] public section

/-!
# The flow theorem: the cost of an obstruction

The obstruction `I`, its local bound, and the fact that its best cost `Θ_*` is superpolynomial.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Flow

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Filter Topology

variable {n : ℕ} {B₀ C₀ C : ℝ} {M G J : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {Y : Sym2 (V n) → ℝ} {I : Finset (V n)} {e : V n → ℝ}

/-- An obstruction to the flow: a set `I` violating the cut criterion for the demands `e = d - α r`, of
maximal excess. -/
structure Obstruction (M G J : Finset (Sym2 (V n))) (Y : Sym2 (V n) → ℝ) (e : V n → ℝ)
    (I : Finset (V n)) : Prop where
  e_low : ∀ v, 99 / 100 * dOf M G v ≤ e v
  e_high : ∀ v, e v ≤ dOf M G v
  balanced : ∑ v, sgn v * e v = 0
  violates : massIn (capOf M J (dOf M G)) I < muOf e I
  maximal : ∀ I', muOf e I' - massIn (capOf M J (dOf M G)) I' ≤
    muOf e I - massIn (capOf M J (dOf M G)) I

lemma sgn_even {v : V n} (h : IsEvenV v) : sgn v = 1 := if_pos h
lemma sgn_odd {v : V n} (h : ¬ IsEvenV v) : sgn v = -1 := if_neg h

/-- A balanced demand gives `μ = 0` on a parity class. -/
lemma muOf_parity (he : ∑ v, sgn v * e v = 0) (γ : Prop) [Decidable γ] :
    muOf e (univ.filter fun v => (IsEvenV v ↔ γ)) = 0 := by
  have h1 : ∑ v, sgn v * e v = ∑ v ∈ univ.filter (fun v : V n => IsEvenV v), e v -
      ∑ v ∈ univ.filter (fun v : V n => ¬ IsEvenV v), e v := by
    rw [← sum_filter_add_sum_filter_not univ (fun v : V n => IsEvenV v) (fun v => sgn v * e v),
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun v hv => by rw [sgn_even (mem_filter.1 hv).2, one_mul]
    · exact sum_congr rfl fun v hv => by rw [sgn_odd (mem_filter.1 hv).2, neg_one_mul]
  have h2 := sum_filter_add_sum_filter_not univ (fun v : V n => IsEvenV v) e
  unfold muOf
  by_cases hγ : γ
  · have : (univ.filter fun v : V n => (IsEvenV v ↔ γ)) = univ.filter fun v : V n => IsEvenV v := by
      ext v; simp [hγ]
    rw [this]; linarith
  · have : (univ.filter fun v : V n => (IsEvenV v ↔ γ)) =
        univ.filter fun v : V n => ¬ IsEvenV v := by ext v; simp [hγ]
    rw [this]; linarith

lemma prodEnds_nonneg {f : V n → ℝ} (h : ∀ v, 0 ≤ f v) (g : Sym2 (V n)) : 0 ≤ prodEnds f g := by
  induction g using Sym2.ind with
  | h u v => exact mul_nonneg (h u) (h v)

lemma capOf_isWeight {d : V n → ℝ} (hd : ∀ v, 0 ≤ d v) (hn : 1 ≤ n) :
    IsWeight (freeE M) (capOf M J d) := by
  have hδ := deltaP_pos hn
  have hq := qP_pos n
  refine ⟨fun g => ?_, fun g hg => if_neg hg⟩
  unfold capOf
  split_ifs
  exacts [mul_nonneg (by positivity) (prodEnds_nonneg hd g),
    mul_nonneg hq.le (prodEnds_nonneg hd g), le_rfl]

/-- **The local condition.** -/
lemma local_bound (hn : 1 ≤ n) (h : Obstruction M G J Y e I) (hd : ∀ v, 0 < dOf M G v)
    (hd2 : ∀ v, dOf M G v ≤ 2) (hJ : ∀ v, deg J v ≤ 1) :
    ∀ v ∈ I, ∑ y ∈ I.filter (fun y => s(v, y) ∈ freeE M), dOf M G y ≤ (qP n)⁻¹ + 2 := by
  classical
  intro v hv
  set d := dOf M G with hdd
  have hq := qP_pos n
  have hcap := capOf_isWeight (M := M) (J := J) (fun v => (hd v).le) hn
  have h1 : ∑ y ∈ I, capOf M J d s(v, y) ≤ e v := by
    have h2 := h.maximal (I.erase v)
    have h3 := massIn_erase (Y := capOf M J d) (weight_diag hcap) hv
    have h4 : muOf e I = muOf e (I.erase v) + e v := by
      unfold muOf
      rw [← sum_erase_add I e hv]; ring
    linarith
  set N := I.filter (fun y => s(v, y) ∈ freeE M) with hN
  rw [← sum_filter_add_sum_filter_not N (fun y => s(v, y) ∈ J) d, add_comm]
  refine add_le_add ?_ ?_
  · have h5 : d v * qP n * ∑ y ∈ N.filter (fun y => ¬ s(v, y) ∈ J), d y ≤ d v := by
      rw [mul_sum]
      calc ∑ y ∈ N.filter (fun y => ¬ s(v, y) ∈ J), d v * qP n * d y
          = ∑ y ∈ N.filter (fun y => ¬ s(v, y) ∈ J), capOf M J d s(v, y) := by
            refine sum_congr rfl fun y hy => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hy
            rw [capOf, if_pos (mem_filter.1 h1).2, if_neg h2, prodEnds_mk]; ring
        _ ≤ ∑ y ∈ I, capOf M J d s(v, y) :=
            sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
              fun y _ _ => hcap.nonneg _
        _ ≤ d v := h1.trans (h.e_high v)
    rw [mul_assoc] at h5
    have h6 := le_of_mul_le_mul_left (h5.trans_eq (mul_one (d v)).symm) (hd v)
    rw [inv_eq_one_div, le_div_iff₀ hq, mul_comm]
    exact h6
  · have hc : (N.filter (fun y => s(v, y) ∈ J)).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have key : ∀ y ∈ N.filter (fun y => s(v, y) ∈ J), s(v, y) ∈ J.filter (fun g => v ∈ g) :=
        fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).2, Sym2.mem_mk_left _ _⟩
      exact Sym2.congr_right.1 (card_le_one.1 (hJ v) _ (key a ha) _ (key b hb))
    have h7 := sum_le_card_nsmul (N.filter (fun y => s(v, y) ∈ J)) d 2 fun y _ => hd2 y
    rw [nsmul_eq_mul] at h7
    have : ((N.filter (fun y => s(v, y) ∈ J)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith

/-- A sparse part of `I \ A` costs at most one hundredth of the demand of `A \ I`. -/
lemma sparse_cost (hn : 1 ≤ n) {d : V n → ℝ} {A L' : Finset (V n)}
    (hd : ∀ v, 10 * deltaP n ≤ d v) (hd2 : ∀ v, d v ≤ 2)
    (hs : (n : ℝ) ^ (-(7 / 8) : ℝ) ≤ 1 / 1000 * deltaP n)
    (hL : (L'.card : ℝ) ≤ 4 * (n : ℝ) ^ (-(7 / 8 : ℝ)) * (A \ I).card) :
    ∑ v ∈ L', d v ≤ 1 / 100 * ∑ v ∈ A \ I, d v := by
  have hδ := deltaP_pos hn
  have h1 := sum_le_card_nsmul L' d 2 fun y _ => hd2 y
  have h2 := card_nsmul_le_sum (A \ I) d (10 * deltaP n) fun y _ => hd y
  rw [nsmul_eq_mul] at h1 h2
  have hc : (0 : ℝ) ≤ (A \ I).card := Nat.cast_nonneg _
  have h3 : 4 * (n : ℝ) ^ (-(7 / 8 : ℝ)) * (A \ I).card ≤
      4 * (1 / 1000 * deltaP n) * (A \ I).card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hc
  have h4 : (0 : ℝ) ≤ deltaP n * (A \ I).card := mul_nonneg hδ.le hc
  nlinarith

/-- `E(A) ≥ n^{-B₀} B(A)`. -/
lemma innerCount_le {m : ℝ} (hY : IsWeight (freeE M) Y) (hfl : ∀ g ∈ freeE M, m ≤ Y g)
    (S : Finset (V n)) : (innerCount M S : ℝ) * m ≤ cutE Y S := by
  classical
  set F := (freeE M).filter fun g => (∀ v ∈ g, v ∈ S) ∨ (∀ v ∈ g, v ∉ S) with hF
  have h1 : ∑ g ∈ F, m ≤ ∑ g ∈ F, Y g * sqDiff (hatA S) g := by
    refine sum_le_sum fun g hg => ?_
    obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
    induction g using Sym2.ind with
    | h u v =>
      have hiff : u ∈ S ↔ v ∈ S := by
        rcases hg2 with h | h
        · exact iff_of_true (h u (Sym2.mem_mk_left _ _)) (h v (Sym2.mem_mk_right _ _))
        · exact iff_of_false (h u (Sym2.mem_mk_left _ _)) (h v (Sym2.mem_mk_right _ _))
      have hne := (hatA_ne_iff hg1 S).2 hiff
      have h01 : ∀ w, hatA S w = 0 ∨ hatA S w = 1 := fun w => by
        unfold hatA; split_ifs <;> simp
      have hsq : sqDiff (hatA S) s(u, v) = 1 := by
        rw [sqDiff_mk]
        rcases h01 u with a | a <;> rcases h01 v with b | b <;> rw [a, b] at hne ⊢ <;>
          simp at hne ⊢
      rw [hsq, mul_one]; exact hfl _ hg1
  have h2 : ∑ g ∈ F, Y g * sqDiff (hatA S) g ≤ cutE Y S := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => ?_
    refine mul_nonneg (hY.nonneg _) ?_
    induction g using Sym2.ind with
    | h u v => rw [sqDiff_mk]; exact sq_nonneg _
  rw [sum_const, nsmul_eq_mul] at h1
  exact h1.trans h2

/-- `E(A) ≤ 2^n`: the total mass of `Y`. -/
lemma cutE_le_total (hY : IsWeight (freeE M) Y) (hr : ∀ v, wdeg Y v ≤ 2) (A : Finset (V n)) :
    cutE Y A ≤ 2 ^ n := by
  have h2 := two_mul_massIn (Y := Y) (weight_diag hY) univ
  have h3 : ∑ u : V n, ∑ v : V n, Y s(u, v) ≤ ∑ u : V n, (2:ℝ) := sum_le_sum fun u _ => hr u
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at h3
  push_cast at h3
  have hsum : cutE Y A ≤ massIn Y univ := by
    rw [cutE_eq hY]
    rw [massIn_eq Y A, massIn_eq Y Aᶜ, massIn_eq Y univ, ← sum_add_distrib, restrictTo_univ]
    refine sum_le_sum fun g _ => ?_
    induction g using Sym2.ind with
    | h u v =>
      rw [restrictTo_mk, restrictTo_mk]
      have := hY.nonneg s(u, v)
      by_cases h : u ∈ A ∧ v ∈ A
      · have h' : ¬ (u ∈ Aᶜ ∧ v ∈ Aᶜ) := fun h' => mem_compl.1 h'.1 h.1
        rw [if_pos h, if_neg h', add_zero]
      · rw [if_neg h, zero_add]; split_ifs
        exacts [le_rfl, this]
  linarith

/-- **`Θ_* > n^{C₀}`**. -/
theorem theta_large (hL : Large B₀ C₀ C n) (hB : 0 < B₀) (hC₀ : 0 < C₀)
    (hsp : ∀ (M : Finset (Sym2 (V n))) (d : V n → ℝ)
      (I A L' : Finset (V n)), IsMatchingOf (Q n) M → (∀ v, 10 * deltaP n ≤ d v ∧ d v ≤ 2) →
      (∀ v ∈ I, ∑ y ∈ I.filter (fun y => s(v, y) ∈ freeE M), d y ≤ (qP n)⁻¹ + 2) →
      L' ⊆ I \ A → (∀ v ∈ L', ∀ y, s(v, y) ∈ freeE M → y ∈ A) →
      (∀ x, ((L' ∩ ball x (⌈8 * ((B₀ + C₀ + 2) + 2)⌉₊ + 2)).card : ℝ) ≤
        (n : ℝ) ^ (B₀ + C₀ + 2)) →
        (L'.card : ℝ) ≤ 4 * (n : ℝ) ^ (-(7 / 8 : ℝ)) * (A \ I).card)
    (hM : IsMaximalMatchingOf (Q n) M) (hc : InCase M o) (hY : IsWeight (freeE M) Y)
    (hfl : ∀ g ∈ freeE M, (n : ℝ) ^ (-B₀) ≤ Y g)
    (hd : ∀ v, 10 * deltaP n ≤ dOf M G v) (hd2 : ∀ v, dOf M G v ≤ 2)
    (h : Obstruction M G J Y e I) (hJ : ∀ v, deg J v ≤ 1) (S : Finset (V n)) :
    (n : ℝ) ^ C₀ < cutE Y S + ∑ v ∈ symmDiff I S, dOf M G v := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  have hn : 1 ≤ n := le_trans (by norm_num) hL.n1000
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hL.n1000
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hδ := deltaP_pos hn
  have hdpos : ∀ v, 0 < dOf M G v := fun v => lt_of_lt_of_le (by positivity) (hd v)
  have hsum0 : 0 ≤ ∑ v ∈ symmDiff I S, dOf M G v := sum_nonneg fun v _ => (hdpos v).le
  have hE0 : 0 ≤ cutE Y S := by
    refine le_trans ?_ (innerCount_le (m := 0) hY (fun g _ => hY.nonneg g) S)
    rw [mul_zero]
  have hB0 : (innerCount M S : ℝ) ≤ (n : ℝ) ^ (B₀ + C₀) := by
    have h1 := (innerCount_le hY hfl S).trans (show cutE Y S ≤ (n : ℝ) ^ C₀ by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le B₀)
    rw [mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one,
      ← Real.rpow_add hn0, add_comm C₀] at h2
    exact h2
  -- `S` is almost a parity class
  set g : V n → Bool := fun v => decide (hatA S v = 1) with hg
  have h01 : ∀ (T : Finset (V n)) w, hatA T w = 0 ∨ hatA T w = 1 := fun T w => by
    unfold hatA; split_ifs <;> simp
  have hj : ((freeE M).filter fun e => Changes g e).card ≤ innerCount M S := by
    refine card_le_card fun a ha => ?_
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    refine mem_filter.2 ⟨ha1, ?_⟩
    induction a using Sym2.ind with
    | h u v =>
      have hne : hatA S u ≠ hatA S v := fun h => (changes_mk.1 ha2) (by simp [hg, h])
      have hiff := (hatA_ne_iff ha1 S).1 hne
      by_cases hu : u ∈ S
      · refine Or.inl fun w hw => ?_
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [hu, hiff.1 hu]
      · refine Or.inr fun w hw => ?_
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [hu, fun hv => hu (hiff.2 hv)]
  obtain ⟨g₀, hg₀, hg₁⟩ := two_values hM.1.2 hc g _ hj
  have hsmall : 302 * (innerCount M S : ℝ) ≤ 302 * (n : ℝ) ^ (B₀ + C₀) := by linarith
  have hconst : ∀ v : V n, g₀ (regBit o v) = g₀ false := by
    intro v
    cases ho : o with
    | none => rfl
    | some s =>
      have h1 : g₀ false = g₀ true := by
        by_contra hne
        have h2 := hg₁ s ho hne
        have h3 : (2 : ℝ) ^ (freeExp * n) ≤ freeDir M s := by
          rw [ho] at hc; exact hc.1
        have h4 : (freeDir M s : ℝ) ≤ 302 * (innerCount M S : ℝ) := by exact_mod_cast h2
        linarith [hL.expo]
      show g₀ (v s) = g₀ false
      cases v s
      exacts [rfl, h1.symm]
  set γ : Prop := g₀ false = true with hγ
  set A : Finset (V n) := univ.filter fun v => (IsEvenV v ↔ γ) with hA
  have hhatA : ∀ v, hatA A v = if γ then 1 else 0 := by
    intro v
    have hm : v ∈ A ↔ (IsEvenV v ↔ γ) := by simp [hA]
    unfold hatA
    by_cases hv : IsEvenV v <;> by_cases hg : γ <;> simp [hm, hv, hg]
  have hinA : ∀ u v, s(u, v) ∈ freeE M → u ∉ A → v ∈ A := by
    intro u v huv hu
    have : ¬ (u ∈ A ↔ v ∈ A) := fun h =>
      (hatA_ne_iff huv A).2 h (by rw [hhatA, hhatA])
    by_contra hv
    exact this (iff_of_false hu hv)
  -- `I` differs from `A` on a polynomial number of vertices
  have hdiff : symmDiff S A ⊆ univ.filter fun v => g v ≠ g₀ (regBit o v) := by
    intro v hv
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hne : hatA S v ≠ hatA A v := by
      intro heq
      have : v ∈ S ↔ v ∈ A := by
        unfold hatA at heq
        by_cases hv' : IsEvenV v <;> by_cases a : v ∈ S <;> by_cases b : v ∈ A <;>
          simp [hv', a, b] at heq ⊢
      rcases mem_symmDiff.1 hv with ⟨a, b⟩ | ⟨a, b⟩
      exacts [b (this.1 a), b (this.2 a)]
    rw [hconst]
    intro heq
    refine hne ?_
    rw [hhatA]
    simp only [hg] at heq
    by_cases hg0 : g₀ false = true
    · rw [hg0, decide_eq_true_eq] at heq
      rw [if_pos (show γ from hg0), heq]
    · rw [Bool.not_eq_true] at hg0
      rw [hg0, decide_eq_false_iff_not] at heq
      rw [if_neg (show ¬ γ by rw [hγ, hg0]; simp)]
      exact (h01 S v).resolve_right heq
  have hcardSA : ((symmDiff S A).card : ℝ) ≤ 302 * (n : ℝ) ^ (B₀ + C₀) := by
    refine le_trans ?_ hsmall
    exact_mod_cast (card_le_card hdiff).trans hg₀
  have hcardIS : ((symmDiff I S).card : ℝ) ≤ (n : ℝ) ^ C₀ * n := by
    have h1 := card_nsmul_le_sum (symmDiff I S) (dOf M G) (10 * deltaP n) fun y _ => hd y
    rw [nsmul_eq_mul] at h1
    have h2 : ((symmDiff I S).card : ℝ) * (10 * deltaP n) ≤ (n : ℝ) ^ C₀ := by linarith
    have h4 : (1 : ℝ) ≤ 10 * deltaP n * n := by
      have : (n : ℝ) ^ (-1 : ℝ) ≤ deltaP n := by
        rw [deltaP_eq]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      rw [Real.rpow_neg_one] at this
      have h5 := mul_le_mul_of_nonneg_right this hn0.le
      rw [inv_mul_cancel₀ hn0.ne'] at h5
      linarith
    have h7 := mul_le_mul_of_nonneg_right h2 hn0.le
    refine le_trans ?_ h7
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h4
  have hIA : ((I \ A).card : ℝ) ≤ (n : ℝ) ^ (B₀ + C₀ + 2) := by
    have hsub : I \ A ⊆ symmDiff I S ∪ symmDiff S A := by
      intro v hv
      obtain ⟨a, b⟩ := mem_sdiff.1 hv
      by_cases hs : v ∈ S
      · exact mem_union_right _ (mem_symmDiff.2 (Or.inl ⟨hs, b⟩))
      · exact mem_union_left _ (mem_symmDiff.2 (Or.inl ⟨a, hs⟩))
    have h1 : ((I \ A).card : ℝ) ≤ (symmDiff I S).card + (symmDiff S A).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (n : ℝ) ^ (B₀ + C₀ + 2) = (n : ℝ) ^ (B₀ + C₀) * (n : ℝ) ^ (2 : ℕ) := by
      rw [Real.rpow_add hn0, Real.rpow_two]
    have h3 : (n : ℝ) + 302 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hn0.le (B₀ + C₀))
    have h5 : (n : ℝ) ^ C₀ * n ≤ (n : ℝ) ^ (B₀ + C₀) * n :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hn0.le
    linarith
  have hsparse := hsp M (dOf M G) I A (I \ A) hM.1 (fun v => ⟨hd v, hd2 v⟩)
    (local_bound hn h hdpos hd2 hJ) Subset.rfl
    (fun v hv y hy => hinA v y hy (mem_sdiff.1 hv).2)
    (fun z => le_trans (by exact_mod_cast card_le_card inter_subset_left) hIA)
  have hcost := sparse_cost (I := I) hn hd hd2 hL.sparse hsparse
  -- hence `μ_e(I) ≤ μ_e(A) = 0`
  have h0 : muOf e A = 0 := muOf_parity h.balanced γ
  have h1 : muOf e I = muOf e A - ∑ v ∈ A \ I, e v + ∑ v ∈ I \ A, e v := by
    have h2 := sum_sdiff_sub_sum_sdiff (s₁ := I) (s₂ := A) (f := e)
    unfold muOf; linarith
  have h3 : ∑ v ∈ I \ A, e v ≤ ∑ v ∈ I \ A, dOf M G v := sum_le_sum fun v _ => h.e_high v
  have h4 : 99 / 100 * ∑ v ∈ A \ I, dOf M G v ≤ ∑ v ∈ A \ I, e v := by
    rw [mul_sum]; exact sum_le_sum fun v _ => h.e_low v
  have h5 : 0 ≤ ∑ v ∈ A \ I, dOf M G v := sum_nonneg fun v _ => (hdpos v).le
  have hcap := capOf_isWeight (M := M) (J := J) (fun v => (hdpos v).le) hn
  have h6 := massIn_nonneg hcap.nonneg I
  linarith [h.violates]

end Combined.Flow
