module

public import GrayFine.Cycles.Collections

/-!
# Section 8.2: sums of weights

The possible cycles are sorted by the number `l` of their horizontal edges and the number `j` of their jumps. A cycle has
the weight `(K / d)^l`, or `d^(-l)` for the long ones.
-/

@[expose] public section

open SimpleGraph Finset Filter
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

variable {d : ℕ} {J : Finset (V d)} {P : SimpleGraph (V d)}

/-- The possible cycles whose numbers of edges and jumps are in `I`. -/
def cls (J : Finset (V d)) (P : SimpleGraph (V d)) (I : Finset (ℕ × ℕ)) : Finset (SimpleGraph (V d)) :=
  I.biUnion fun q => pieces J P q.1 q.2

lemma cls_sum (J : Finset (V d)) (P : SimpleGraph (V d)) (I : Finset (ℕ × ℕ)) {w : ℕ → ℝ} (hw : ∀ l, 0 ≤ w l) :
    ∑ κ ∈ cls J P I, w (len κ) ≤ ∑ q ∈ I, ((pieces J P q.1 q.2).card : ℝ) * w q.1 := by
  have hdis : (I : Set (ℕ × ℕ)).PairwiseDisjoint fun q => pieces J P q.1 q.2 := by
    intro q _ q' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro κ hκ hκ'
    have h1 := (mem_filter.mp hκ).2.2
    have h2 := (mem_filter.mp hκ').2.2
    exact hne (Prod.ext (by omega) (by omega))
  rw [cls, sum_biUnion hdis]
  refine sum_le_sum fun q _ => ?_
  rw [← nsmul_eq_mul]
  refine (sum_congr rfl fun κ hκ => ?_).trans_le (sum_const _).le
  rw [(mem_filter.mp hκ).2.2.1]

lemma pieces_short_empty {l : ℕ} (hl : l ≤ 3) : pieces J P l 0 = ∅ := by
  rw [pieces, filter_eq_empty_iff]
  rintro κ - ⟨⟨X, h, hκ⟩, h1, h2⟩
  have h3 := h.short_jump hκ (h1.trans_le hl)
  rw [mul_zero, card_eq_zero] at h2
  exact h3.ne_empty h2

lemma choose_le (l j : ℕ) (h : j ≤ l) : ((l + j).choose j : ℝ) ≤ 4 ^ l := by
  have h1 : (l + j).choose j ≤ 2 ^ (l + j) := Nat.choose_le_two_pow _ _
  have h2 : 2 ^ (l + j) ≤ 2 ^ (2 * l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * l) = 4 ^ l := by rw [pow_mul]; norm_num
  exact_mod_cast (h1.trans h2).trans h3.le

/-- Short cycles. -/
def Ishort (k : ℕ) : Finset (ℕ × ℕ) := (Icc 2 k ×ˢ range (k + 1)).filter fun q => q.2 ≤ q.1

lemma Ishort_card (k : ℕ) : ((Ishort k).card : ℝ) ≤ (k + 1) ^ 2 := by
  have h := card_filter_le (Icc 2 k ×ˢ range (k + 1)) (fun q : ℕ × ℕ => q.2 ≤ q.1)
  rw [card_product, Nat.card_Icc, card_range] at h
  have h2 : (k + 1 - 2) * (k + 1) ≤ (k + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast h.trans h2

/-- The total weight of the short cycles. -/
theorem short_weight (k : ℕ) {K : ℝ} (hK : 1 ≤ K) : ∀ᶠ d : ℕ in atTop, ∀ (J : Finset (V d)) (P : SimpleGraph (V d)),
    Jumps J P → (J.card : ℝ) ≤ 2 * 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) →
    ∑ q ∈ Ishort k, ((pieces J P q.1 q.2).card : ℝ) * (K / d) ^ q.1 ≤ 2 ^ d * (d : ℝ) ^ (-(1998 / 1000) : ℝ) := by
  set c : ℝ := 4 ^ k * K ^ k * (2 * k + 2)
  have hc : 0 ≤ c := by positivity
  filter_upwards [eventually_ge_atTop 1, ev_const (a := -(1999 / 1000)) (b := -(1998 / 1000)) ((k + 1) ^ 2 * c) (by norm_num),
    ev_exp (a := 1 / 2000) (c := 1 / 2) (-(1999 / 1000)) (by norm_num) (by norm_num)] with d hd e1 e2
  intro J P hP hJ
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hV : (0 : ℝ) < 2 ^ d := by positivity
  set A := 2 ^ d * (d : ℝ) ^ (-(1999 / 1000) : ℝ)
  have hA : 0 ≤ A := by positivity
  have key : ∀ q ∈ Ishort k, ((pieces J P q.1 q.2).card : ℝ) * (K / d) ^ q.1 ≤ c * A := by
    rintro ⟨l, j⟩ hq
    obtain ⟨hq, hjl⟩ := mem_filter.mp hq
    obtain ⟨hl, -⟩ := mem_product.mp hq
    obtain ⟨hl2, hlk⟩ := mem_Icc.mp hl
    simp only at hjl hl2 hlk ⊢
    have h4 : ((l + j).choose j : ℝ) ≤ 4 ^ k := (choose_le l j hjl).trans (pow_le_pow_right₀ (by norm_num) hlk)
    have hKl : K ^ l ≤ K ^ k := pow_le_pow_right₀ hK hlk
    have hdl : (0 : ℝ) < d ^ l := by positivity
    rcases Nat.lt_or_ge 3 l with hl3 | hl3
    · set θ := (d : ℝ) ^ (-(1999 / 4000) : ℝ)
      have hθ : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
      have h1 := pieces_card (J := J) hd hP hθ hθ1 l j
      have h2 : θ ^ l ≤ (d : ℝ) ^ (-(1999 / 1000) : ℝ) := by
        refine (pow_le_pow_of_le_one hθ hθ1 hl3).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
        norm_num
      have h3 : Real.exp (-(d * θ ^ 2 / 2)) ≤ (d : ℝ) ^ (-(1999 / 1000) : ℝ) := by
        refine le_trans (le_of_eq ?_) e2
        congr 2
        have : (d : ℝ) * θ ^ 2 = (d : ℝ) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
          nth_rw 1 [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_add hdr]
          norm_num
        rw [this]
        ring
      have h5 : θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)) ≤ (2 * k + 2) * (d : ℝ) ^ (-(1999 / 1000) : ℝ) := by
        have : (l : ℝ) ≤ k := by exact_mod_cast hlk
        have h6 : 2 * (l : ℝ) * Real.exp (-(d * θ ^ 2 / 2)) ≤ 2 * k * (d : ℝ) ^ (-(1999 / 1000) : ℝ) := by gcongr
        have h7 : 0 ≤ (d : ℝ) ^ (-(1999 / 1000) : ℝ) := by positivity
        linarith
      calc _ ≤ (l + j).choose j * (d ^ l * 2 ^ d * (θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)))) * (K / d) ^ l := by gcongr
        _ = (l + j).choose j * (2 ^ d * (θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)))) * K ^ l := by
          rw [div_pow]; field_simp
        _ ≤ 4 ^ k * (2 ^ d * ((2 * k + 2) * (d : ℝ) ^ (-(1999 / 1000) : ℝ))) * K ^ k := by gcongr
        _ = _ := by simp only [c, A]; ring
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [pieces_short_empty hl3, card_empty, Nat.cast_zero, zero_mul]
        positivity
      have h1 := pieces_card_jump (J := J) hd hP l j hj
      have h2 : (d : ℝ) ^ l = d ^ (l - 1) * d := by rw [← pow_succ]; congr 1; omega
      calc _ ≤ (l + j).choose j * (J.card * (d : ℝ) ^ (l - 1)) * (K / d) ^ l := by gcongr
        _ = (l + j).choose j * (J.card / d) * K ^ l := by rw [div_pow, h2]; field_simp
        _ ≤ 4 ^ k * (2 * 2 ^ d * (d : ℝ) ^ (-(999 / 1000) : ℝ) / d) * K ^ k := by gcongr
        _ = 4 ^ k * K ^ k * 2 * (2 ^ d * ((d : ℝ) ^ (-(999 / 1000) : ℝ) / d)) := by ring
        _ = 4 ^ k * K ^ k * 2 * A := by
          congr 2
          nth_rw 2 [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_sub hdr]
          norm_num
        _ ≤ c * A := by
          refine mul_le_mul_of_nonneg_right ?_ hA
          simp only [c]
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          gcongr
          linarith
  refine (sum_le_card_nsmul _ _ _ key).trans ?_
  rw [nsmul_eq_mul]
  calc _ ≤ ((k : ℝ) + 1) ^ 2 * (c * A) := mul_le_mul_of_nonneg_right (Ishort_card k) (mul_nonneg hc hA)
    _ = 2 ^ d * ((k + 1) ^ 2 * c * (d : ℝ) ^ (-(1999 / 1000) : ℝ)) := by simp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e1 hV.le

/-- Marked short cycles, with the mark in a given set. -/
theorem marked_weight (k : ℕ) {K : ℝ} (hK : 1 ≤ K) (hd : 0 < d) (hP : Jumps J P) (F : Finset (V d × Fin d)) :
    ∑ q ∈ Ishort k, ((marked J P F q.1 q.2).card : ℝ) * (K / d) ^ q.1 ≤ (k + 1) ^ 2 * (4 * K) ^ k * (F.card / d ^ 2) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ q ∈ Ishort k, ((marked J P F q.1 q.2).card : ℝ) * (K / d) ^ q.1 ≤ (4 * K) ^ k * (F.card / d ^ 2) := by
    rintro ⟨l, j⟩ hq
    obtain ⟨hq, hjl⟩ := mem_filter.mp hq
    obtain ⟨hl, -⟩ := mem_product.mp hq
    obtain ⟨hl2, hlk⟩ := mem_Icc.mp hl
    simp only at hjl hl2 hlk ⊢
    have h4 : ((l + j).choose j : ℝ) ≤ 4 ^ k := (choose_le l j hjl).trans (pow_le_pow_right₀ (by norm_num) hlk)
    have hKl : K ^ l ≤ K ^ k := pow_le_pow_right₀ hK hlk
    have h1 := marked_card (J := J) hd hP F l j
    have h2 : (d : ℝ) ^ l = d ^ (l - 2) * d ^ 2 := by rw [← pow_add]; congr 1; omega
    calc _ ≤ (l + j).choose j * (F.card * (d : ℝ) ^ (l - 2)) * (K / d) ^ l := by gcongr
      _ = (l + j).choose j * K ^ l * (F.card / d ^ 2) := by rw [div_pow, h2]; field_simp
      _ ≤ 4 ^ k * K ^ k * (F.card / d ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]
  refine (sum_le_card_nsmul _ _ _ key).trans ?_
  rw [nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (Ishort_card k) (by positivity)

/-! ### Intermediate cycles -/

/-- Intermediate cycles. -/
def Iinter (k : ℕ) (γ : ℝ) (d : ℕ) : Finset (ℕ × ℕ) :=
  (range (d + 1) ×ˢ range (d + 1)).filter fun q => q.2 ≤ q.1 ∧ k < q.1 ∧ (q.1 : ℝ) ≤ γ * d

lemma two_mul_le_two_pow (l : ℕ) : 2 * (l : ℝ) ≤ 2 ^ l := by
  have h : 2 * l ≤ 2 ^ l := by
    cases l with
    | zero => simp
    | succ n => rw [pow_succ', ]; exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
  exact_mod_cast h

/-- The total weight of the intermediate cycles. -/
theorem inter_weight {K : ℝ} (hK : 1 ≤ K) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (J : Finset (V d)) (P : SimpleGraph (V d)), Jumps J P →
    ∑ q ∈ Iinter 4000 γ d, ((pieces J P q.1 q.2).card : ℝ) * (K / d) ^ q.1 ≤ 2 ^ d * (d : ℝ) ^ (-1900 : ℝ) := by
  set a : ℝ := 16 * K
  have ha : 16 ≤ a := by simp only [a]; linarith
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  set θ₀ : ℝ := (a * Real.exp 1)⁻¹
  have hθ₀ : 0 < θ₀ := by positivity
  have hθ₁ : θ₀ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  set γ : ℝ := min 1 (θ₀ ^ 2 / (4 * Real.log a))
  have hγ : 0 < γ := lt_min one_pos (by positivity)
  refine ⟨γ, hγ, min_le_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ev_const (a := -(49 / 100)) (b := -(48 / 100)) a (by norm_num),
    ev_exp (a := 1 / 50) (c := 1 / 4) (-1910) (by norm_num) (by norm_num),
    ev_const (a := 1 / 100) (b := 1 / 50) (4 * Real.log a) (by norm_num),
    ev_exp (a := 1 / 100) (c := 1) (-1910) (by norm_num) (by norm_num),
    ev_exp (a := 1) (c := θ₀ ^ 2 / 4) (-1910) (by norm_num) (by positivity),
    ev_large 8 (b := 1) (by norm_num)] with d hd e1 e2 e3 e4 e5 e6
  intro J P hP
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.rpow_one] at e5 e6
  have term (l j : ℕ) (hjl : j ≤ l) (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
      ((pieces J P l j).card : ℝ) * (K / d) ^ l ≤ 2 ^ d * ((a * θ) ^ l + a ^ l * Real.exp (-(d * θ ^ 2 / 2))) := by
    have h1 := pieces_card (J := J) hd hP hθ hθ1 l j
    have h4 := choose_le l j hjl
    have hKl : 0 ≤ K ^ l := by positivity
    calc _ ≤ (l + j).choose j * (d ^ l * 2 ^ d * (θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)))) * (K / d) ^ l := by gcongr
      _ = (l + j).choose j * (2 ^ d * (θ ^ l + 2 * l * Real.exp (-(d * θ ^ 2 / 2)))) * K ^ l := by
        rw [div_pow]; field_simp
      _ ≤ 4 ^ l * (2 ^ d * (θ ^ l + 2 ^ l * Real.exp (-(d * θ ^ 2 / 2)))) * K ^ l := by
        gcongr
        exact two_mul_le_two_pow l
      _ = 2 ^ d * ((4 * K * θ) ^ l + (8 * K) ^ l * Real.exp (-(d * θ ^ 2 / 2))) := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num]
        simp only [mul_pow]
        ring
      _ ≤ _ := by
        have hK0 : 0 ≤ K := by linarith
        gcongr <;> simp only [a] <;> linarith
  have key : ∀ q ∈ Iinter 4000 γ d, ((pieces J P q.1 q.2).card : ℝ) * (K / d) ^ q.1 ≤
      2 ^ d * (2 * (d : ℝ) ^ (-1910 : ℝ)) := by
    rintro ⟨l, j⟩ hq
    obtain ⟨-, hjl, hkl, hlγ⟩ := mem_filter.mp hq
    simp only at hjl hkl hlγ ⊢
    rw [two_mul]
    rcases le_or_gt (l : ℝ) ((d : ℝ) ^ (1 / 100 : ℝ)) with hl | hl
    · refine (term l j hjl ((d : ℝ) ^ (-(49 / 100) : ℝ)) (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num))).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · refine (pow_le_pow_left₀ (by positivity) e1 l).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
        refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
        have : (4000 : ℝ) ≤ l := by exact_mod_cast hkl.le
        linarith
      · refine le_trans ?_ e2
        have h1 : (d : ℝ) * ((d : ℝ) ^ (-(49 / 100) : ℝ)) ^ 2 = (d : ℝ) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdr.le]
          nth_rw 1 [← Real.rpow_one (d : ℝ)]
          rw [← Real.rpow_add hdr]
          norm_num
        rw [h1, ← Real.exp_log (pow_pos ha0 l), ← Real.exp_add, Real.log_pow]
        apply Real.exp_le_exp.mpr
        have : (l : ℝ) * Real.log a ≤ (d : ℝ) ^ (1 / 100 : ℝ) * Real.log a := by gcongr
        linarith
    · refine (term l j hjl θ₀ hθ₀.le hθ₁).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · refine le_trans ?_ e4
        have h1 : a * θ₀ = Real.exp (-1) := by
          simp only [θ₀]
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul, Real.exp_neg]
        rw [h1, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        linarith
      · refine le_trans ?_ e5
        rw [← Real.exp_log (pow_pos ha0 l), ← Real.exp_add, Real.log_pow]
        apply Real.exp_le_exp.mpr
        have h1 : (l : ℝ) * Real.log a ≤ θ₀ ^ 2 / 4 * d := by
          have h2 : γ * Real.log a ≤ θ₀ ^ 2 / 4 := by
            have h3 : γ ≤ θ₀ ^ 2 / (4 * Real.log a) := min_le_right _ _
            rw [le_div_iff₀ (by positivity)] at h3
            linarith
          calc (l : ℝ) * Real.log a ≤ γ * d * Real.log a := by gcongr
            _ = γ * Real.log a * d := by ring
            _ ≤ _ := by gcongr
        linarith
  refine (sum_le_card_nsmul _ _ _ key).trans ?_
  have hcard : ((Iinter 4000 γ d).card : ℝ) ≤ (d + 1) ^ 2 := by
    have h := card_filter_le (range (d + 1) ×ˢ range (d + 1)) (fun q : ℕ × ℕ => q.2 ≤ q.1 ∧ 4000 < q.1 ∧ (q.1 : ℝ) ≤ γ * d)
    rw [card_product, card_range, ← pow_two] at h
    exact_mod_cast h
  rw [nsmul_eq_mul]
  calc _ ≤ ((d : ℝ) + 1) ^ 2 * (2 ^ d * (2 * (d : ℝ) ^ (-1910 : ℝ))) := by gcongr
    _ ≤ (d * d) ^ 2 * (2 ^ d * (d * (d : ℝ) ^ (-1910 : ℝ))) := by gcongr <;> nlinarith
    _ = 2 ^ d * ((d : ℝ) ^ (5 : ℝ) * (d : ℝ) ^ (-1910 : ℝ)) := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ _ := by
      rw [← Real.rpow_add hdr]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by positivity)

/-! ### Long cycles -/

/-- Long cycles, not too long and with few jumps. -/
def Ilong (γ : ℝ) (d : ℕ) : Finset (ℕ × ℕ) :=
  (range (d ^ 2 + 1) ×ˢ range (d + 1)).filter fun q =>
    γ * d < q.1 ∧ (q.1 : ℝ) ≤ (d : ℝ) ^ (23 / 20 : ℝ) ∧ (q.2 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ)

/-- The total weight of the long cycles is exponentially small. -/
theorem long_weight {γ : ℝ} (hγ : 0 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (J : Finset (V d)) (P : SimpleGraph (V d)), Jumps J P →
    ∑ q ∈ Ilong γ d, ((pieces J P q.1 q.2).card : ℝ) * (1 / d) ^ q.1 ≤ 2 ^ d * Real.exp (-(c * d)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₀ : ℝ := min (γ * Real.log 2) (1 / 8)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by norm_num)
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, ev_log 1 (a := 1 / 4) (b := 1) (16 / c₀) (by norm_num),
    ev_log 1 (a := 0) (b := 1) (40 / c₀) (by norm_num),
    ev_const (a := 1 / 4) (b := 23 / 20) 1 (by norm_num), ev_const (a := 23 / 20) (b := 2) 4 (by norm_num)] with d hd e1 e2 e3 e4
  intro J P hP
  have hd0 : 0 < d := by omega
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set L := Real.log d
  have hL : 0 ≤ L := Real.log_nonneg hd1
  have hdL : (d : ℝ) = Real.exp L := (Real.exp_log hdr).symm
  rw [Real.rpow_one, pow_one, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hc₀] at e1 e2
  rw [Real.rpow_zero, mul_one] at e2
  rw [Real.rpow_two] at e4
  have key : ∀ q ∈ Ilong γ d, ((pieces J P q.1 q.2).card : ℝ) * (1 / d) ^ q.1 ≤
      2 ^ d * (d ^ 4 * Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L - c₀ * d)) := by
    rintro ⟨l, j⟩ hq
    obtain ⟨-, hγl, hl, hj⟩ := mem_filter.mp hq
    simp only at hγl hl hj ⊢
    have h1 := pieces_card (J := J) hd0 hP (θ := 1 / 2) (by norm_num) (by norm_num) l j
    have h2 : ((l + j).choose j : ℝ) ≤ Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L) := by
      have h3 : ((l + j).choose j : ℝ) ≤ ((l : ℝ) + j) ^ j := by exact_mod_cast Nat.choose_le_pow (l + j) j
      have h4 : (l : ℝ) + j ≤ d ^ 2 := by linarith
      calc _ ≤ ((l : ℝ) + j) ^ j := h3
        _ ≤ ((d : ℝ) ^ 2) ^ j := by gcongr
        _ = Real.exp (2 * j * L) := by
          rw [← pow_mul]
          nth_rw 1 [hdL]
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          gcongr
    have h5 : (1 / 2 : ℝ) ^ l ≤ Real.exp (-(c₀ * d)) := by
      rw [← Real.exp_log (show (0 : ℝ) < (1 / 2) ^ l by positivity), Real.log_pow, one_div, Real.log_inv]
      apply Real.exp_le_exp.mpr
      have h6 : c₀ * d ≤ γ * Real.log 2 * d := by gcongr; exact min_le_left _ _
      have h7 : γ * d * Real.log 2 ≤ l * Real.log 2 := by gcongr
      linarith
    have h6 : Real.exp (-(d * (1 / 2) ^ 2 / 2)) ≤ Real.exp (-(c₀ * d)) := by
      apply Real.exp_le_exp.mpr
      have h6 : c₀ * d ≤ 1 / 8 * d := by gcongr; exact min_le_right _ _
      linarith
    have h7 : (l : ℝ) ≤ d ^ 2 := by
      have : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith [show (0 : ℝ) ≤ (d : ℝ) ^ (23 / 20 : ℝ) by positivity]
    calc _ ≤ (l + j).choose j * (d ^ l * 2 ^ d * ((1 / 2) ^ l + 2 * l * Real.exp (-(d * (1 / 2) ^ 2 / 2)))) * (1 / d) ^ l := by
          gcongr
      _ = (l + j).choose j * (2 ^ d * ((1 / 2) ^ l + 2 * l * Real.exp (-(d * (1 / 2) ^ 2 / 2)))) := by
        have h8 : (d : ℝ) ^ l * (1 / d) ^ l = 1 := by rw [← mul_pow, mul_one_div_cancel hdr.ne', one_pow]
        calc _ = (l + j).choose j * (2 ^ d * ((1 / 2) ^ l + 2 * l * Real.exp (-(d * (1 / 2) ^ 2 / 2)))) *
            ((d : ℝ) ^ l * (1 / d) ^ l) := by ring
          _ = _ := by rw [h8, mul_one]
      _ ≤ Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L) * (2 ^ d * (Real.exp (-(c₀ * d)) + 2 * d ^ 2 * Real.exp (-(c₀ * d)))) := by
        gcongr
      _ = 2 ^ d * ((1 + 2 * d ^ 2) * (Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L) * Real.exp (-(c₀ * d)))) := by ring
      _ ≤ 2 ^ d * (d ^ 4 * (Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L) * Real.exp (-(c₀ * d)))) := by
        gcongr
        nlinarith [pow_le_pow_left₀ (by norm_num) hd2 2, sq_nonneg ((d : ℝ) ^ 2 - 1)]
      _ = _ := by rw [← Real.exp_add]; rfl
  refine (sum_le_card_nsmul _ _ _ key).trans ?_
  have hcard : ((Ilong γ d).card : ℝ) ≤ d ^ 5 := by
    have h := card_filter_le (range (d ^ 2 + 1) ×ˢ range (d + 1)) (fun q : ℕ × ℕ => γ * d < q.1 ∧
      (q.1 : ℝ) ≤ (d : ℝ) ^ (23 / 20 : ℝ) ∧ (q.2 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ))
    rw [card_product, card_range, card_range] at h
    have h' : (d ^ 2 + 1) * (d + 1) ≤ d ^ 5 := by
      calc (d ^ 2 + 1) * (d + 1) ≤ (d ^ 2 * d) * (d * d) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
        _ = d ^ 5 := by ring
    exact_mod_cast h.trans h'
  rw [nsmul_eq_mul]
  calc _ ≤ (d : ℝ) ^ 5 * (2 ^ d * (d ^ 4 * Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L - c₀ * d))) := by gcongr
    _ = 2 ^ d * (d ^ 9 * Real.exp (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L - c₀ * d)) := by ring
    _ = 2 ^ d * Real.exp (9 * L + (2 * (d : ℝ) ^ (1 / 4 : ℝ) * L - c₀ * d)) := by
      rw [Real.exp_add (9 * L)]
      congr 2
      nth_rw 1 [hdL]
      rw [← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith

end GrayFine.Cycles
