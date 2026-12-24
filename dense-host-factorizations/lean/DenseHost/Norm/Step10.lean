module

public import DenseHost.Norm.Exceptional
public import DenseHost.Existence.Main

@[expose] public section

/-!
# Proposition 10.2 (`Section10`), from `Section5` and `Section9'`
-/

namespace DenseHost

open Finset Filter Matrix OneFactorizations OneFactorizations.Sequential DenseHost.Reference DenseHost.Exceptional
open scoped Classical Topology Nat

noncomputable section

namespace Exceptional

lemma abs_exp_sub_one_le' (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h))]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linear_combination h1
  · rw [abs_of_neg h, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 h.le))]
    have h1 := Real.add_one_le_exp x
    have h2 : -x * 1 ≤ -x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) (by linarith)
    linarith

/-- The averaging step: a good part close to the reference and a bad part of small mass. -/
lemma average_step {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (z : α → ℝ) (hz : ∀ x, 0 ≤ z x)
    {r η ν m : ℝ} (hr : 0 < r) (hs : 0 < S.card) (hm : 0 ≤ m)
    (hη : ∑ x ∈ S.filter (fun x => ¬P x), |z x / r - 1| ≤ η * S.card)
    (hν : ((S.filter P).card : ℝ) ≤ ν * S.card)
    (hn : ∑ x ∈ S.filter P, z x ≤ m * ∑ x ∈ S, z x) (hsmall : η + ν + m ≤ 1 / 8) :
    (∑ x ∈ S, |z x / ((∑ y ∈ S, z y) / S.card) - 1|) / S.card + |(∑ y ∈ S, z y) / S.card / r - 1| ≤
      8 * (η + ν + m) := by
  have hsr : (0 : ℝ) < S.card := by exact_mod_cast hs
  set good := S.filter (fun x => ¬P x) with hgood
  set bad := S.filter P with hbad
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((sum_nonneg fun _ _ => abs_nonneg _).trans hη) hsr
  have hν0 : 0 ≤ ν := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hν) hsr
  have hsplit : ∀ f : α → ℝ, ∑ x ∈ S, f x = ∑ x ∈ bad, f x + ∑ x ∈ good, f x := fun f =>
    (sum_filter_add_sum_filter_not S P f).symm
  have hcard : (good.card : ℝ) = S.card - bad.card := by
    have h := hsplit (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (∑ x ∈ good, z x) / (S.card * r) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (∑ x ∈ bad, z x) / (S.card * r) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (∑ y ∈ S, z y) / S.card / r := ⟨_, rfl⟩
  have hWGB : W = G + B := by rw [hW, hG, hB, hsplit z, div_div]; ring
  have hB0 : 0 ≤ B := hB ▸ div_nonneg (sum_nonneg fun _ _ => hz _) (by positivity)
  have hBW : B ≤ m * W := by
    rw [hB, hW, div_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have hGν : |G - good.card / S.card| ≤ η := by
    have e : G - good.card / S.card = (∑ x ∈ good, (z x / r - 1)) / S.card := by
      rw [hG, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, sub_div, div_div, mul_comm r]
    rw [e, abs_div, abs_of_pos hsr, div_le_iff₀ hsr]
    exact (abs_sum_le_sum_abs _ _).trans hη
  have hgc1 : (good.card : ℝ) / S.card ≤ 1 := by
    rw [div_le_one hsr, hcard]; linarith [Nat.cast_nonneg (α := ℝ) bad.card]
  have hgc2 : 1 - ν ≤ (good.card : ℝ) / S.card := by
    rw [le_div_iff₀ hsr, hcard]; linarith
  rw [abs_le] at hGν
  have hG1 : 1 - ν - η ≤ G := by linarith [hGν.1]
  have hG2 : G ≤ 1 + η := by linarith [hGν.2]
  have hm8 : m ≤ 1 / 8 := by linarith
  have hW1 : 7 / 8 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hW2 : W ≤ 9 / 7 := by
    have h1 : B ≤ 1 / 8 * W := hBW.trans (mul_le_mul_of_nonneg_right hm8 hW0.le)
    linarith
  have hmW : m * W ≤ m * (9 / 7) := mul_le_mul_of_nonneg_left hW2 hm
  have hτ : |W - 1| ≤ η + ν + 2 * m := by
    rw [abs_le]; constructor <;> linarith
  have hzs : (∑ y ∈ S, z y) / S.card = W * r := by rw [hW]; field_simp
  have hzs0 : 0 < W * r := mul_pos hW0 hr
  have hg : ∑ x ∈ good, |z x / (W * r) - 1| ≤ 8 / 7 * (η * S.card + (η + ν + 2 * m) * S.card) := by
    have h1 : ∀ x ∈ good, |z x / (W * r) - 1| ≤ 8 / 7 * (|z x / r - 1| + (η + ν + 2 * m)) := by
      intro x _
      have e : z x / (W * r) - 1 = ((z x / r - 1) - (W - 1)) / W := by field_simp; ring
      rw [e, abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
      refine (abs_sub _ _).trans ((add_le_add le_rfl hτ).trans ?_)
      have h0 : 0 ≤ |z x / r - 1| + (η + ν + 2 * m) := add_nonneg (abs_nonneg _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hW1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) h0)
      linear_combination h2
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add hη ?_) (by norm_num)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact_mod_cast card_filter_le _ _
  have hb : ∑ x ∈ bad, |z x / (W * r) - 1| ≤ m * S.card + ν * S.card := by
    have h1 : ∀ x ∈ bad, |z x / (W * r) - 1| ≤ z x / (W * r) + 1 := by
      intro x _
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (div_nonneg (hz x) hzs0.le), abs_one]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
    refine add_le_add ?_ hν
    rw [div_le_iff₀ hzs0]
    refine hn.trans_eq ?_
    rw [← hzs, mul_assoc, mul_div_cancel₀ _ hsr.ne']
  rw [hzs, mul_div_cancel_right₀ _ hr.ne']
  have h1 : (∑ x ∈ S, |z x / (W * r) - 1|) / S.card ≤
      8 / 7 * (η + (η + ν + 2 * m)) + (m + ν) := by
    rw [div_le_iff₀ hsr, hsplit]
    linear_combination hg + hb
  linarith

/-- By Section 8, the factors which are exceptional for `c2 = 1` are few, also in number. -/
lemma exc_fraction {n g j L m : ℕ} (G : SimpleGraph (Fin (2 * n))) (hjr : (1 : ℝ) ≤ j)
    (hsr : (0 : ℝ) < (factors G j).card) {ω C8 ρ : ℝ} (hmω : 2 ≤ ω * m)
    (h8'' : ∑ H ∈ factors G j, Real.exp (1 * (j : ℝ) ^ (1 + ω) * Dev L G g j H) ≤ |C8| * (factors G j).card)
    (h1 : ∀ H ∈ factors G j, Dev L G g j H ≤ 1 / j → opNorm (centred H j) ≤ (j : ℝ) ^ (-ρ)) :
    ((((factors G j).filter fun H =>
        1 < Dev L G g j H ∨ 3 * (j : ℝ) ^ (-ρ) < opNorm (centred H j)).card : ℝ)) ≤
      |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ * (factors G j).card := by
  have hjr0 : (0 : ℝ) < j := by linarith
  have hsub : (factors G j).filter (fun H =>
      1 < Dev L G g j H ∨ 3 * (j : ℝ) ^ (-ρ) < opNorm (centred H j)) ⊆ (factors G j).filter fun H => 1 / (j : ℝ) < Dev L G g j H := by
    intro H hH
    obtain ⟨h1', h2⟩ := mem_filter.1 hH
    refine mem_filter.2 ⟨h1', ?_⟩
    by_contra hcon
    have hD : Dev L G g j H ≤ 1 := (not_lt.1 hcon).trans (by rw [div_le_one hjr0]; exact hjr)
    rcases h2 with h2 | h2
    · linarith
    have h3' := h1 H h1' (not_lt.1 hcon)
    have h4 : (0 : ℝ) ≤ (j : ℝ) ^ (-ρ) := Real.rpow_nonneg hjr0.le _
    linarith
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
  have h2 : ((((factors G j).filter fun H => 1 / (j : ℝ) < Dev L G g j H).card : ℝ)) *
      Real.exp ((j : ℝ) ^ ω) ≤ |C8| * (factors G j).card := by
    refine le_trans ?_ h8''
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun H hH => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    refine Real.exp_le_exp.2 ?_
    have hd := (mem_filter.1 hH).2
    rw [one_mul, Real.rpow_add hjr0, Real.rpow_one]
    have h2 := mul_le_mul_of_nonneg_left hd.le (mul_nonneg hjr0.le (Real.rpow_nonneg hjr0.le ω))
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have h3' := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-((j : ℝ) ^ ω))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3'
  refine h3'.trans ?_
  have h5' : Real.exp (-((j : ℝ) ^ ω)) ≤ m ! * ((j : ℝ) ^ 2)⁻¹ := by
    have h6 := Real.pow_div_factorial_le_exp ((j : ℝ) ^ ω) (Real.rpow_nonneg hjr0.le _) m
    have h7 : (j : ℝ) ^ 2 ≤ ((j : ℝ) ^ ω) ^ m := by
      rw [← Real.rpow_natCast ((j : ℝ) ^ ω), ← Real.rpow_mul hjr0.le, ← Real.rpow_natCast (j : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hjr (by exact_mod_cast hmω)
    have hm0 : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    have h8 : (j : ℝ) ^ 2 ≤ m ! * Real.exp ((j : ℝ) ^ ω) := by
      rw [div_le_iff₀ hm0, mul_comm] at h6
      exact h7.trans h6
    rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hjr0 2),
      one_mul]
    exact h8
  calc |C8| * ((factors G j).card : ℝ) * Real.exp (-((j : ℝ) ^ ω))
      ≤ |C8| * ((factors G j).card : ℝ) * (m ! * ((j : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h5' (mul_nonneg (abs_nonneg _) hsr.le)
    _ = |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ * (factors G j).card := by ring

end Exceptional

set_option maxHeartbeats 1000000 in
/-- **Proposition 10.2**. -/
theorem section10 (h5 : Section5) (h9 : Section9') : Section10 := by
  intro ε hε c₀ hc δ hδ hδ'
  obtain ⟨ρ0, hρ00, -, -, l, hex⟩ := exceptional h5 c₀ hc δ hδ hδ'
  obtain ⟨ρ, hρ, hρρ, L, hlL, C, hC, ⟨n4, h1⟩, -, h3⟩ := h9 c₀ hc δ hδ hδ' ρ0 hρ00 l
  obtain ⟨Cx, hCx, n2, hex⟩ := hex ρ hρ hρρ L hlL 1 one_pos
  obtain ⟨ω, hω, h8⟩ := section8 L c₀ hc δ hδ hδ'
  obtain ⟨C8, j8, n8, h8⟩ := h8 1
  obtain ⟨C7, n7, h7⟩ := Existence.section7aWeak c₀ hc δ hδ hδ'
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈2 / ω⌉₊ := ⟨_, rfl⟩
  have hmω : 2 ≤ ω * m := by
    have := Nat.le_ceil (2 / ω)
    rw [← hmdef, div_le_iff₀ hω] at this
    linarith
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 = Real.exp (1 + C) * (1 + C * |C8|) + |C8| * m ! + Cx := ⟨_, rfl⟩
  have hmf : (0 : ℝ) ≤ |C8| * m ! := by positivity
  have hE1 : 1 ≤ Real.exp (1 + C) := Real.one_le_exp (by linarith)
  have hA01 : 1 ≤ A0 := by
    have h1 : 1 ≤ Real.exp (1 + C) * (1 + C * |C8|) :=
      one_le_mul_of_one_le_of_one_le hE1 (le_add_of_nonneg_right (mul_nonneg hC (abs_nonneg _)))
    rw [hA0def]; linarith
  have hA00 : 0 < A0 := by linarith
  obtain ⟨ε1, hε1def⟩ : ∃ ε1 : ℝ, ε1 = min ε 1 / (16 * A0) := ⟨_, rfl⟩
  have hε10 : 0 < ε1 := hε1def ▸ div_pos (lt_min hε one_pos) (by linarith)
  have hε1A : ε1 * (16 * A0) = min ε 1 := by rw [hε1def]; field_simp
  have hε11 : ε1 ≤ 1 / 16 := by
    have h1 : ε1 * 16 ≤ ε1 * (16 * A0) := mul_le_mul_of_nonneg_left (by linarith) hε10.le
    linarith [min_le_right ε 1]
  obtain ⟨n3, h3⟩ := h3 ε1 hε10
  -- the error terms
  obtain ⟨b, hb⟩ : ∃ f : ℕ → ℝ, f = fun j : ℕ => ((j : ℝ)) ^ (-(1 + ω)) + ((j : ℝ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hbsum : Summable b := by
    rw [hb]
    exact (Real.summable_nat_rpow.2 (by linarith)).add (Real.summable_nat_pow_inv.2 (by norm_num))
  have hb0 : ∀ k, 0 ≤ b k := fun k => by rw [hb]; positivity
  have hκ : 0 < kap δ := by unfold kap; positivity
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp only [id_eq]; omega) tendsto_id)
  have hbt : Tendsto (fun n : ℕ => blk δ n) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hκ).comp hNt)
  have hT : Tendsto (fun n : ℕ => (∑' k, b (k + blk δ n)) + (((2 * n : ℕ) : ℝ) ^ 3)⁻¹) atTop (𝓝 0) := by
    have t1 := (tendsto_sum_nat_add b).comp hbt
    have t2 : Tendsto (fun n : ℕ => (((2 * n : ℕ) : ℝ) ^ 3)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (n := 3) (by norm_num)).comp hNt).inv_tendsto_atTop
    have := t1.add t2
    rwa [add_zero] at this
  have hev : ∀ᶠ n : ℕ in atTop, (0 < n ∧ n2 ≤ n ∧ n3 ≤ n ∧ n4 ≤ n ∧ n7 ≤ n ∧ n8 ≤ n) ∧ j8 ≤ blk δ n ∧ 1 ≤ blk δ n ∧
      (∑' k, b (k + blk δ n)) + (((2 * n : ℕ) : ℝ) ^ 3)⁻¹ ≤ ε1 :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop n2).and ((eventually_ge_atTop n3).and
      ((eventually_ge_atTop n4).and ((eventually_ge_atTop n7).and (eventually_ge_atTop n8)))))).and
      ((hbt.eventually_ge_atTop j8).and ((hbt.eventually_ge_atTop 1).and (hT.eventually_le_const hε10)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine ⟨n₀, fun n hn g G hG => ?_⟩
  obtain ⟨⟨hnpos, hn2, hn3, hn4, hn7, hn8⟩, hj8, hb1, hTn⟩ := hn₀ n hn
  have hNr : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hN1r : (1 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  obtain ⟨hg1, hgN⟩ := host_degree hc hnpos hG
  have hpos : ∀ j ≤ g, 0 < (factors G j).card := by
    intro j hj
    have h := h7 n hn7 g G hG j hj
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, zero_mul] at h
    exact absurd h (not_le.2 (Real.exp_pos _))
  refine ⟨hpos, ?_⟩
  obtain ⟨e, he0, hesum, he⟩ := h3 n hn3 g G hG
  have hN4 : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ := by positivity
  have hN3 : (0 : ℝ) ≤ (((2 * n : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
  have htail : ∑ j ∈ Icc (blk δ n) g, b j ≤ ∑' k, b (k + blk δ n) := tail_bound b hbsum hb0 _ _
  have htail0 : 0 ≤ ∑' k, b (k + blk δ n) := tsum_nonneg fun k => hb0 _
  have hcardN : ∑ _j ∈ Icc (blk δ n) g, (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ ≤ (((2 * n : ℕ) : ℝ) ^ 3)⁻¹ := by
    rw [sum_const, nsmul_eq_mul]
    have h1 : ((Icc (blk δ n) g).card : ℝ) ≤ (2 * n : ℕ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show g + 1 - blk δ n ≤ 2 * n by omega)
    refine (mul_le_mul_of_nonneg_right h1 hN4).trans_eq ?_
    rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul]
  have hterm : ∀ j ∈ Icc (blk δ n) g,
      Enu G j (fun H => |(Z H : ℝ) / Enu G j (fun H => (Z H : ℝ)) - 1|) +
          |Enu G j (fun H => (Z H : ℝ)) / rref n g G j - 1| ≤
        8 * A0 * (e j + b j + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) := by
    intro j hj
    obtain ⟨hbj, hjg⟩ := mem_Icc.1 hj
    have hj1 : 1 ≤ j := hb1.trans hbj
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjr0 : (0 : ℝ) < j := by linarith
    have hs := hpos j hjg
    have hsr : (0 : ℝ) < (factors G j).card := by exact_mod_cast hs
    have hr : 0 < rref n g G j := by
      unfold rref
      exact mul_pos (zbar_pos hnpos hj1 (by omega)) (Real.exp_pos _)
    have hej : e j ≤ ε1 := (single_le_sum (fun k _ => he0 k) hj).trans hesum
    have hbj' : b j + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ ≤ ε1 := by
      refine le_trans (add_le_add ((single_le_sum (fun k _ => hb0 k) hj).trans htail) ?_) hTn
      exact inv_anti₀ (pow_pos hNr 3) (pow_le_pow_right₀ hN1r (by omega))
    set exc : SimpleGraph (Fin (2 * n)) → Prop := fun H =>
      1 < Dev L G g j H ∨ 3 * (j : ℝ) ^ (-ρ) < opNorm (centred H j) with hexc
    have hD0 : ∀ H, 0 ≤ Dev L G g j H := fun H => sum_nonneg fun _ _ => abs_nonneg _
    -- Section 8
    have h8' := h8 n hn8 g G hG j (hj8.trans hbj) hjg
    unfold Enu at h8'
    rw [div_le_iff₀ hsr] at h8'
    have h8'' := h8'.trans (mul_le_mul_of_nonneg_right (le_abs_self C8) hsr.le)
    have hDsum : ∑ H ∈ factors G j, Dev L G g j H ≤ |C8| * (j : ℝ) ^ (-(1 + ω)) * (factors G j).card := by
      have h1 : ∀ H ∈ factors G j, Dev L G g j H ≤
          (j : ℝ) ^ (-(1 + ω)) * Real.exp (1 * (j : ℝ) ^ (1 + ω) * Dev L G g j H) := by
        intro H _
        rw [Real.rpow_neg hjr0.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hjr0 _), one_mul, mul_comm]
        linarith [Real.add_one_le_exp ((j : ℝ) ^ (1 + ω) * Dev L G g j H)]
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h8'' (Real.rpow_nonneg hjr0.le _)).trans_eq (by ring)
    have hexp : ((((factors G j).filter exc).card : ℝ)) ≤ |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ * (factors G j).card := by
      have h := exc_fraction (m := m) (ρ := ρ) (C8 := C8) G hjr hsr hmω h8'' (h1 n hn4 g G hG j hbj hjg)
      convert h
    have hmass := hex n hn2 g G hG j hbj hjg
    -- the good part
    have hgood : ∑ H ∈ (factors G j).filter (fun H => ¬exc H), |(Z H : ℝ) / rref n g G j - 1| ≤
        (Real.exp (1 + C) * (e j + C * |C8| * (j : ℝ) ^ (-(1 + ω)))) * (factors G j).card := by
      have h1 : ∀ H ∈ (factors G j).filter (fun H => ¬exc H), |(Z H : ℝ) / rref n g G j - 1| ≤
          Real.exp (1 + C) * (e j + C * Dev L G g j H) := by
        intro H hH
        obtain ⟨hHS, hne⟩ := mem_filter.1 hH
        rw [hexc] at hne
        have hD : Dev L G g j H ≤ 1 := not_lt.1 fun h => hne (Or.inl h)
        have hnm : opNorm (centred H j) ≤ 3 * (j : ℝ) ^ (-ρ) := not_lt.1 fun h => hne (Or.inr h)
        obtain ⟨hZ, hlog⟩ := he j hbj hjg H hHS hnm
        have hZr : (0 : ℝ) < (Z H : ℝ) / rref n g G j := div_pos (by exact_mod_cast hZ) hr
        have hX : |Real.log ((Z H : ℝ) / rref n g G j)| ≤ 1 + C := by
          refine hlog.trans (add_le_add (by linarith) ?_)
          exact mul_le_of_le_one_right hC hD
        have h2 := abs_exp_sub_one_le' (Real.log ((Z H : ℝ) / rref n g G j))
        rw [Real.exp_log hZr] at h2
        refine h2.trans ?_
        rw [mul_comm]
        exact mul_le_mul (Real.exp_le_exp.2 hX) hlog (abs_nonneg _) (Real.exp_pos _).le
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, add_mul, mul_comm (e j)]
      refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (he0 j)) ?_
      rw [mul_assoc C, mul_assoc C]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun H _ _ => hD0 H).trans hDsum) hC
    have hpω : 0 ≤ (j : ℝ) ^ (-(1 + ω)) := Real.rpow_nonneg hjr0.le _
    have hp2 : 0 ≤ ((j : ℝ) ^ 2)⁻¹ := by positivity
    have hbe : b j = (j : ℝ) ^ (-(1 + ω)) + ((j : ℝ) ^ 2)⁻¹ := by rw [hb]
    have htot : Real.exp (1 + C) * (e j + C * |C8| * (j : ℝ) ^ (-(1 + ω))) + |C8| * m ! * ((j : ℝ) ^ 2)⁻¹ +
        Cx * (((j : ℝ) ^ 2)⁻¹ + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) ≤ A0 * (e j + b j + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) := by
      have hej0 := he0 j
      have k1 : Real.exp (1 + C) * (e j + C * |C8| * (j : ℝ) ^ (-(1 + ω))) ≤
          Real.exp (1 + C) * (1 + C * |C8|) * (e j + (j : ℝ) ^ (-(1 + ω))) := by
        rw [mul_assoc (Real.exp (1 + C))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have q : 0 ≤ C * |C8| := mul_nonneg hC (abs_nonneg _)
        have q1 := mul_nonneg q hej0
        linear_combination q1 + hpω
      have k0 : 0 ≤ Real.exp (1 + C) * (1 + C * |C8|) :=
        mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one (mul_nonneg hC (abs_nonneg _)))
      have k2 := mul_nonneg k0 (add_nonneg hp2 hN4)
      have k3 := mul_nonneg hmf (add_nonneg (add_nonneg hej0 hpω) hN4)
      have k4 := mul_nonneg hCx (add_nonneg hej0 hpω)
      rw [hbe, hA0def]
      linear_combination k1 + k2 + k3 + k4
    have hsm : e j + b j + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ ≤ 2 * ε1 := by linarith
    have hsm' : A0 * (e j + b j + (((2 * n : ℕ) : ℝ) ^ 4)⁻¹) ≤ 1 / 8 := by
      refine (mul_le_mul_of_nonneg_left hsm hA00.le).trans ?_
      linarith [min_le_right ε 1]
    have h := average_step (factors G j) exc (fun H => (Z H : ℝ)) (fun _ => Nat.cast_nonneg _) hr hs
      (mul_nonneg hCx (add_nonneg hp2 hN4)) hgood hexp hmass (htot.trans hsm')
    unfold Enu
    refine h.trans ?_
    rw [mul_assoc 8 A0]
    exact mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 8)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  have h1 : ∑ j ∈ Icc (blk δ n) g, e j + ∑ j ∈ Icc (blk δ n) g, b j +
      ∑ _j ∈ Icc (blk δ n) g, (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ ≤ 2 * ε1 := by linarith
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
  linarith [min_le_left ε 1]

end

end DenseHost
