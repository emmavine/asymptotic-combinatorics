module

public import Duplex.Words.Bound

@[expose] public section

/-!
# The main term of a word without letters of multiplicity one
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {σ : Type} [Fintype σ] {b : σ → Fin 3} {a : σ → ℝ} {B : Matrix σ σ ℂ} {θ E ρ r δ β W : ℝ} {M m J K : ℕ} {k : σ → ℕ}

/-- The relative size of the error. -/
def defect (a : σ → ℝ) (k : σ → ℕ) (m K : ℕ) (δ W : ℝ) : ℝ :=
  6 * letterCost * W * (δ + radius W m K) + 2 * letterCost * radius W m K * (∑ v, drop a v) + radius W m K * ∑ v, k v

lemma Room.defect_nonneg (o : Room m J K β δ W) : 0 ≤ defect a k m K δ W := by
  have := o.delta_nonneg
  have := letterCost_pos
  have := o.large
  have : 0 ≤ radius W m K := Real.sqrt_nonneg _
  have : 0 ≤ ∑ v, drop a v := sum_nonneg fun _ _ => abs_nonneg _
  unfold defect; positivity

lemma quarter_exp : Real.exp (1 / 4) ≤ 4 / 3 := by
  refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show 4 ≠ 0 by norm_num)).1 ?_
  rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- The variation of the product over the letters. -/
lemma prod_diff (o : Room m J K β δ W) (ha : ∀ v, 0 ≤ a v) (ha' : ∀ v, a v ≤ 2) (hσ : Fintype.card σ = 3 * m)
    (h1 : ones k = ∅) (t : σ → ℝ) {p : ℕ} (hp : p + 1 ≤ K) :
    ∏ v, cost (wt δ) M (letters b a k) (ones k) t (√(W * (p + 1 : ℕ) / m)) v -
        ∏ v, cost (wt δ) M (letters b a k) (ones k) t 0 v ≤
      (8 * letterCost) ^ (∑ v, k v) * (Real.exp (defect a k m K δ W * (p + 1 : ℕ)) - 1) := by
  have δ0 := o.delta_nonneg
  have W0 := o.large
  have L := letterCost_ge
  have m0 := o.pos
  have N := wt_size δ0
  set q : ℝ := ((p + 1 : ℕ) : ℝ) with hq
  have q1 : 1 ≤ q := by rw [hq]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
  have qK : q ≤ K := by rw [hq]; exact_mod_cast hp
  set X := √(W * q / m) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have X2 : X ^ 2 = W * q / m := Real.sq_sqrt (by positivity)
  have Xr : X ≤ radius W m K := Real.sqrt_le_sqrt (by gcongr)
  have R0 : 0 ≤ radius W m K := X0.trans Xr
  have X1 : X ≤ 1 / 2 := Xr.trans o.radius_le
  let y (v : σ) : ℝ := 2 * letterCost * (drop a v * X + δ * X ^ 2 + X ^ 3) + X * k v
  have D0 (v) : 0 ≤ drop a v := abs_nonneg _
  have y0 (v) : 0 ≤ y v := by have := D0 v; positivity
  let P (v : σ) : ℝ := (8 * letterCost) ^ k v
  have P1 (v) : 0 ≤ P v := by positivity
  let z (v : σ) : ℝ := gain (wt δ) M (letters b a k v) 0
  have z0 (v) : 0 ≤ z v := gain_nonneg N _ le_rfl
  have cz (Y : ℝ) (v) : cost (wt δ) M (letters b a k) (ones k) t Y v = gain (wt δ) M (letters b a k v) Y := by
    rw [cost, if_neg (by rw [h1]; simp)]
  have zP (v) : z v ≤ P v := by
    have s := setting δ0 o.delta (b v)
    by_cases h0 : k v = 0
    · have := s.gain_absent (M := M) (ha v) (ha' v) le_rfl (by norm_num)
      simp only [z, P, letters, h0, pow_zero]
      simpa using this
    · simp only [z, P, letters]
      refine (s.gain_present (M := M) (ha v) (ha' v) (k v) le_rfl (by norm_num)).trans ?_
      calc 2 * (letterCost * 4 ^ k v) = 4 ^ k v * (2 * letterCost) := by ring
        _ ≤ 4 ^ k v * (2 * letterCost) ^ k v :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) h0) (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring
  have up (v) : gain (wt δ) M (letters b a k v) X ≤ z v + P v * y v := by
    have s := setting δ0 o.delta (b v)
    by_cases h0 : k v = 0
    · -- an absent letter
      have g := s.gain_growth (M := M) (ha v) (ha' v) X0 X1
      simp only [z, P, y, letters, h0, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]
      exact g
    · have g := s.gain_tail (M := M) (ha v) (ha' v) (k v) X0 X1
      have e := Setting.gain_split (M := M) N (letters b a k v) X
      have e0 : z v = wt δ (PowerSeries.coeff 0 (letters b a k v)) := gain_zero _
      rw [e, e0]
      refine add_le_add_right (g.trans ?_) _
      have k1 : (1 : ℝ) ≤ k v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have c : 2 * (letterCost * 4 ^ k v) ≤ P v := by
        calc 2 * (letterCost * 4 ^ k v) = 4 ^ k v * (2 * letterCost) := by ring
          _ ≤ 4 ^ k v * (2 * letterCost) ^ k v :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) h0) (by positivity)
          _ = _ := by simp only [P]; rw [← mul_pow]; congr 1; ring
      have w : X ≤ y v := by
        have h3 : 0 ≤ 2 * letterCost * (drop a v * X + δ * X ^ 2 + X ^ 3) := by have := D0 v; positivity
        have h4 : X * 1 ≤ X * k v := mul_le_mul_of_nonneg_left k1 X0
        simp only [y]; linarith
      exact mul_le_mul c w X0 (P1 v)
  have mono : ∏ v, gain (wt δ) M (letters b a k v) X - ∏ v, z v ≤ ∏ v, (P v + P v * y v) - ∏ v, P v := by
    have u : ∏ v, gain (wt δ) M (letters b a k v) X ≤ ∏ v, (z v + P v * y v) :=
      prod_le_prod₀ (fun v _ => gain_nonneg N _ X0) fun v _ => up v
    have w (S : Finset σ) : ∏ v ∈ S, (z v + P v * y v) - ∏ v ∈ S, z v ≤ ∏ v ∈ S, (P v + P v * y v) - ∏ v ∈ S, P v := by
      rw [prod_add, prod_add, ← sum_erase_add _ _ (mem_powerset_self S), ← sum_erase_add _ _ (mem_powerset_self S)]
      simp only [Finset.sdiff_self, prod_empty, mul_one, add_sub_cancel_right]
      refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun v _ => z0 v) fun v _ => zP v)
        (prod_nonneg fun v _ => mul_nonneg (P1 v) (y0 v))
    linarith [w univ]
  have total : ∑ v, y v ≤ defect a k m K δ W * q := by
    have e : ∑ v, y v = 2 * letterCost * X * (∑ v, drop a v) + 6 * letterCost * W * (δ + X) * q + X * ∑ v, k v := by
      simp only [y]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, sum_const, card_univ,
        hσ, nsmul_eq_mul, nsmul_eq_mul, pow_succ X 2, X2]
      push_cast; field_simp; ring
    have S0 : 0 ≤ ∑ v, drop a v := sum_nonneg fun v _ => D0 v
    have g1 : 2 * letterCost * X * (∑ v, drop a v) ≤ 2 * letterCost * radius W m K * (∑ v, drop a v) * q :=
      (show _ ≤ 2 * letterCost * radius W m K * (∑ v, drop a v) by gcongr).trans (le_mul_of_one_le_right (by positivity) q1)
    have g2 : 6 * letterCost * W * (δ + X) * q ≤ 6 * letterCost * W * (δ + radius W m K) * q := by gcongr
    have g3 : X * (∑ v, k v : ℕ) ≤ radius W m K * (∑ v, k v : ℕ) * q :=
      (show _ ≤ radius W m K * ((∑ v, k v : ℕ) : ℝ) by gcongr).trans (le_mul_of_one_le_right (by positivity) q1)
    rw [e, defect, add_mul, add_mul]; linarith
  simp only [cz]
  refine mono.trans ?_
  have f : ∏ v, (P v + P v * y v) = (∏ v, P v) * ∏ v, (1 + y v) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun v _ => by ring
  have ex : ∏ v, (1 + y v) ≤ Real.exp (defect a k m K δ W * q) := by
    have i (v) : 1 + y v ≤ Real.exp (y v) := by rw [add_comm]; exact Real.add_one_le_exp (y v)
    refine (prod_le_prod₀ (fun v _ => by have := y0 v; positivity) fun v _ => i v).trans ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.2 total
  have pk : ∏ v, P v = (8 * letterCost) ^ (∑ v, k v) := prod_pow_eq_pow_sum _ _ _
  rw [f, pk, ← mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **The main term.** Without letters of multiplicity one, the error is proportional to `defect`. -/
theorem Axis.word_main (x : Axis b a B θ E ρ) (o : Room m J K β δ W) (hσ : Fintype.card σ = 3 * m) (hr : 0 ≤ r)
    (h1 : r * θ < 1) (hW : 8 * entryCost θ ρ r * m ≤ W) (hk : ∀ i, ∑ v with b v = i, k v ≤ J) (hk1 : ∀ v, k v ≠ 1)
    (he : defect a k m K δ W ≤ 1 / 4) {h : ℕ} (hM : 2 * h ≤ M) (hK : 2 * h ≤ K) :
    ‖moment m K (level (lift B) h (word M b a k)) -
        PowerSeries.coeff h (factor B) * moment m K (∏ v, PowerSeries.coeff 0 (letters b a k v))‖ * r ^ h ≤
      factorCost E θ r * ((8 * letterCost) ^ (∑ v, k v) * defect a k m K δ W) := by
  have e0 : 0 ≤ defect a k m K δ W := o.defect_nonneg
  have L := letterCost_pos
  have h0 : ones k = ∅ := by
    ext v; simp [ones, hk1 v]
  have c := x.word_core (k := k) o hr h1 hW hk hM
  have s : moment m K (PowerSeries.coeff h (factor (lift B)) * ∏ v, PowerSeries.coeff 0 (letters b a k v)) =
      PowerSeries.coeff h (factor B) * moment m K (∏ v, PowerSeries.coeff 0 (letters b a k v)) := by
    rw [lift, factor_map, PowerSeries.coeff_map, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [s] at c
  refine c.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have t (p : ℕ) (hp : p ∈ range h) : (1 / 4 : ℝ) ^ (p + 1) * (Real.exp (defect a k m K δ W * (p + 1 : ℕ)) - 1) ≤
      defect a k m K δ W / 3 * (2 / 3) ^ p := by
    set e := defect a k m K δ W
    set q : ℝ := ((p + 1 : ℕ) : ℝ) with hq
    have q0 : 0 ≤ q := Nat.cast_nonneg _
    have u : Real.exp (e * q) - 1 ≤ e * q * Real.exp (e * q) := by
      have i := Real.add_one_le_exp (-(e * q))
      have j : Real.exp (-(e * q)) * Real.exp (e * q) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (e * q)]
    have w : Real.exp (e * q) ≤ (4 / 3) ^ (p + 1) := by
      refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right he q0)).trans ?_
      rw [mul_comm, hq, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le quarter_exp _
    have g : q ≤ 2 ^ p := by rw [hq]; exact_mod_cast Nat.lt_two_pow_self (n := p)
    calc _ ≤ (1 / 4 : ℝ) ^ (p + 1) * (e * 2 ^ p * (4 / 3) ^ (p + 1)) := by
          refine mul_le_mul_of_nonneg_left (u.trans ?_) (by positivity)
          gcongr
      _ = e * 2 ^ p * ((1 / 4) * (4 / 3)) ^ (p + 1) := by rw [mul_pow]; ring
      _ = _ := by
        rw [show (1 / 4 : ℝ) * (4 / 3) = 1 / 3 by norm_num, pow_succ, show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, mul_pow]; ring
  calc _ ≤ ∑ p ∈ range h, (8 * letterCost) ^ (∑ v, k v) * ((1 / 4) ^ (p + 1) * (Real.exp (defect a k m K δ W * (p + 1 : ℕ)) - 1)) := by
        refine sum_le_sum fun p hp => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (prod_diff (M := M) (b := b) o x.nonneg x.le hσ h0 _
          (by have := mem_range.1 hp; omega)) (by positivity)
    _ ≤ (8 * letterCost) ^ (∑ v, k v) * ∑ p ∈ range h, defect a k m K δ W / 3 * (2 / 3) ^ p := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum t) (by positivity)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (geometric_le (t := 2 / 3) (by norm_num) (by norm_num) h)
          (div_nonneg e0 (by norm_num : (0 : ℝ) ≤ 3))
        norm_num at this ⊢
        linarith

end

end Duplex.Words
