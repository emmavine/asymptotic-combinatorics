module

public import Duplex.Words.Data

@[expose] public section

/-!
# The bound for one word

The product over the letters is bounded at each radius, then the contributions of the numbers of pairs are added.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {σ : Type} [Fintype σ] {b : σ → Fin 3} {a : σ → ℝ} {B : Matrix σ σ ℂ} {θ E ρ r δ β W : ℝ} {M m J K : ℕ} {k : σ → ℕ}

/-- The distance of the squared amplitudes to one. -/
def drop (a : σ → ℝ) (v : σ) : ℝ := |a v ^ 2 - 1|

/-- The letters of multiplicity one. -/
def ones (k : σ → ℕ) : Finset σ := {v | k v = 1}

/-- The largest radius. -/
def radius (W : ℝ) (m K : ℕ) : ℝ := √(W * K / m)

/-- The relations between the sizes: `K` is the degree of the cut, `J` bounds the multiplicities in a block. -/
structure Room (m J K : ℕ) (β δ W : ℝ) : Prop where
  order : 0 < m
  one : 1 ≤ J
  le : J ≤ K
  beta : β = √(J / m)
  cut : 10 * √(K / m) ≤ δ
  delta : δ ≤ 1
  large : 25 ≤ W
  gain : 6 * letterCost * W * (δ + radius W m K) ≤ 1 / 8

lemma letterCost_ge : 32 ≤ letterCost := by
  unfold letterCost; linarith [Real.one_le_exp (show (0 : ℝ) ≤ 4 by norm_num)]

namespace Room
variable (o : Room m J K β δ W)
include o

lemma pos : (0 : ℝ) < m := by exact_mod_cast o.order
lemma Jpos : (0 : ℝ) < J := by exact_mod_cast o.one
lemma beta_nonneg : 0 ≤ β := by rw [o.beta]; positivity
lemma delta_nonneg : 0 ≤ δ := le_trans (by positivity) o.cut

lemma radius_le : radius W m K ≤ 1 / 2 := by
  have d := o.delta_nonneg
  have r : 0 ≤ radius W m K := Real.sqrt_nonneg _
  have c : 1 ≤ 6 * letterCost * W := by nlinarith [letterCost_ge, o.large]
  nlinarith [o.gain, mul_le_mul_of_nonneg_right c (add_nonneg d r)]

lemma small : 256 * K ≤ m := by
  have W0 := o.large
  have m0 := o.pos
  have r : 0 ≤ radius W m K := Real.sqrt_nonneg _
  have d := o.delta_nonneg
  have c : 800 ≤ 6 * letterCost * W := by nlinarith [letterCost_ge, o.large]
  have q : 800 * radius W m K ≤ 1 / 8 := by nlinarith [o.gain, mul_le_mul_of_nonneg_right c (add_nonneg d r)]
  have s : radius W m K ^ 2 ≤ (1 / 6400) ^ 2 := pow_le_pow_left₀ r (by linarith) 2
  rw [radius, Real.sq_sqrt (by positivity), div_le_iff₀ m0] at s
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have : (256 : ℝ) * K ≤ m := by nlinarith
  exact_mod_cast this

/-- One letter at the radius of `p` pairs. -/
lemma cost_le (ha : ∀ v, 0 ≤ a v) (ha' : ∀ v, a v ≤ 2) {p : ℕ} (hp : p ≤ K) (v : σ) :
    cost (wt δ) M (letters b a k) (ones k) (fun v => 2 * (drop a v + 5 * β)) (√(W * p / m)) v ≤
      (8 * letterCost) ^ k v * (if v ∈ ones k then (drop a v + √W * β) * (1 + √(p / J)) else 1) *
        Real.exp (2 * letterCost * (drop a v * √(W * p / m) + δ * √(W * p / m) ^ 2 + √(W * p / m) ^ 3)) := by
  have δ0 := o.delta_nonneg
  have β0 := o.beta_nonneg
  have W0 := o.large
  have L := letterCost_ge
  set X := √(W * p / m) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have X1 : X ≤ 1 / 2 := by
    refine (Real.sqrt_le_sqrt ?_).trans o.radius_le
    have : (p : ℝ) ≤ K := by exact_mod_cast hp
    gcongr
  have D0 : 0 ≤ drop a v := abs_nonneg _
  have s := setting δ0 o.delta (b v)
  have ex : 1 ≤ Real.exp (2 * letterCost * (drop a v * X + δ * X ^ 2 + X ^ 3)) := Real.one_le_exp (by positivity)
  rw [cost]
  by_cases h1 : k v = 1
  · have hv : v ∈ ones k := by simp [ones, h1]
    rw [if_pos hv, if_pos hv, letters, h1]
    have t := s.gain_tail (M := M) (ha v) (ha' v) 1 X0 X1
    rw [pow_one] at t ⊢
    have w5 : 5 ≤ √W := by rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt W0
    have e : X = √W * β * √(p / J) := by
      have := o.Jpos; have := o.pos
      rw [hX, o.beta, mul_assoc, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by linarith)]
      congr 1; field_simp
    have q : 0 ≤ √((p : ℝ) / J) := Real.sqrt_nonneg _
    have wb : 0 ≤ √W * β := by positivity
    have l : 2 * (drop a v + 5 * β) + 2 * (letterCost * 4) * X ≤
        8 * letterCost * ((drop a v + √W * β) * (1 + √(p / J))) := by
      rw [e]
      have a1 : 5 * β ≤ √W * β := mul_le_mul_of_nonneg_right w5 β0
      have a2 : 0 ≤ drop a v * √((p : ℝ) / J) := mul_nonneg D0 q
      have a3 : 2 * (drop a v + √W * β) ≤ 8 * letterCost * (drop a v + √W * β) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have a4 : 0 ≤ 8 * letterCost * (drop a v * √((p : ℝ) / J)) := by positivity
      nlinarith
    calc _ ≤ 2 * (drop a v + 5 * β) + 2 * (letterCost * 4) * X := by gcongr
      _ ≤ 8 * letterCost * ((drop a v + √W * β) * (1 + √(p / J))) := l
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ex
  · have hv : v ∉ ones k := by simp [ones, h1]
    rw [if_neg hv, if_neg hv, mul_one, letters]
    by_cases h0 : k v = 0
    · rw [h0, pow_zero, one_mul]
      refine (s.gain_absent (M := M) (ha v) (ha' v) X0 X1).trans ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    · refine (s.gain_present (M := M) (ha v) (ha' v) (k v) X0 X1).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) ex))
      calc 2 * (letterCost * 4 ^ k v) = 4 ^ k v * (2 * letterCost) := by ring
        _ ≤ 4 ^ k v * (2 * letterCost) ^ k v :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) h0) (by positivity)
        _ = _ := by rw [← mul_pow]; congr 1; ring

omit o in
lemma half_exp : Real.exp (5 / 8) ≤ 2 := by
  refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show 8 ≠ 0 by norm_num)).1 ?_
  rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (5 / 8) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5).trans (by norm_num)

/-- The main factor of the bound. -/
def _root_.Duplex.Words.main (a : σ → ℝ) (k : σ → ℕ) (m J K : ℕ) (β W : ℝ) : ℝ :=
  (8 * letterCost) ^ (∑ v, k v) * Real.exp (9 / 2 * J) * Real.exp (2 * letterCost * radius W m K * ∑ v, drop a v) *
    ∏ v ∈ ones k, (drop a v + √W * β)

lemma main_nonneg : 0 ≤ main a k m J K β W := by
  have := o.beta_nonneg
  have := letterCost_pos
  refine mul_nonneg (by positivity) (prod_nonneg fun v _ => add_nonneg (abs_nonneg _) (by positivity))

/-- The product over all letters at the radius of `p` pairs. -/
theorem prod_cost (ha : ∀ v, 0 ≤ a v) (ha' : ∀ v, a v ≤ 2) (hσ : Fintype.card σ = 3 * m) (hk : ∑ v, k v ≤ 3 * J)
    {p : ℕ} (hp : p ≤ K) :
    ∏ v, cost (wt δ) M (letters b a k) (ones k) (fun v => 2 * (drop a v + 5 * β)) (√(W * p / m)) v ≤
      main a k m J K β W * 2 ^ p := by
  have δ0 := o.delta_nonneg
  have β0 := o.beta_nonneg
  have W0 := o.large
  have L := letterCost_ge
  have m0 := o.pos
  have J0 := o.Jpos
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have D0 (v) : 0 ≤ drop a v := abs_nonneg _
  refine (prod_le_prod₀ (fun v _ => ?_) fun v _ => o.cost_le (M := M) (b := b) (k := k) ha ha' hp v).trans ?_
  · rw [cost]
    split_ifs
    · exact add_nonneg (by have := D0 v; positivity) (gain_nonneg (wt_size δ0) _ (Real.sqrt_nonneg _))
    · exact gain_nonneg (wt_size δ0) _ (Real.sqrt_nonneg _)
  set X := √(W * p / m) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have X2 : X ^ 2 = W * p / m := Real.sq_sqrt (by positivity)
  have Xr : X ≤ radius W m K := Real.sqrt_le_sqrt (by have : (p : ℝ) ≤ K := by exact_mod_cast hp
                                                      gcongr)
  have R0 : 0 ≤ radius W m K := X0.trans Xr
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, ← Real.exp_sum, prod_ite_mem, univ_inter, prod_mul_distrib,
    prod_const]
  have c : (#(ones k) : ℝ) ≤ 3 * J := by
    have : #(ones k) ≤ ∑ v, k v := by
      rw [ones, card_filter]
      exact sum_le_sum fun v _ => by split_ifs <;> omega
    exact_mod_cast this.trans hk
  have s : (1 + √((p : ℝ) / J)) ^ #(ones k) ≤ Real.exp (p / 2 + 9 / 2 * J) := by
    have q0 : 0 ≤ √((p : ℝ) / J) := Real.sqrt_nonneg _
    have q2 : √((p : ℝ) / J) ^ 2 * J = p := by rw [Real.sq_sqrt (by positivity)]; field_simp
    calc _ ≤ Real.exp (√((p : ℝ) / J)) ^ #(ones k) :=
          pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp (#(ones k) * √((p : ℝ) / J)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_right c q0
          nlinarith [mul_nonneg J0.le (sq_nonneg (√((p : ℝ) / J) - 3))])
  have t : ∑ v, 2 * letterCost * (drop a v * X + δ * X ^ 2 + X ^ 3) ≤
      2 * letterCost * radius W m K * ∑ v, drop a v + p / 8 := by
    have e : ∑ v, 2 * letterCost * (drop a v * X + δ * X ^ 2 + X ^ 3) =
        2 * letterCost * X * (∑ v, drop a v) + 6 * letterCost * W * (δ + X) * p := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, sum_const, card_univ, hσ, nsmul_eq_mul,
        nsmul_eq_mul, pow_succ X 2, X2]
      push_cast; field_simp; ring
    rw [e]
    have g1 : 2 * letterCost * X * (∑ v, drop a v) ≤ 2 * letterCost * radius W m K * ∑ v, drop a v := by
      have : 0 ≤ ∑ v, drop a v := sum_nonneg fun v _ => D0 v
      gcongr
    have g2 : 6 * letterCost * W * (δ + X) * p ≤ 1 / 8 * p := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ o.gain) p0
      gcongr
    linarith
  have f : Real.exp (p / 2 + p / 8) ≤ 2 ^ p := by
    rw [show (p : ℝ) / 2 + p / 8 = p * (5 / 8) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le half_exp p
  have P0 : 0 ≤ ∏ v ∈ ones k, (drop a v + √W * β) := prod_nonneg fun v _ => add_nonneg (D0 v) (by positivity)
  calc _ ≤ (8 * letterCost) ^ (∑ v, k v) * ((∏ v ∈ ones k, (drop a v + √W * β)) * Real.exp (p / 2 + 9 / 2 * J)) *
        Real.exp (2 * letterCost * radius W m K * ∑ v, drop a v + p / 8) := by
        gcongr
    _ = main a k m J K β W * Real.exp (p / 2 + p / 8) := by
        rw [main, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f o.main_nonneg

end Room

/-- The estimate of `core` for a word. -/
theorem Axis.word_core (x : Axis b a B θ E ρ) (o : Room m J K β δ W) (hr : 0 ≤ r) (h1 : r * θ < 1)
    (hW : 8 * entryCost θ ρ r * m ≤ W) (hk : ∀ i, ∑ v with b v = i, k v ≤ J) {h : ℕ} (hM : 2 * h ≤ M) :
    ‖moment m K (level (lift B) h (word M b a k)) -
        moment m K (PowerSeries.coeff h (factor (lift B)) * ∏ v, PowerSeries.coeff 0 (letters b a k v))‖ * r ^ h ≤
      factorCost E θ r * ∑ p ∈ range h, (1 / 4) ^ (p + 1) *
        (∏ v, cost (wt δ) M (letters b a k) (ones k) (fun v => 2 * (drop a v + 5 * β)) (√(W * (p + 1 : ℕ) / m)) v -
          ∏ v, cost (wt δ) M (letters b a k) (ones k) (fun v => 2 * (drop a v + 5 * β)) 0 v) := by
  have β0 := o.beta_nonneg
  rw [x.level_word k hM]
  refine core (wt_size o.delta_nonneg) hr _ (resolvent_symm (lift_symm x.symm)) (resolvent_zero B)
    (x.resolvent_below o.delta_nonneg hr h1) (x.factor_below o.delta_nonneg hr h1) _ (ones k) (moment m K).toAddMonoidHom
    _ (fun v _ => by have : 0 ≤ drop a v := abs_nonneg _; positivity) (fun S hS Q => ?_)
    (fun p => √(W * p / m)) (fun _ => Real.sqrt_nonneg _) (fun p => ?_) h
  · have e : ∏ v ∈ S, PowerSeries.coeff 0 (letters b a k v) = ∏ v ∈ S, PowerSeries.coeff 0
        (letter (MvPolynomial.C (bias (a v) : ℂ)) (MvPolynomial.C (a v : ℂ)) (1 + MvPolynomial.X (b v)) 1 : PowerSeries Ring3) :=
      prod_congr rfl fun v hv => by rw [letters, (mem_filter.1 (hS hv)).2]
    rw [e]
    refine moment_marked o.order o.one o.le o.beta o.cut o.small a b S (fun i => le_trans ?_ (hk i)) Q
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ S)))
    exact (mem_filter.1 (hS (mem_filter.1 hv).1)).2.ge
  · have := o.pos
    have W0 := o.large
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ this]
    nlinarith [mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) p)]

/-- **The bound for one word.** -/
theorem Axis.word_bound (x : Axis b a B θ E ρ) (o : Room m J K β δ W) (hσ : Fintype.card σ = 3 * m) (hr : 0 ≤ r)
    (h1 : r * θ < 1) (hW : 8 * entryCost θ ρ r * m ≤ W) (hk : ∀ i, ∑ v with b v = i, k v ≤ J) {h : ℕ} (hM : 2 * h ≤ M)
    (hK : 2 * h ≤ K) :
    ‖moment m K (level (lift B) h (word M b a k))‖ * r ^ h ≤ 2 * factorCost E θ r * main a k m J K β W := by
  have δ0 := o.delta_nonneg
  have β0 := o.beta_nonneg
  have rp : 0 ≤ r ^ h := pow_nonneg hr h
  have d0 : 0 ≤ factorCost E θ r := (Real.exp_pos _).le
  have N := wt_size δ0
  have sk : ∑ v, k v ≤ 3 * J := by
    rw [← sum_fiberwise univ b k]
    exact (sum_le_sum fun i _ => hk i).trans (by simp)
  set g : ℝ → ℝ := fun X => ∏ v, cost (wt δ) M (letters b a k) (ones k) (fun v => 2 * (drop a v + 5 * β)) X v with hg
  have z0 : 0 ≤ g 0 := prod_nonneg fun v _ => by
    rw [cost]
    have : 0 ≤ drop a v := abs_nonneg _
    split_ifs
    · exact add_nonneg (by positivity) (gain_nonneg N _ le_rfl)
    · exact gain_nonneg N _ le_rfl
  have first : ‖moment m K (PowerSeries.coeff h (factor (lift B)) * ∏ v, PowerSeries.coeff 0 (letters b a k v))‖ * r ^ h ≤
      factorCost E θ r * g 0 := by
    have sp : ∏ v, PowerSeries.coeff 0 (letters b a k v) = (∏ v ∈ ones k, PowerSeries.coeff 0 (letters b a k v)) *
        ∏ v ∈ univ \ ones k, PowerSeries.coeff 0 (letters b a k v) := by
      rw [← prod_sdiff (subset_univ (ones k)), mul_comm]
    have e : ∏ v ∈ ones k, PowerSeries.coeff 0 (letters b a k v) = ∏ v ∈ ones k, PowerSeries.coeff 0
        (letter (MvPolynomial.C (bias (a v) : ℂ)) (MvPolynomial.C (a v : ℂ)) (1 + MvPolynomial.X (b v)) 1 : PowerSeries Ring3) :=
      prod_congr rfl fun v hv => by rw [letters, (mem_filter.1 hv).2]
    have q : g 0 = (∏ v ∈ ones k, 2 * (drop a v + 5 * β)) * ∏ v ∈ univ \ ones k, wt δ (PowerSeries.coeff 0 (letters b a k v)) := by
      rw [hg]
      simp only
      rw [← prod_sdiff (subset_univ (ones k)), mul_comm]
      congr 1
      · exact prod_congr rfl fun v hv => by rw [cost, if_pos hv, gain_zero, coeff_tail_zero, N.zero, add_zero]
      · exact prod_congr rfl fun v hv => by rw [cost, if_neg (mem_sdiff.1 hv).2, gain_zero]
    have c := moment_marked o.order o.one o.le o.beta o.cut o.small a b (ones k) (fun i => le_trans (by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset (filter_subset_filter _ (subset_univ (ones k))))
      exact (mem_filter.1 (mem_filter.1 hv).1).2.ge) (hk i))
      (PowerSeries.coeff h (factor (lift B)) * ∏ v ∈ univ \ ones k, PowerSeries.coeff 0 (letters b a k v))
    rw [← e] at c
    have t0 : 0 ≤ ∏ v ∈ ones k, 2 * (drop a v + 5 * β) := prod_nonneg fun v _ => by
      have : 0 ≤ drop a v := abs_nonneg _
      positivity
    have w0 : 0 ≤ ∏ v ∈ univ \ ones k, wt δ (PowerSeries.coeff 0 (letters b a k v)) := prod_nonneg fun _ _ => N.nonneg _
    have f := (x.factor_below δ0 hr h1).coeff N hr h
    rw [sp, mul_left_comm, q]
    calc _ ≤ ((∏ v ∈ ones k, 2 * (drop a v + 5 * β)) * (wt δ (PowerSeries.coeff h (factor (lift B))) *
          ∏ v ∈ univ \ ones k, wt δ (PowerSeries.coeff 0 (letters b a k v)))) * r ^ h :=
          mul_le_mul_of_nonneg_right (c.trans (mul_le_mul_of_nonneg_left ((N.mul _ _).trans
            (mul_le_mul_of_nonneg_left (N.prod _ _) (N.nonneg _))) t0)) rp
      _ = (wt δ (PowerSeries.coeff h (factor (lift B))) * r ^ h) * ((∏ v ∈ ones k, 2 * (drop a v + 5 * β)) *
          ∏ v ∈ univ \ ones k, wt δ (PowerSeries.coeff 0 (letters b a k v))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right f (mul_nonneg t0 w0)
  have second := x.word_core (k := k) o hr h1 hW hk hM
  have G (p : ℕ) (hp : p ≤ K) : g (√(W * p / m)) ≤ main a k m J K β W * 2 ^ p :=
    o.prod_cost (M := M) (b := b) x.nonneg x.le hσ sk hp
  have G0 : g 0 ≤ main a k m J K β W := by simpa using G 0 (Nat.zero_le _)
  have m0 : 0 ≤ main a k m J K β W := o.main_nonneg
  have S : g 0 + ∑ p ∈ range h, (1 / 4) ^ (p + 1) * (g (√(W * (p + 1 : ℕ) / m)) - g 0) ≤ 2 * main a k m J K β W := by
    have i : ∑ p ∈ range h, (1 / 4 : ℝ) ^ (p + 1) * (g (√(W * (p + 1 : ℕ) / m)) - g 0) ≤
        ∑ p ∈ range h, main a k m J K β W / 2 * (1 / 2) ^ p := by
      refine sum_le_sum fun p hp => ?_
      have := G (p + 1) (by have := mem_range.1 hp; omega)
      calc _ ≤ (1 / 4 : ℝ) ^ (p + 1) * (main a k m J K β W * 2 ^ (p + 1)) := by gcongr; linarith
        _ = main a k m J K β W * ((1 / 4) * 2) ^ (p + 1) := by rw [mul_pow]; ring
        _ = _ := by rw [pow_succ]; norm_num; ring
    rw [← mul_sum] at i
    have j := mul_le_mul_of_nonneg_left (geometric_le (t := 1 / 2) (by norm_num) (by norm_num) h) (div_nonneg m0 (by norm_num : (0 : ℝ) ≤ 2))
    norm_num at j i ⊢
    linarith
  set P := moment m K (PowerSeries.coeff h (factor (lift B)) * ∏ v, PowerSeries.coeff 0 (letters b a k v)) with hP
  set V := moment m K (level (lift B) h (word M b a k)) with hV
  have tri : ‖V‖ ≤ ‖V - P‖ + ‖P‖ := by simpa using norm_add_le (V - P) P
  calc ‖V‖ * r ^ h ≤ ‖V - P‖ * r ^ h + ‖P‖ * r ^ h := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right tri rp
    _ ≤ factorCost E θ r * ∑ p ∈ range h, (1 / 4) ^ (p + 1) * (g (√(W * (p + 1 : ℕ) / m)) - g 0) + factorCost E θ r * g 0 :=
        add_le_add second first
    _ = factorCost E θ r * (g 0 + ∑ p ∈ range h, (1 / 4) ^ (p + 1) * (g (√(W * (p + 1 : ℕ) / m)) - g 0)) := by ring
    _ ≤ factorCost E θ r * (2 * main a k m J K β W) := mul_le_mul_of_nonneg_left S d0
    _ = _ := by ring

end

end Duplex.Words
