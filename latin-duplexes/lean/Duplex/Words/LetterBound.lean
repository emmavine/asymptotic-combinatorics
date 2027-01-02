module

public import Duplex.Words.Letter

@[expose] public section

/-!
# The size of one letter

The amplitude `a` is a real number between `0` and `2`, and the variable of the block is `1 + y` with `y` of size at
most `δ`. The linear term of an absent letter only pays `|a² - 1|`.
-/

namespace Duplex.Words
open Finset Duplex.Pairs
open scoped BigOperators Classical

noncomputable section
variable {A : Type} [CommRing A] [Algebra ℚ A] {N : A → ℝ} {ι : ℂ →+* A} {a δ : ℝ} {y : A} {M : ℕ}

/-- The constant bound for all coefficients of a letter, up to `4 ^ k`. -/
def letterCost : ℝ := 32 * Real.exp 4

lemma letterCost_pos : 0 < letterCost := by unfold letterCost; positivity

/-- The normalizing factor of a letter. -/
def bias (a : ℝ) : ℝ := Real.exp ((1 - a ^ 2) / 2)

lemma bias_pos (a : ℝ) : 0 < bias a := Real.exp_pos _

lemma bias_le (a : ℝ) : bias a ≤ 2 := by
  have h : bias a ^ 2 ≤ 2 ^ 2 := by
    rw [bias, ← Real.exp_nat_mul]
    refine (Real.exp_le_exp.2 (show ((2 : ℕ) : ℝ) * ((1 - a ^ 2) / 2) ≤ 1 by push_cast; nlinarith [sq_nonneg a])).trans ?_
    linarith [Real.exp_one_lt_three]
  exact (sq_le_sq₀ (bias_pos a).le (by norm_num)).1 h

lemma bias_mul (ha : 0 ≤ a) : bias a * a ≤ 1 := by
  have h : (bias a * a) ^ 2 ≤ 1 ^ 2 := by
    have e : bias a ^ 2 = Real.exp (1 - a ^ 2) := by
      rw [bias, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have k := Real.add_one_le_exp (a ^ 2 - 1)
    have m : Real.exp (1 - a ^ 2) * Real.exp (a ^ 2 - 1) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_pow, e, one_pow]
    nlinarith [Real.exp_pos (1 - a ^ 2)]
  exact (sq_le_sq₀ (mul_nonneg (bias_pos a).le ha) zero_le_one).1 h

/-- What is known of the ring: complex constants have at most their modulus, and `y` is at most `δ`. -/
structure Setting (N : A → ℝ) (ι : ℂ →+* A) (δ : ℝ) (y : A) : Prop where
  size : Size N
  const : ∀ z, N (ι z) ≤ ‖z‖
  var : N y ≤ δ
  nonneg : 0 ≤ δ
  le : δ ≤ 1

namespace Setting
variable (h : Setting N ι δ y)
include h

lemma real (x : ℝ) : N (ι (x : ℂ)) ≤ |x| := (h.const _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])

lemma rat (q : ℚ) : N (algebraMap ℚ A q) ≤ |(q : ℝ)| := by
  have e : algebraMap ℚ A q = ι (((q : ℝ) : ℂ)) := by
    rw [← RingHom.map_rat_algebraMap ι q]; simp
  rw [e]; exact h.real _

lemma nat (k : ℕ) : N (k : A) ≤ k := by
  have := h.real (k : ℝ)
  rwa [Complex.ofReal_natCast, map_natCast, abs_of_nonneg (Nat.cast_nonneg k)] at this

lemma unit : N (1 + y) ≤ 2 := (h.size.add _ _).trans (by rw [h.size.one]; linarith [h.var, h.le])

lemma sub_sq : N (1 - (1 + y) ^ 2) ≤ 3 * δ := by
  rw [show (1 : A) - (1 + y) ^ 2 = -(y * (1 + 1 + y)) by ring, h.size.neg]
  have k : N (1 + 1 + y) ≤ 3 := by
    refine (h.size.add _ _).trans ?_
    have := h.size.add 1 1
    rw [h.size.one] at this; linarith [h.var, h.le]
  calc _ ≤ N y * N (1 + 1 + y) := h.size.mul _ _
    _ ≤ δ * 3 := mul_le_mul h.var k (h.size.nonneg _) h.nonneg
    _ = _ := by ring

lemma amp (ha : 0 ≤ a) (ha' : a ≤ 2) : N (ι a) ≤ 2 := (h.real a).trans (by rwa [abs_of_nonneg ha])

lemma slope (ha : 0 ≤ a) (ha' : a ≤ 2) (k : ℕ) : N ((1 + y) * ι a ^ k) ≤ 2 * 2 ^ k :=
  (h.size.mul _ _).trans (mul_le_mul h.unit ((h.size.pow _ _).trans
    (pow_le_pow_left₀ (h.size.nonneg _) (h.amp ha ha') k)) (h.size.nonneg _) (by norm_num))

lemma power_le (ha : 0 ≤ a) (ha' : a ≤ 2) (k : ℕ) : N (power (ι a) (1 + y) k) + 2 * 2 ^ k ≤ 4 * 4 ^ k := by
  rcases k with _ | k
  · have := h.amp ha ha'; simp only [power]; linarith
  · have p := (h.size.pow (ι a) k).trans (pow_le_pow_left₀ (h.size.nonneg _) (h.amp ha ha') k)
    have s := (h.size.pow (ι a) 2).trans (pow_le_pow_left₀ (h.size.nonneg _) (h.amp ha ha') 2)
    have n : N (((k : A) + 1) * (1 + y)) ≤ (k + 1) * 2 := by
      refine (h.size.mul _ _).trans (mul_le_mul ?_ h.unit (h.size.nonneg _) (by positivity))
      have := h.nat (k + 1); push_cast at this; exact this
    have t : N (ι a ^ 2 - (k + 1) * (1 + y)) ≤ 4 + (k + 1) * 2 := by
      rw [sub_eq_add_neg]
      refine (h.size.add _ _).trans ?_
      rw [h.size.neg]; linarith
    have w : N (power (ι a) (1 + y) (k + 1)) ≤ 2 ^ k * (4 + (k + 1) * 2) :=
      (h.size.mul _ _).trans (mul_le_mul p t (h.size.nonneg _) (by positivity))
    have b : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have o : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have e : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [pow_succ 2 k, pow_succ 4 k, e]
    nlinarith

lemma below_expo {u : A} {c : ℝ} (hu : N u ≤ c) : Below N 1 (expo u) (Real.exp c) := fun n => by
  have c0 : 0 ≤ c := (h.size.nonneg u).trans hu
  refine (sum_le_sum fun l _ => ?_).trans (Real.sum_le_exp_of_nonneg c0 n)
  rw [one_pow, mul_one, expo, PowerSeries.coeff_mk]
  refine (h.size.mul _ _).trans ?_
  have i : N (invFac A l) ≤ 1 / l.factorial := by
    refine (h.rat _).trans_eq ?_
    rw [abs_of_nonneg (by positivity)]; push_cast; rfl
  calc _ ≤ 1 / (l.factorial : ℝ) * c ^ l := mul_le_mul i ((h.size.pow _ _).trans
        (pow_le_pow_left₀ (h.size.nonneg _) hu l)) (h.size.nonneg _) (by positivity)
    _ = _ := by ring

lemma below_bell : Below N 1 (bell A) 4 := fun n => by
  have b (l : ℕ) : N (PowerSeries.coeff l (bell A)) * 1 ^ l ≤ (3 / 4) ^ l := by
    rw [one_pow, mul_one, bell, PowerSeries.coeff_mk]
    split_ifs with e
    · obtain ⟨i, rfl⟩ := e
      rw [show (i + i) / 2 = i by omega]
      refine (h.rat _).trans ?_
      have f : (1 : ℝ) ≤ i.factorial := by exact_mod_cast i.factorial_pos
      rw [abs_of_nonneg (by positivity)]
      push_cast
      rw [← two_mul, pow_mul, div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ (9 / 8) ^ i * 1 := by rw [mul_one]; exact one_le_pow₀ (by norm_num)
        _ ≤ (9 / 8) ^ i * i.factorial := mul_le_mul_of_nonneg_left f (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    · rw [h.size.zero]; positivity
  exact (sum_le_sum fun l _ => b l).trans ((geometric_le (by norm_num) (by norm_num) n).trans_eq (by norm_num))

/-- All coefficients of a letter. -/
theorem coeff_letter (ha : 0 ≤ a) (ha' : a ≤ 2) (k l : ℕ) :
    N (PowerSeries.coeff l (letter (ι (bias a : ℂ)) (ι a) (1 + y) k)) ≤ letterCost * 4 ^ k := by
  have r : (0 : ℝ) ≤ 1 := zero_le_one
  have b1 : Below N 1 (PowerSeries.C (ι (bias a : ℂ))) 2 :=
    (below_C h.size r _).mono ((h.real _).trans (by rw [abs_of_pos (bias_pos a)]; exact bias_le a))
  have b2 : Below N 1 (expo ((1 + y) * ι a)) (Real.exp 4) := h.below_expo (by
    have := h.slope ha ha' 1; rw [pow_one, pow_one] at this; linarith)
  have b3 : Below N 1 (PowerSeries.X : PowerSeries A) 1 := fun n => by
    refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show n ≤ n + 2 by omega)) fun _ _ _ =>
      mul_nonneg (h.size.nonneg _) (pow_nonneg r _)).trans_eq ?_
    rw [sum_eq_single_of_mem 1 (by simp)]
    · simp [h.size.one]
    · intro l _ hl; rw [PowerSeries.coeff_X, if_neg hl, h.size.zero, zero_mul]
  have b4 : Below N 1 (PowerSeries.C (power (ι a) (1 + y) k) - PowerSeries.C ((1 + y) * ι a ^ k) * PowerSeries.X)
      (4 * 4 ^ k) := by
    rw [sub_eq_add_neg]
    refine ((below_C h.size r _).add h.size r (((below_C h.size r _).mul h.size r b3).neg h.size)).mono ?_
    rw [mul_one]
    linarith [h.power_le ha ha' k, h.slope ha ha' k]
  have b := (b1.mul h.size r (h.below_bell.mul h.size r (b2.mul h.size r b4))).coeff h.size r l
  rw [one_pow, mul_one] at b
  refine b.trans_eq ?_
  rw [letterCost]; ring

omit h in
/-- Terms of degree at least `q`, when all coefficients are at most `K`. -/
lemma tail_sum {f : ℕ → ℝ} {K X : ℝ} (hf : ∀ l, f l ≤ K) (hK : 0 ≤ K) (hX : 0 ≤ X) (hX' : X ≤ 1 / 2) (q n : ℕ) :
    ∑ l ∈ range n, f (l + q) * X ^ (l + q) ≤ 2 * K * X ^ q :=
  calc _ ≤ ∑ l ∈ range n, K * X ^ q * X ^ l := sum_le_sum fun l _ =>
        (mul_le_mul_of_nonneg_right (hf _) (pow_nonneg hX _)).trans_eq (by rw [pow_add]; ring)
    _ ≤ K * X ^ q * 2 := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((geometric_le hX (by linarith) n).trans ?_) (by positivity)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    _ = _ := by ring

/-- Positive degrees, for any multiplicity. -/
theorem gain_tail (ha : 0 ≤ a) (ha' : a ≤ 2) (k : ℕ) {X : ℝ} (hX : 0 ≤ X) (hX' : X ≤ 1 / 2) :
    gain N M (tail (letter (ι (bias a : ℂ)) (ι a) (1 + y) k)) X ≤ 2 * (letterCost * 4 ^ k) * X := by
  rw [gain, sum_range_succ', coeff_tail_zero, h.size.zero, zero_mul, add_zero]
  have := tail_sum (fun l => h.coeff_letter ha ha' k l) (mul_nonneg letterCost_pos.le (by positivity)) hX hX' 1 M
  rw [pow_one] at this
  exact (sum_congr rfl fun l _ => by rw [coeff_tail _ (Nat.succ_ne_zero l)]).le.trans this

omit h in
lemma gain_split (hN : Size N) (c : PowerSeries A) (X : ℝ) :
    gain N M c X = N (PowerSeries.coeff 0 c) + gain N M (tail c) X := by
  rw [gain, gain, sum_range_succ', sum_range_succ' (fun l => N (PowerSeries.coeff l (tail c)) * X ^ l), coeff_tail_zero,
    hN.zero, zero_mul, add_zero, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun l _ => by rw [coeff_tail _ (Nat.succ_ne_zero l)]

/-- A letter which is present. -/
theorem gain_present (ha : 0 ≤ a) (ha' : a ≤ 2) (k : ℕ) {X : ℝ} (hX : 0 ≤ X) (hX' : X ≤ 1 / 2) :
    gain N M (letter (ι (bias a : ℂ)) (ι a) (1 + y) k) X ≤ 2 * (letterCost * 4 ^ k) := by
  rw [gain_split h.size]
  have p : 0 ≤ letterCost * 4 ^ k := mul_nonneg letterCost_pos.le (by positivity)
  nlinarith [h.coeff_letter ha ha' k 0, h.gain_tail (M := M) ha ha' k hX hX']

/-- A letter which is absent: growth above the constant term. -/
theorem gain_growth (ha : 0 ≤ a) (ha' : a ≤ 2) {X : ℝ} (hX : 0 ≤ X) (hX' : X ≤ 1 / 2) :
    gain N M (letter (ι (bias a : ℂ)) (ι a) (1 + y) 0) X ≤ gain N M (letter (ι (bias a : ℂ)) (ι a) (1 + y) 0) 0 +
      2 * letterCost * (|a ^ 2 - 1| * X + δ * X ^ 2 + X ^ 3) := by
  rw [gain_zero]
  set c := letter (ι (bias a : ℂ)) (ι a) (1 + y) 0 with hc
  set E := |a ^ 2 - 1| with hE
  have E0 : 0 ≤ E := abs_nonneg _
  have δ0 := h.nonneg
  have K : 8 ≤ letterCost := by
    unfold letterCost; linarith [Real.add_one_le_exp (4 : ℝ)]
  have e : N (ι (bias a : ℂ)) ≤ bias a := (h.real _).trans_eq (abs_of_pos (bias_pos a))
  have m : N (ι (a : ℂ) ^ 2 - 1) ≤ E := by
    have := h.real (a ^ 2 - 1)
    rwa [show ι ((a ^ 2 - 1 : ℝ) : ℂ) = ι (a : ℂ) ^ 2 - 1 by simp] at this
  have c1 : N (PowerSeries.coeff 1 c) ≤ 4 * E := by
    rw [hc, letter_first]
    refine (h.size.mul _ _).trans ((mul_le_mul (e.trans (bias_le a)) ((h.size.mul _ _).trans
      (mul_le_mul h.unit m (h.size.nonneg _) (by norm_num))) (h.size.nonneg _) (by norm_num)).trans_eq (by ring))
  have c2 : N (PowerSeries.coeff 2 c) ≤ 4 * E + 3 * δ := by
    have v : N ((1 + y) ^ 2) ≤ 4 := (h.size.pow _ 2).trans
      ((pow_le_pow_left₀ (h.size.nonneg _) h.unit 2).trans_eq (by norm_num))
    have q : N ((1 + y) ^ 2 * (ι (a : ℂ) ^ 2 - 1) + (1 - (1 + y) ^ 2)) ≤ 4 * E + 3 * δ :=
      (h.size.add _ _).trans (add_le_add ((h.size.mul _ _).trans (mul_le_mul v m (h.size.nonneg _) (by norm_num))) h.sub_sq)
    have p : N (ι (bias a : ℂ) * ι (a : ℂ)) ≤ 1 := by
      rw [← map_mul, ← Complex.ofReal_mul]
      exact (h.real _).trans (by rw [abs_of_nonneg (mul_nonneg (bias_pos a).le ha)]; exact bias_mul ha)
    have two : N (2 * PowerSeries.coeff 2 c) ≤ 4 * E + 3 * δ := by
      rw [hc, letter_second, ← mul_assoc]
      refine (h.size.mul _ _).trans ?_
      calc _ ≤ 1 * (4 * E + 3 * δ) := mul_le_mul p q (h.size.nonneg _) zero_le_one
        _ = _ := one_mul _
    have half : PowerSeries.coeff 2 c = algebraMap ℚ A (1 / 2) * (2 * PowerSeries.coeff 2 c) := by
      rw [← mul_assoc, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
    rw [half]
    have r := h.rat (1 / 2)
    norm_num at r
    refine (h.size.mul _ _).trans ?_
    have := h.size.nonneg (2 * PowerSeries.coeff 2 c)
    have z := mul_le_mul_of_nonneg_right r this
    norm_num at z ⊢
    linarith
  have t := tail_sum (fun l => (h.coeff_letter ha ha' 0 l)) (by simpa using letterCost_pos.le) hX hX' 3 (M + 1)
  rw [pow_zero, mul_one] at t
  have g : gain N M c X ≤ ∑ l ∈ range (M + 1 + 3), N (PowerSeries.coeff l c) * X ^ l :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ =>
      mul_nonneg (h.size.nonneg _) (pow_nonneg hX _)
  rw [sum_range_succ', sum_range_succ', sum_range_succ'] at g
  simp only [add_assoc, show 1 + (1 + 1) = 3 by rfl, zero_add, pow_zero, mul_one, pow_one, show 1 + 1 = 2 by rfl] at g
  have X2 : X ^ 2 ≤ X / 2 := by nlinarith
  have a1 := mul_le_mul_of_nonneg_right c1 hX
  have a2 := mul_le_mul_of_nonneg_right c2 (sq_nonneg X)
  have a3 : E * X ^ 2 ≤ E * (X / 2) := mul_le_mul_of_nonneg_left X2 E0
  have a4 : 0 ≤ E * X := mul_nonneg E0 hX
  have a5 : 0 ≤ δ * X ^ 2 := mul_nonneg δ0 (sq_nonneg X)
  have a6 := mul_le_mul_of_nonneg_right K a4
  have a7 := mul_le_mul_of_nonneg_right K a5
  nlinarith

/-- A letter which is absent. -/
theorem gain_absent (ha : 0 ≤ a) (ha' : a ≤ 2) {X : ℝ} (hX : 0 ≤ X) (hX' : X ≤ 1 / 2) :
    gain N M (letter (ι (bias a : ℂ)) (ι a) (1 + y) 0) X ≤
      1 + 2 * letterCost * (|a ^ 2 - 1| * X + δ * X ^ 2 + X ^ 3) := by
  refine (h.gain_growth (M := M) ha ha' hX hX').trans (add_le_add_left ?_ _)
  rw [gain_zero, letter_zero, power, ← map_mul, ← Complex.ofReal_mul]
  exact (h.real _).trans (by rw [abs_of_nonneg (mul_nonneg (bias_pos a).le ha)]; exact bias_mul ha)

end Setting

end

end Duplex.Words
