module

public import GrayFine.Defs

/-!
# Elementary symmetric functions of positive numbers: the inequality in one variable of Lemma 3.4

Newton's inequalities are proved by adding one number at a time; no analysis of roots is used.
-/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace GrayFine
namespace Sym

variable {ι : Type*} (x : ι → ℝ)

def es (T : Finset ι) (k : ℕ) : ℝ := ∑ S ∈ T.powersetCard k, ∏ i ∈ S, x i

/-- The normalized symmetric function; it vanishes for `k > |T|`. -/
def E (T : Finset ι) (k : ℕ) : ℝ := es x T k / (T.card.choose k)

lemma es_zero (T : Finset ι) : es x T 0 = 1 := by simp [es]

lemma es_insert {a : ι} {T : Finset ι} (ha : a ∉ T) (k : ℕ) :
    es x (insert a T) (k + 1) = es x T (k + 1) + x a * es x T k := by
  unfold es
  rw [powersetCard_succ_insert ha, sum_union, sum_image]
  · congr 1
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    exact prod_insert fun h => ha ((mem_powersetCard.mp hS).1 h)
  · intro S hS S' hS' h
    have h1 : a ∉ S := fun hh => ha ((mem_powersetCard.mp hS).1 hh)
    have h2 : a ∉ S' := fun hh => ha ((mem_powersetCard.mp hS').1 hh)
    rw [← erase_insert h1, ← erase_insert h2, h]
  · refine disjoint_left.mpr fun S hS hS' => ?_
    obtain ⟨S', -, rfl⟩ := mem_image.mp hS'
    exact ha ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))

lemma E_zero (T : Finset ι) : E x T 0 = 1 := by simp [E, es_zero]

lemma E_big {T : Finset ι} {k : ℕ} (h : T.card < k) : E x T k = 0 := by
  unfold E
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero]

lemma es_eq {T : Finset ι} {k : ℕ} (h : k ≤ T.card) : es x T k = T.card.choose k * E x T k := by
  have : (T.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  unfold E
  field_simp

variable {x}

lemma E_pos (hx : ∀ i, 0 < x i) {T : Finset ι} {k : ℕ} (h : k ≤ T.card) : 0 < E x T k := by
  refine div_pos (sum_pos (fun S _ => prod_pos fun i _ => hx i) (powersetCard_nonempty.mpr h)) ?_
  exact_mod_cast Nat.choose_pos h

lemma E_nonneg (hx : ∀ i, 0 < x i) (T : Finset ι) (k : ℕ) : 0 ≤ E x T k :=
  div_nonneg (sum_nonneg fun S _ => prod_nonneg fun i _ => (hx i).le) (Nat.cast_nonneg _)

variable (x) in
/-- One more number. -/
lemma E_insert {a : ι} {T : Finset ι} (ha : a ∉ T) {j : ℕ} (hj : j ≤ T.card + 1) :
    ((T.card : ℝ) + 1) * E x (insert a T) j =
      ((T.card : ℝ) + 1 - j) * E x T j + (j : ℝ) * x a * E x T (j - 1) := by
  set n := T.card with hn
  cases j with
  | zero =>
      rw [E_zero, E_zero]
      simp
  | succ k =>
    have hk : k ≤ n := by omega
    have hcard : (insert a T).card = n + 1 := card_insert_of_notMem ha
    have c1 : ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = ((n : ℝ) + 1) * (n.choose k) := by
      have := Nat.add_one_mul_choose_eq n k
      exact_mod_cast this.symm
    have p0 : (((n + 1).choose (k + 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ n + 1)).ne'
    have second : es x T k = (n.choose k : ℝ) * E x T k := es_eq x hk
    have first : ((n + 1).choose (k + 1) : ℝ) * (((n : ℝ) - k) * E x T (k + 1)) =
        ((n : ℝ) + 1) * es x T (k + 1) := by
      rcases hk.lt_or_eq with h | h
      · have h' : k + 1 ≤ T.card := by omega
        rw [es_eq x h', ← hn]
        have c2 : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k) * ((n : ℝ) - k) := by
          have := Nat.choose_succ_right_eq n k
          have h2 : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by rw [this]
          push_cast [Nat.cast_sub hk] at h2
          exact h2
        have key : ((n + 1).choose (k + 1) : ℝ) * ((n : ℝ) - k) = ((n : ℝ) + 1) * (n.choose (k + 1)) := by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          refine mul_right_cancel₀ hk1 ?_
          linear_combination ((n : ℝ) - k) * c1 - ((n : ℝ) + 1) * c2
        linear_combination E x T (k + 1) * key
      · have h0 : es x T (k + 1) = 0 := by
          unfold es
          rw [powersetCard_eq_empty.mpr (by omega), sum_empty]
        rw [h0, h]
        simp
    unfold E at first second ⊢
    rw [hcard, es_insert x ha, Nat.add_sub_cancel]
    have e : ((n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) = (n : ℝ) - k := by push_cast; ring
    rw [e]
    refine mul_left_cancel₀ p0 ?_
    have l : ((n + 1).choose (k + 1) : ℝ) * (((n : ℝ) + 1) * ((es x T (k + 1) + x a * es x T k) /
        ((n + 1).choose (k + 1)))) = ((n : ℝ) + 1) * (es x T (k + 1) + x a * es x T k) := by
      field_simp
    rw [l]
    push_cast
    rw [← hn]
    linear_combination (-1 : ℝ) * first - x a * (es x T k / (n.choose k)) * c1
      + x a * ((n : ℝ) + 1) * second

/-- **Newton's inequalities.** -/
lemma newton (hx : ∀ i, 0 < x i) (T : Finset ι) : ∀ j, E x T j * E x T (j + 2) ≤ E x T (j + 1) ^ 2 := by
  induction T using Finset.induction with
  | empty =>
    intro j
    rw [E_big x (T := ∅) (k := j + 2) (by simp), mul_zero]
    positivity
  | insert a T ha ih =>
    intro j
    set n := T.card with hn
    have hcard : (insert a T).card = n + 1 := card_insert_of_notMem ha
    rcases lt_or_ge n (j + 1) with h | h
    · rw [E_big x (T := insert a T) (k := j + 2) (by omega), mul_zero]
      positivity
    have h0 := E_insert x ha (j := j) (by omega)
    have h1 := E_insert x ha (j := j + 1) (by omega)
    have h2 := E_insert x ha (j := j + 2) (by omega)
    rw [← hn] at h0 h1 h2
    have e1 : j + 1 - 1 = j := by omega
    have e2 : j + 2 - 1 = j + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    push_cast at h1 h2
    set A0 := E x T (j - 1) with hA0
    set A1 := E x T j with hA1
    set A2 := E x T (j + 1) with hA2
    set A3 := E x T (j + 2) with hA3
    have d1 : 0 ≤ A2 ^ 2 - A1 * A3 := by linarith [ih j]
    have d0 : 0 ≤ (j : ℝ) * ((j : ℝ) + 2) * (A1 ^ 2 - A0 * A2) := by
      cases j with
      | zero => simp
      | succ i =>
        have h := ih i
        have e : A0 = E x T i := by rw [hA0, Nat.add_sub_cancel]
        refine mul_nonneg (by positivity) ?_
        rw [e]
        exact sub_nonneg.mpr h
    have dG : 0 ≤ (j : ℝ) * (A1 * A2 - A0 * A3) := by
      cases j with
      | zero => simp
      | succ i =>
        have e : A0 = E x T i := by rw [hA0, Nat.add_sub_cancel]
        refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
        rcases lt_or_ge n (i + 1 + 2) with h3 | h3
        · have : A3 = 0 := E_big x (by omega)
          rw [this, mul_zero]
          exact mul_nonneg (E_nonneg hx _ _) (E_nonneg hx _ _)
        have p1 : 0 < A1 := E_pos hx (by omega)
        have p2 : 0 < A2 := E_pos hx (by omega)
        have q1 : A0 * A2 ≤ A1 ^ 2 := by rw [e]; exact ih i
        have q2 : A1 * A3 ≤ A2 ^ 2 := ih (i + 1)
        have q3 := mul_le_mul q1 q2 (mul_nonneg p1.le (E_nonneg hx _ _)) (sq_nonneg _)
        refine le_of_mul_le_mul_left ?_ (mul_pos p1 p2)
        refine le_trans (le_of_eq (by ring)) (q3.trans_eq (by ring))
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hm : 0 ≤ ((n : ℝ) - j) ^ 2 - 1 := by nlinarith
    have hm' : 0 ≤ (n : ℝ) - j - 1 := by linarith
    have ha0 : 0 ≤ x a := (hx a).le
    have key : (((n : ℝ) + 1 - j) * A1 + j * x a * A0) * (((n : ℝ) + 1 - (j + 2)) * A3 + (j + 2) * x a * A2) ≤
        (((n : ℝ) + 1 - (j + 1)) * A2 + (j + 1) * x a * A1) ^ 2 := by
      have t1 := mul_nonneg hm d1
      have t2 := mul_nonneg (sq_nonneg (x a)) d0
      have t3 := mul_nonneg (mul_nonneg ha0 hm') dG
      nlinarith [sq_nonneg (A2 - x a * A1)]
    rw [← h0, ← h1, ← h2] at key
    have hp : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    refine le_trans (le_of_eq (by ring)) (key.trans_eq (by ring))

/-- The tangent line of the logarithm of a log-concave sequence. -/
lemma E_le_geom (hx : ∀ i, 0 < x i) {T : Finset ι} {k : ℕ} (hk : k < T.card) (j : ℕ) :
    E x T j ≤ E x T k * (E x T (k + 1) / E x T k) ^ ((j : ℤ) - k) := by
  set μ := E x T (k + 1) / E x T k with hμ
  have pk : 0 < E x T k := E_pos hx hk.le
  have pμ : 0 < μ := div_pos (E_pos hx hk) pk
  rcases lt_or_ge T.card j with hj | hj
  · rw [E_big x hj]
    exact mul_nonneg pk.le (zpow_nonneg pμ.le _)
  -- the ratios decrease
  have step : ∀ i, i + 1 < T.card → E x T (i + 2) / E x T (i + 1) ≤ E x T (i + 1) / E x T i := by
    intro i hi
    rw [div_le_div_iff₀ (E_pos hx hi.le) (E_pos hx (by omega))]
    have := newton hx T i
    nlinarith
  have anti : ∀ i i', i ≤ i' → i' < T.card → E x T (i' + 1) / E x T i' ≤ E x T (i + 1) / E x T i := by
    intro i i' h
    induction i', h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m hm ih => exact fun h' => (step m h').trans (ih (by omega))
  have up : ∀ m, k + m ≤ T.card → E x T (k + m) ≤ E x T k * μ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := anti k (k + m) (by omega) (by omega)
      have p := E_pos hx (show k + m ≤ T.card by omega)
      rw [← hμ, div_le_iff₀ p] at h2
      refine h2.trans ?_
      refine (mul_le_mul_of_nonneg_left h1 pμ.le).trans_eq ?_
      ring
  have down : ∀ m, m ≤ k → E x T (k - m) * μ ^ m ≤ E x T k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro h
      refine le_trans ?_ (ih (by omega))
      have h2 := anti (k - (m + 1)) k (by omega) hk
      have e : k - (m + 1) + 1 = k - m := by omega
      rw [← hμ, e] at h2
      have p := E_pos hx (show k - (m + 1) ≤ T.card by omega)
      rw [le_div_iff₀ p] at h2
      rw [pow_succ']
      rw [← mul_assoc, mul_comm (E x T (k - (m + 1)))]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg pμ.le _)
  rcases le_total k j with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (((k + m : ℕ) : ℤ) - k) = (m : ℤ) := by push_cast; ring
    rw [e, zpow_natCast]
    exact up m hj
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    have e : ((j : ℤ) - k) = -(m : ℤ) := by rw [hm]; push_cast; ring
    rw [e, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos pμ _)]
    have := down m (by omega)
    have e' : k - m = j := by omega
    rwa [e'] at this

lemma sum_es (T : Finset ι) (t : ℝ) : ∏ i ∈ T, (1 + x i * t) = ∑ j ∈ range (T.card + 1), es x T j * t ^ j := by
  rw [prod_one_add, sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  rw [es, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]

/-- **The inequality in one variable**: the coefficient `k` against the value at the right point. -/
lemma es_ge_value (hx : ∀ i, 0 < x i) {T : Finset ι} {k : ℕ} (hk0 : 0 < k) (hk : k < T.card) :
    ∃ t : ℝ, 0 < t ∧ (T.card.choose k : ℝ) * (k / T.card) ^ k * (1 - k / T.card) ^ (T.card - k) *
      (∏ i ∈ T, (1 + x i * t)) ≤ es x T k * t ^ k := by
  set n := T.card with hn
  set μ := E x T (k + 1) / E x T k with hμ
  have pk : 0 < E x T k := E_pos hx hk.le
  have pμ : 0 < μ := div_pos (E_pos hx hk) pk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hk0.trans hk
  have hnk : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hk)
  set t : ℝ := k / (μ * ((n : ℝ) - k)) with ht
  have pt : 0 < t := div_pos hk' (mul_pos pμ hnk)
  refine ⟨t, pt, ?_⟩
  have h1 : ∏ i ∈ T, (1 + x i * t) ≤ E x T k / μ ^ k * (1 + μ * t) ^ n := by
    rw [sum_es, ← hn, add_comm (1 : ℝ) (μ * t), add_pow, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ n := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h2 := E_le_geom hx (T := T) (k := k) hk j
    rw [← hμ, zpow_sub₀ pμ.ne', zpow_natCast, zpow_natCast] at h2
    rw [es_eq x (hn ▸ hj'), ← hn, one_pow, mul_one, mul_pow]
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (n.choose j)))
      (pow_nonneg pt.le j)
    refine h3.trans_eq ?_
    ring
  have h4 : 1 + μ * t = n / ((n : ℝ) - k) := by
    rw [ht]
    field_simp
    ring
  have h5 : es x T k = n.choose k * E x T k := es_eq x hk.le
  have h6 : (1 : ℝ) - k / n = ((n : ℝ) - k) / n := by field_simp
  have h7 : ((k : ℝ) / n) ^ k * (1 - k / n) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - k)) ^ n / μ ^ k = t ^ k := by
    have e : ((n : ℝ) / ((n : ℝ) - k)) ^ n =
        ((n : ℝ) / ((n : ℝ) - k)) ^ k * ((n : ℝ) / ((n : ℝ) - k)) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk.le]
    have e1 : (1 - (k : ℝ) / n) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - k)) ^ (n - k) = 1 := by
      rw [h6, ← mul_pow]
      have : ((n : ℝ) - k) / n * (n / ((n : ℝ) - k)) = 1 := by field_simp
      rw [this, one_pow]
    have e2 : (k : ℝ) / n * (n / ((n : ℝ) - k)) / μ = t := by
      rw [ht]
      field_simp
    rw [e]
    have : ((k : ℝ) / n) ^ k * (1 - k / n) ^ (n - k) *
        (((n : ℝ) / ((n : ℝ) - k)) ^ k * ((n : ℝ) / ((n : ℝ) - k)) ^ (n - k)) / μ ^ k =
        (((k : ℝ) / n * (n / ((n : ℝ) - k)) / μ) ^ k) *
          ((1 - (k : ℝ) / n) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - k)) ^ (n - k)) := by
      simp only [div_pow, mul_pow]
      ring
    rw [this, e1, e2, mul_one]
  have hc : 0 ≤ (n.choose k : ℝ) * (k / n) ^ k * (1 - k / n) ^ (n - k) := by
    have : 0 ≤ 1 - (k : ℝ) / n := by
      rw [h6]
      positivity
    positivity
  refine (mul_le_mul_of_nonneg_left h1 hc).trans (le_of_eq ?_)
  rw [h4, h5, ← h7]
  ring

/-- The inequality between the arithmetic and geometric means for one factor. -/
lemma log_one_add_ge {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hy1 : y ≤ 1) : y * log a + hh y ≤ log (1 + a) := by
  unfold hh
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simp
    exact log_nonneg (by linarith)
  rcases hy1.eq_or_lt with h' | h'
  · rw [h']
    simp
    exact log_le_log ha (by linarith)
  have h1 : 0 < 1 - y := by linarith
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (div_pos ha h))
    (Set.mem_Ioi.mpr (one_div_pos.mpr h1)) hy h1.le (by ring)
  simp only [smul_eq_mul] at c
  have e : y * (a / y) + (1 - y) * (1 / (1 - y)) = 1 + a := by
    field_simp
    ring
  rw [e, log_div ha.ne' h.ne', one_div, log_inv] at c
  linarith

/-- **The capacity of an elementary symmetric function.** -/
theorem es_ge (hx : ∀ i, 0 < x i) (T : Finset ι) (k : ℕ) (y : ι → ℝ) (hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ 1)
    (hsum : ∑ i ∈ T, y i = k) :
    (T.card.choose k : ℝ) * (k / T.card) ^ k * (1 - k / T.card) ^ (T.card - k) *
      exp (∑ i ∈ T, hh (y i)) * (∏ i ∈ T, x i ^ y i) ≤ es x T k := by
  have hkn : k ≤ T.card := by
    have h := sum_le_sum (s := T) (f := y) (g := fun _ => (1 : ℝ)) fun i hi => (hy i hi).2
    rw [hsum, sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : ∀ i ∈ T, y i = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i hi => (hy i hi).1).mp (by rw [hsum, Nat.cast_zero])
    have h1 : ∑ i ∈ T, hh (y i) = 0 := sum_eq_zero fun i hi => by rw [h0 i hi]; simp [hh]
    have h2 : ∏ i ∈ T, x i ^ y i = 1 := prod_eq_one fun i hi => by rw [h0 i hi, rpow_zero]
    rw [h1, h2, es_zero]
    simp
  rcases hkn.lt_or_eq with hk | hk
  swap
  · have h0 : ∀ i ∈ T, y i = 1 := by
      have h : ∑ i ∈ T, (1 - y i) = 0 := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hsum, hk, sub_self]
      intro i hi
      have := (sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.mpr (hy i hi).2).mp h i hi
      linarith
    have h1 : ∑ i ∈ T, hh (y i) = 0 := sum_eq_zero fun i hi => by rw [h0 i hi]; simp [hh]
    have h2 : ∏ i ∈ T, x i ^ y i = ∏ i ∈ T, x i := prod_congr rfl fun i hi => by rw [h0 i hi, rpow_one]
    have h3 : es x T k = ∏ i ∈ T, x i := by
      rw [es, hk, powersetCard_self, sum_singleton]
    have h4 : (T.card : ℝ) ≠ 0 := by
      have : 0 < T.card := hk ▸ hk0
      exact_mod_cast this.ne'
    rw [h1, h2, h3, hk, Nat.choose_self, div_self h4, Nat.sub_self, exp_zero]
    simp
  obtain ⟨t, pt, h⟩ := es_ge_value hx hk0 hk
  have hg : exp (∑ i ∈ T, hh (y i)) * (∏ i ∈ T, x i ^ y i) * t ^ k ≤ ∏ i ∈ T, (1 + x i * t) := by
    have pl : 0 < exp (∑ i ∈ T, hh (y i)) * (∏ i ∈ T, x i ^ y i) * t ^ k :=
      mul_pos (mul_pos (exp_pos _) (prod_pos fun i _ => rpow_pos_of_pos (hx i) _)) (pow_pos pt _)
    have pr : 0 < ∏ i ∈ T, (1 + x i * t) := prod_pos fun i _ => by
      have := mul_pos (hx i) pt
      linarith
    rw [← log_le_log_iff pl pr, log_mul (mul_pos (exp_pos _) (prod_pos fun i _ => rpow_pos_of_pos (hx i) _)).ne'
      (pow_pos pt _).ne', log_mul (exp_pos _).ne' (prod_pos fun i _ => rpow_pos_of_pos (hx i) _).ne', log_exp,
      log_prod (fun i _ => (rpow_pos_of_pos (hx i) _).ne'), log_prod (fun i _ => by
        have := mul_pos (hx i) pt
        positivity), log_pow, ← hsum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := log_one_add_ge (mul_pos (hx i) pt) (hy i hi).1 (hy i hi).2
    rw [log_mul (hx i).ne' pt.ne'] at this
    rw [log_rpow (hx i)]
    linarith
  have hc : 0 ≤ (T.card.choose k : ℝ) * (k / T.card) ^ k * (1 - k / T.card) ^ (T.card - k) := by
    have h1 : (k : ℝ) / T.card ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hk0.trans hk)]
      exact_mod_cast hk.le
    have : 0 ≤ 1 - (k : ℝ) / T.card := by linarith
    positivity
  refine le_of_mul_le_mul_right ?_ (pow_pos pt k)
  refine le_trans ?_ h
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hg hc)

end Sym
end GrayFine
