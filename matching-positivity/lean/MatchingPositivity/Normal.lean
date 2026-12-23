module

public import MatchingPositivity.Decay
public import MatchingPositivity.Decomposition
public import MatchingPositivity.Newton

/-! # The normalized matching numbers -/

@[expose] public section


open Finset

namespace MatchingPositivity

/-- the average over all configurations -/
noncomputable def avg {n d : ℕ} (F : Equiv.Perm (Pt n d) → ℝ) : ℝ :=
  (∑ π, F π) / (n * d).factorial

noncomputable def mu (n d i : ℕ) : ℝ :=
  (n.descFactorial i : ℝ) ^ 2 * d ^ (2 * i) / (i.factorial * (n * d).descFactorial i)

noncomputable def W {n d : ℕ} (π : Equiv.Perm (Pt n d)) (i : ℕ) : ℝ := mc π i / mu n d i

noncomputable def PP (n d k i : ℕ) : ℝ :=
  (i.descFactorial k * (n * d - n).descFactorial k : ℝ) /
    (n.descFactorial k * (n * d - i).descFactorial k)

noncomputable def kap (n d k : ℕ) : ℝ :=
  (n * d).descFactorial (2 * k) / (d ^ (2 * k) * n.descFactorial k * (n * d - n).descFactorial k)

noncomputable def TT {n d : ℕ} (k : ℕ) (π : Equiv.Perm (Pt n d)) : ℝ :=
  kap n d k * coefM k (gh n d k) (gh n d k) π

lemma desc_eq {a b : ℕ} (h : b ≤ a) :
    (a.descFactorial b : ℝ) = a.factorial / (a - b).factorial := by
  rw [Nat.descFactorial_eq_div h, Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le _ _))
    (by positivity)]

lemma three_le {n d : ℕ} (hd : 3 ≤ d) : 3 * n ≤ n * d := by nlinarith

lemma mu_pos {n d i : ℕ} (hd : 3 ≤ d) (hi : i ≤ n) : 0 < mu n d i := by
  have h := three_le (n := n) hd
  have h1 : 0 < n.descFactorial i := Nat.descFactorial_pos.2 hi
  have h2 : 0 < (n * d).descFactorial i := Nat.descFactorial_pos.2 (by omega)
  unfold mu; positivity

lemma bt_eq {n d i k : ℕ} (hd : 3 ≤ d) (hki : k ≤ i) (hi : i ≤ n) :
    bt n d i k = d ^ (i - k) * (n - k).factorial * (n * d - i - k).factorial /
      ((n - i).factorial * (n * d - 2 * k).factorial) := by
  have h := three_le (n := n) hd
  induction i, hki using Nat.le_induction with
  | base =>
    rw [bt, Ico_self, prod_empty, show n * d - k - k = n * d - 2 * k by omega]
    have := Nat.factorial_ne_zero (n - k)
    have := Nat.factorial_ne_zero (n * d - 2 * k)
    simp; field_simp
  | succ i hki ih =>
    have e1 : n - i = (n - (i + 1)) + 1 := by omega
    have e2 : n * d - i - k = (n * d - (i + 1) - k) + 1 := by omega
    have c1 : ((n : ℝ) - i) = ((n - (i + 1) : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hi]; push_cast; ring
    have c2 : ((n : ℝ) * d - i - k) = ((n * d - (i + 1) - k : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [bt, prod_Ico_succ_top hki, ← bt, ih (by omega), c1, c2, e1, e2, Nat.factorial_succ,
      Nat.factorial_succ, show i + 1 - k = i - k + 1 by omega, pow_succ]
    push_cast
    field_simp

lemma W_term {n d i k : ℕ} (hd : 3 ≤ d) (hki : k ≤ i) (hi : i ≤ n) :
    bt n d i k ^ 2 * ((n * d - 2 * k).choose (i - k) : ℝ) / mu n d i = PP n d k i * kap n d k := by
  have h := three_le (n := n) hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have e1 : (d : ℝ) ^ (2 * i) = d ^ (i - k) * d ^ (i - k) * d ^ (2 * k) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [bt_eq hd hki hi, mu, PP, kap, Nat.cast_choose ℝ (show i - k ≤ n * d - 2 * k by omega),
    desc_eq hi, desc_eq (show i ≤ n * d by omega), desc_eq hki, desc_eq (show k ≤ n * d - n by omega),
    desc_eq (hki.trans hi), desc_eq (show k ≤ n * d - i by omega),
    desc_eq (show 2 * k ≤ n * d by omega), show n * d - 2 * k - (i - k) = n * d - i - k by omega, e1]
  have p : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  have := p (n - k); have := p (n * d - i - k); have := p (n - i); have := p (n * d - 2 * k)
  have := p (i - k); have := p n; have := p (n * d); have := p (n * d - i); have := p i
  have := p (n * d - n); have := p (n * d - n - k)
  field_simp

theorem W_expand {n d i : ℕ} (hd : 3 ≤ d) (hi : i ≤ n) (π : Equiv.Perm (Pt n d)) :
    W π i = ∑ k ∈ range (n + 1), PP n d k i * TT k π := by
  have h := three_le (n := n) hd
  rw [W, mc_expand (by omega), sum_div, ← sum_subset (range_mono (Nat.succ_le_succ hi))]
  · refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ i := by have := mem_range.1 hk; omega
    rw [TT, ← mul_assoc, ← W_term hd hk hi]; ring
  · intro k _ hk
    have : i < k := by simpa using hk
    rw [PP, Nat.descFactorial_eq_zero_iff_lt.2 this]; simp

lemma avg_TT_mul {n d j k : ℕ} (hd : 3 ≤ d) (hj : j ≤ n) (hk : k ≤ n) (hjk : j ≠ k) :
    avg (n := n) (d := d) (fun π => TT k π * TT j π) = 0 := by
  have h := three_le (n := n) hd
  have e : ∀ π : Equiv.Perm (Pt n d), TT k π * TT j π = kap n d k * kap n d j *
      (coefM k (gh n d k) (gh n d k) π * coefM j (gh n d j) (gh n d j) π) := by
    intro π; unfold TT; ring
  rw [avg, sum_congr rfl fun π _ => e π, ← mul_sum]
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · rw [sum_coef_coef_of_lt h1 (gh_harm (by omega)) (gh_harm (by omega))]; simp
  · rw [sum_congr rfl fun π _ => mul_comm _ _,
      sum_coef_coef_of_lt h1 (gh_harm (by omega)) (gh_harm (by omega))]; simp

lemma cf_eq {n d k j : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) (hjk : j ≤ k) :
    cf n d k j = (-1) ^ (k - j) * d ^ (k - j) * (n - j).factorial * (n * d - 2 * k + 1).factorial /
      ((n - k).factorial * (n * d - k + 1 - j).factorial) := by
  have h := three_le (n := n) hd
  induction hjk using Nat.decreasingInduction with
  | self =>
    rw [cf_self, show n * d - k + 1 - k = n * d - 2 * k + 1 by omega]
    have := Nat.factorial_ne_zero (n - k)
    have := Nat.factorial_ne_zero (n * d - 2 * k + 1)
    simp; field_simp
  | of_succ j hj ih =>
    have h1 := cf_step (n := n) (d := d) hj (by omega)
    have e1 : n - j = (n - (j + 1)) + 1 := by omega
    have e2 : n * d - k + 1 - j = (n * d - k + 1 - (j + 1)) + 1 := by omega
    have c1 : ((n : ℝ) - j) = ((n - (j + 1) : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have c2 : ((n : ℝ) * d - k + 1 - j) = ((n * d - k + 1 - (j + 1) : ℕ) : ℝ) + 1 := by
      rw [show n * d - k + 1 - (j + 1) = n * d - (k + j) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [c1, c2, ih] at h1
    have p : (((n * d - k + 1 - (j + 1) : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    refine mul_right_cancel₀ p ?_
    rw [eq_neg_of_add_eq_zero_left h1, e1, e2, Nat.factorial_succ, Nat.factorial_succ,
      show k - j = k - (j + 1) + 1 by omega, pow_succ, pow_succ]
    generalize n * d - k + 1 - (j + 1) = A at *
    push_cast
    field_simp
    rw [Nat.factorial_succ A]; push_cast; ring

/-- the norm of the harmonic part, as a coefficient -/
lemma kap_norm {n d k : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) :
    kap n d k * ∑ S ∈ slice (Pt n d) k, gh n d k S ^ 2 =
      ((n * d - 2 * k + 1 : ℕ) : ℝ) / ((n * d - k + 1 : ℕ) : ℝ) *
        ((n * d).choose k / (n * d - n).choose k) * AA n d k := by
  have h := three_le (n := n) hd
  have hA : AA n d k = ∑ j ∈ range (k + 1), (-1) ^ (k - j) * ((n * d - k + 1).choose j : ℝ) *
      (1 / (d : ℝ)) ^ j * (n - j).choose (k - j) := coeff_genF _ hk (by omega)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [gh_norm (by omega), hA, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := by have := mem_range.1 hj; omega
  have p : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
  rw [cf_eq hd hk hj, kap, desc_eq hk, desc_eq (show k ≤ n * d - n by omega),
    desc_eq (show 2 * k ≤ n * d by omega), Nat.cast_choose ℝ hk, Nat.cast_choose ℝ hj,
    Nat.cast_choose ℝ (show k ≤ n * d by omega), Nat.cast_choose ℝ (show k ≤ n * d - n by omega),
    Nat.cast_choose ℝ (show j ≤ n * d - k + 1 by omega),
    Nat.cast_choose ℝ (show k - j ≤ n - j by omega), show n - j - (k - j) = n - k by omega,
    Nat.factorial_succ (n * d - 2 * k), Nat.factorial_succ (n * d - k)]
  have e1 : (d : ℝ) ^ (2 * k) = d ^ (k - j) * d ^ k * d ^ j := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have := p (n - k); have := p n; have := p (n * d); have := p (n * d - n)
  have := p (n * d - n - k); have := p k; have := p j; have := p (k - j)
  have := p (n * d - 2 * k); have := p (n * d - k); have := p (n * d - k + 1 - j)
  have := p (n - j)
  have q : (((n * d - k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [e1, one_div, inv_pow]
  push_cast
  field_simp

theorem avg_TT_sq {n d k : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) :
    avg (n := n) (d := d) (fun π => TT k π ^ 2) ≤ VV n d k := by
  have h := three_le (n := n) hd
  set θ : ℝ := ((n * d - 2 * k + 1 : ℕ) : ℝ) / ((n * d - k + 1 : ℕ) : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]; exact_mod_cast (by omega)
  have hB : (0 : ℝ) < (n * d).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  set H : ℝ := (n * d).choose k * θ with hH
  have hH0 : 0 < H := by positivity
  have hdim : H ≤ (Fintype.card (Pt n d)).choose k -
      if k = 0 then (0 : ℝ) else (Fintype.card (Pt n d)).choose (k - 1) := by
    rw [card_Pt]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [if_true, hH]; rw [sub_zero]; exact mul_le_of_le_one_right hB.le hθ1
    · rw [if_neg (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 := Nat.choose_succ_right_eq (n * d) j
      have h1' : ((n * d).choose (j + 1) : ℝ) * (j + 1) = (n * d).choose j * ((n * d - j : ℕ) : ℝ) := by
        exact_mod_cast h1
      have e1 : n * d - (j + 1) + 1 = n * d - j := by omega
      have e2 : ((n * d - 2 * (j + 1) + 1 : ℕ) : ℝ) = ((n * d - j : ℕ) : ℝ) - (j + 1) := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega)
      have p : ((n * d - j : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n * d - j := by omega
        positivity
      rw [hH, hθ, e1, e2, Nat.add_sub_cancel]
      refine le_of_eq ?_
      rw [mul_div_assoc', div_eq_iff p, mul_sub, h1', sub_mul]
  have h1 := sum_coef_sq_le (gh_harm (n := n) (d := d) (k := k) (by omega)) hH0 hdim
  rw [card_Pt] at h1
  have hf : (0 : ℝ) < (n * d).factorial := by positivity
  have h2 : avg (n := n) (d := d) (fun π => TT k π ^ 2) ≤
      kap n d k ^ 2 * ((∑ S ∈ slice (Pt n d) k, gh n d k S ^ 2) ^ 2 / H) := by
    rw [avg, div_le_iff₀ hf]
    simp only [TT, mul_pow]
    rw [← mul_sum]
    calc _ ≤ kap n d k ^ 2 * ((n * d).factorial * _) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring
  refine h2.trans ?_
  rw [← mul_div_assoc, ← mul_pow, kap_norm hd hk, ← hθ, hH, VV]
  have hB' : (0 : ℝ) < (n * d - n).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have e : (θ * (((n * d).choose k : ℝ) / (n * d - n).choose k) * AA n d k) ^ 2 /
      ((n * d).choose k * θ) =
      θ * ((n * d).choose k / ((n * d - n).choose k : ℝ) ^ 2 * AA n d k ^ 2) := by
    field_simp
  rw [e]
  refine mul_le_of_le_one_left (by positivity) hθ1

/-! ### Newton coefficients of `PP` -/

lemma fwd_inv {a : ℝ} {k : ℕ} (s m : ℕ) (h : (m : ℝ) + k + s ≤ a) :
    (fwdDiff 1)^[s] (fun m : ℕ => (∏ t ∈ range k, (a - m - t))⁻¹) m =
      (k.ascFactorial s : ℝ) / ∏ t ∈ range (k + s), (a - m - t) := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    push_cast at h
    rw [Function.iterate_succ_apply', fwdDiff, ih m (by linarith), ih (m + 1) (by push_cast; linarith)]
    have hpos : ∀ t ∈ range (k + s + 1), (a - m - t : ℝ) ≠ 0 := by
      intro t ht
      have : (t : ℝ) + 1 ≤ k + s + 1 := by exact_mod_cast mem_range.1 ht
      have : 0 < a - m - t := by linarith
      exact this.ne'
    have e1 : ∏ t ∈ range (k + (s + 1)), (a - m - t) =
        (∏ t ∈ range (k + s), (a - m - t)) * (a - m - (k + s : ℕ)) := by
      rw [← add_assoc, prod_range_succ]
    have e2 : ∏ t ∈ range (k + (s + 1)), (a - m - t) =
        (∏ t ∈ range (k + s), (a - (m + 1 : ℕ) - t)) * (a - m) := by
      rw [← add_assoc, prod_range_succ']
      congr 1
      · refine prod_congr rfl fun t _ => ?_
        push_cast; ring
      · simp
    have n0 : ∏ t ∈ range (k + (s + 1)), (a - m - t) ≠ 0 :=
      prod_ne_zero_iff.2 (by rw [← add_assoc]; exact hpos)
    have n1 : a - m - (k + s : ℕ) ≠ 0 := hpos _ (by simp)
    have n2 : a - (m : ℝ) ≠ 0 := by simpa using hpos 0 (by simp)
    have f1 : (∏ t ∈ range (k + s), (a - m - t))⁻¹ =
        (a - m - (k + s : ℕ)) / ∏ t ∈ range (k + (s + 1)), (a - m - t) := by
      rw [e1]
      have := left_ne_zero_of_mul (e1 ▸ n0)
      field_simp
    have f2 : (∏ t ∈ range (k + s), (a - (m + 1 : ℕ) - t))⁻¹ =
        (a - m) / ∏ t ∈ range (k + (s + 1)), (a - m - t) := by
      rw [e2]
      have := left_ne_zero_of_mul (e2 ▸ n0)
      field_simp
    rw [div_eq_mul_inv, div_eq_mul_inv, f1, f2, Nat.ascFactorial_succ]
    push_cast; ring

/-- Newton coefficients -/
noncomputable def MM (n d k j : ℕ) : ℝ :=
  if k ≤ j then ((n * d - n).descFactorial k : ℝ) / n.descFactorial k * n.choose j *
    (j.factorial / (j - k).factorial) * (k.ascFactorial (j - k)) /
      ∏ t ∈ range j, ((n : ℝ) * d - k - t) else 0

lemma prod_pos_aux {n d k j : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) (hj : j ≤ n) :
    0 < ∏ t ∈ range j, ((n : ℝ) * d - k - t) := by
  have h := three_le (n := n) hd
  refine prod_pos fun t ht => ?_
  have h1 : k + t + 1 ≤ n * d := by have := mem_range.1 ht; omega
  have h2 : (k : ℝ) + t + 1 ≤ n * d := by exact_mod_cast h1
  linarith

lemma MM_nonneg {n d k j : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) (hj : j ≤ n) : 0 ≤ MM n d k j := by
  have := prod_pos_aux hd hk hj
  unfold MM; split_ifs <;> positivity

lemma PP_newton {n d k : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    PP n d k i = ∑ j ∈ range (n + 1), MM n d k j * bas n j i := by
  have h := three_le (n := n) hd
  rcases Nat.lt_or_ge i k with hik | hik
  · rw [PP, Nat.descFactorial_eq_zero_iff_lt.2 hik]
    simp only [Nat.cast_zero, zero_mul, zero_div]
    symm; refine sum_eq_zero fun j _ => ?_
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [MM, if_neg (by omega), zero_mul]
    · rw [bas, Nat.choose_eq_zero_of_lt (by omega)]; simp
  set φ : ℕ → ℝ := fun m => (∏ t ∈ range k, (((n : ℝ) * d - k) - m - t))⁻¹ with hφ
  have h1 : (((n * d - i).descFactorial k : ℕ) : ℝ)⁻¹ = φ (i - k) := by
    rw [hφ]; congr 1
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    refine prod_congr rfl fun t ht => ?_
    have := mem_range.1 ht
    rw [Nat.cast_sub hik, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 := shift_eq_sum_fwdDiff_iter (1 : ℕ) φ (i - k) 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h2
  have h3 : ∀ s ∈ range (i - k + 1), ((i - k).choose s : ℝ) * (fwdDiff 1)^[s] φ 0 =
      (i - k).choose s * ((k.ascFactorial s : ℝ) / ∏ t ∈ range (k + s), ((n : ℝ) * d - k - t)) := by
    intro s hs
    have hs := mem_range.1 hs
    rw [hφ, fwd_inv]
    · simp
    · have : 0 + k + s ≤ n * d - k := by omega
      have h' : ((0 + k + s : ℕ) : ℝ) ≤ ((n * d - k : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h' ⊢; linarith
  rw [sum_congr rfl h3] at h2
  have h4 : PP n d k i = ((n * d - n).descFactorial k : ℝ) / n.descFactorial k *
      (i.descFactorial k * φ (i - k)) := by
    rw [PP, ← h1]; ring
  rw [h4, h2, mul_sum, mul_sum]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hi)), range_eq_Ico (a := i.succ),
    ← sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ i.succ), sum_eq_zero (s := Ico 0 k),
    zero_add, sum_Ico_eq_sum_range, show i.succ - k = i - k + 1 by omega]
  · refine sum_congr rfl fun s hs => ?_
    have hs := mem_range.1 hs
    rw [MM, if_pos (by omega), show k + s - k = s by omega, bas]
    have hn : (n.choose (k + s) : ℝ) ≠ 0 := by
      have := Nat.choose_pos (n := n) (k := k + s) (by omega); positivity
    have e : (i.descFactorial k : ℝ) * (i - k).choose s =
        i.choose (k + s) * ((k + s).factorial / s.factorial) := by
      rw [desc_eq hik, Nat.cast_choose ℝ (show s ≤ i - k by omega),
        Nat.cast_choose ℝ (show k + s ≤ i by omega), show i - k - s = i - (k + s) by omega]
      have p : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m => by positivity
      have := p (i - k); have := p s; have := p (i - (k + s)); have := p (k + s)
      field_simp
    calc _ = ((n * d - n).descFactorial k : ℝ) / n.descFactorial k *
        ((i.descFactorial k : ℝ) * (i - k).choose s) *
          ((k.ascFactorial s : ℝ) / ∏ t ∈ range (k + s), ((n : ℝ) * d - k - t)) := by ring
      _ = _ := by rw [e]; field_simp
  · intro j hj
    rw [MM, if_neg (by have := (mem_Ico.1 hj).2; omega), zero_mul]
  · intro j _ hj
    rw [bas, Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp

lemma MM_ratio {n d k j : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) (hj : j < n) :
    ((j : ℝ) + 1 - k) * MM n d k (j + 1) ≤ 1 / ((d : ℝ) - 1) * (j * MM n d k j) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < d - 1 := by linarith
  have h := three_le (n := n) hd
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have h0 : MM n d k j = 0 := by rw [MM, if_neg (by omega)]
    rw [h0, mul_zero, mul_zero]
    rcases Nat.lt_or_ge (j + 1) k with h1 | h1
    · rw [MM, if_neg (by omega), mul_zero]
    · have : (k : ℝ) = j + 1 := by exact_mod_cast (by omega : k = j + 1)
      rw [this]; simp
  have hM := MM_nonneg (n := n) (d := d) (k := k) (j := j) hd hk hj.le
  have hN : 0 < (n : ℝ) * d - k - j := by
    have : (k : ℝ) + j + 1 ≤ n * d := by exact_mod_cast (by omega : k + j + 1 ≤ n * d)
    linarith
  have e : ((j : ℝ) + 1 - k) * MM n d k (j + 1) =
      ((n : ℝ) - j) / ((n : ℝ) * d - k - j) * (j * MM n d k j) := by
    rw [MM, if_pos (by omega), MM, if_pos hjk, prod_range_succ, show j + 1 - k = j - k + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.ascFactorial_succ]
    have h1 : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * ((n : ℝ) - j) := by
      have := Nat.choose_succ_right_eq n j
      rw [← Nat.cast_sub hj.le]; exact_mod_cast this
    have p1 := (prod_pos_aux (j := j) hd hk hj.le).ne'
    have p2 : ((j - k : ℕ) : ℝ) = j - k := Nat.cast_sub hjk
    have p3 : ((j : ℝ) - k + 1) ≠ 0 := by
      have : (k : ℝ) ≤ j := by exact_mod_cast hjk
      linarith
    have p4 := hN.ne'
    push_cast
    rw [p2]
    have e5 : (k : ℝ) + (j - k) = j := by ring
    rw [e5, show (j : ℝ) + 1 - k = j - k + 1 by ring]
    have p5 : ((j - k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (((n * d - n).descFactorial k : ℝ) * (n.descFactorial k : ℝ)⁻¹ * j *
      k.ascFactorial (j - k)) * h1
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ hN hD]
  have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ j := by positivity
  nlinarith

/-- the Newton norm of `PP` -/
theorem PP_norm {n d k : ℕ} (hd : 3 ≤ d) (hk : k ≤ n) {R : ℝ} (hR : 1 ≤ R) (hR2 : R < d - 1) :
    nnorm n R (PP n d k) ≤ Real.exp (1 / (1 - R / (d - 1)) * (R - 1)) ^ k := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ) < d - 1 := by linarith
  set κ := 1 / (1 - R / ((d : ℝ) - 1)) with hκ
  have hRD : R / ((d : ℝ) - 1) < 1 := (div_lt_one hD).2 hR2
  have hκ0 : 0 < κ := by rw [hκ]; exact one_div_pos.2 (by linarith)
  set φ : ℝ → ℝ := fun r => ∑ j ∈ range (n + 1), MM n d k j * r ^ j with hφ
  have hM : ∀ j ∈ range (n + 1), 0 ≤ MM n d k j := fun j hj =>
    MM_nonneg hd hk (by have := mem_range.1 hj; omega)
  have e1 : nnorm n R (PP n d k) = φ R := by
    rw [nnorm_repr fun i hi => PP_newton hd hk hi]
    exact sum_congr rfl fun j hj => by rw [abs_of_nonneg (hM j hj)]
  have e2 : φ 1 = 1 := by
    have h1 := PP_newton hd hk (le_refl n)
    have h2 : PP n d k n = 1 := by
      have a1 : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.2 hk
      have a2 : (0 : ℝ) < (n * d - n).descFactorial k := by
        exact_mod_cast Nat.descFactorial_pos.2 (by have := three_le (n := n) hd; omega)
      rw [PP, div_self (by positivity)]
    rw [h2] at h1
    simp only [hφ, one_pow, mul_one]
    rw [h1]
    refine sum_congr rfl fun j hj => ?_
    have : (0 : ℝ) < n.choose j := by
      exact_mod_cast Nat.choose_pos (by have := mem_range.1 hj; omega)
    rw [bas, div_self this.ne', mul_one]
  have hd1 : ∀ r, HasDerivAt φ (∑ j ∈ range (n + 1), MM n d k j * (j * r ^ (j - 1))) r := by
    intro r
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j r).const_mul _
  -- the differential inequality
  have hineq : ∀ r ∈ Set.Icc 1 R, (∑ j ∈ range (n + 1), MM n d k j * (j * r ^ (j - 1))) ≤
      κ * k * φ r := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    set φ' := ∑ j ∈ range (n + 1), MM n d k j * (j * r ^ (j - 1))
    have g1 : r * φ' = ∑ j ∈ range (n + 1), j * MM n d k j * r ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    have g2 : r * φ' - k * φ r ≤ 1 / ((d : ℝ) - 1) * r * (r * φ') := by
      have s1 : r * φ' - k * φ r = ∑ j ∈ range (n + 1), ((j : ℝ) - k) * MM n d k j * r ^ j := by
        rw [g1, hφ, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [s1, sum_range_succ']
      have s2 : (((0 : ℕ) : ℝ) - k) * MM n d k 0 * r ^ 0 ≤ 0 := by
        have := hM 0 (by simp)
        have : (0 : ℝ) ≤ k := by positivity
        simp; positivity
      have s3 : ∑ j ∈ range n, (((j + 1 : ℕ) : ℝ) - k) * MM n d k (j + 1) * r ^ (j + 1) ≤
          ∑ j ∈ range n, 1 / ((d : ℝ) - 1) * r * (j * MM n d k j * r ^ j) := by
        refine sum_le_sum fun j hj => ?_
        have := mul_le_mul_of_nonneg_right (MM_ratio hd hk (mem_range.1 hj))
          (show 0 ≤ r ^ (j + 1) by positivity)
        push_cast; rw [pow_succ] at *; linarith
      have s4 : ∑ j ∈ range n, 1 / ((d : ℝ) - 1) * r * (j * MM n d k j * r ^ j) ≤
          1 / ((d : ℝ) - 1) * r * (r * φ') := by
        rw [← mul_sum, g1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_range_succ]
        have := hM n (by simp)
        have : 0 ≤ n * MM n d k n * r ^ n := by positivity
        linarith
      exact (add_le_add (s3.trans s4) s2).trans (by rw [add_zero])
    have hφ0 : 0 ≤ φ r := sum_nonneg fun j hj => mul_nonneg (hM j hj) (by positivity)
    have hφ'0 : 0 ≤ φ' := sum_nonneg fun j hj => mul_nonneg (hM j hj) (by positivity)
    have g3 : r / ((d : ℝ) - 1) ≤ R / (d - 1) := by gcongr; exact hr.2
    have g4 : φ' * (1 - R / ((d : ℝ) - 1)) ≤ k * φ r := by
      have : 1 / ((d : ℝ) - 1) * r = r / (d - 1) := by ring
      rw [this] at g2
      have h5 : r * φ' * (1 - R / ((d : ℝ) - 1)) ≤ k * φ r := by nlinarith [mul_nonneg hr0.le hφ'0]
      have h6 : φ' * (1 - R / ((d : ℝ) - 1)) ≤ r * φ' * (1 - R / ((d : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        nlinarith [hr.1]
      linarith
    rw [hκ, one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]; exact g4
  -- integration
  have hanti : AntitoneOn (fun r => φ r * Real.exp (-(κ * k) * r)) (Set.Icc 1 R) := by
    have hd2 : ∀ r, HasDerivAt (fun r => φ r * Real.exp (-(κ * k) * r))
        ((∑ j ∈ range (n + 1), MM n d k j * (j * r ^ (j - 1))) * Real.exp (-(κ * k) * r) +
          φ r * (Real.exp (-(κ * k) * r) * (-(κ * k)))) r := by
      intro r
      have : HasDerivAt (fun r : ℝ => -(κ * k) * r) (-(κ * k)) r := by
        simpa using (hasDerivAt_id r).const_mul (-(κ * k))
      exact (hd1 r).mul this.exp
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 R)
      (fun r _ => (hd2 r).continuousAt.continuousWithinAt)
      (fun r _ => (hd2 r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [(hd2 r).deriv]
    have := hineq r (interior_subset hr)
    have hE := Real.exp_pos (-(κ * k) * r)
    nlinarith
  have := hanti (Set.mem_Icc.2 ⟨le_rfl, hR⟩) (Set.mem_Icc.2 ⟨hR, le_rfl⟩) hR
  simp only [e2, one_mul] at this
  rw [e1, ← Real.exp_nat_mul]
  have hE := Real.exp_pos (-(κ * k) * R)
  calc φ R = φ R * Real.exp (-(κ * k) * R) * (Real.exp (-(κ * k) * R))⁻¹ := by field_simp
    _ ≤ Real.exp (-(κ * k) * 1) * (Real.exp (-(κ * k) * R))⁻¹ := by gcongr
    _ = _ := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring

end MatchingPositivity
