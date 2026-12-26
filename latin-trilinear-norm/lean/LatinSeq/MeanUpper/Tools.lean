module

public import LatinSeq.MeanUpper.Count

@[expose] public section

/-!
# Tools for the upper bound on the mean: the norm after adding a matching, `Z = n! p^n W(1)`, elementary bounds
-/

namespace LatinSeq.MeanUpper

open Finset Equiv Filter LatinSeq.Moments
open LatinSeq.Counting (mg)
open scoped Classical Topology

noncomputable section

variable {n j : ℕ}

/-! ## The norm -/

lemma normBound_iff (hj1 : 1 ≤ j) (hjn : j ≤ n) (c : ℝ) (G : Bip n) : NormBound c n j G ↔
    ∀ x : Fin n → ℝ, ∑ u, (∑ s, cen j G (u, s) * x s) ^ 2 ≤ (c * ((j : ℝ) ^ (-(1 / 3 : ℝ)) * j)) ^ 2 * ∑ u, x u ^ 2 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have row : ∀ (x : Fin n → ℝ) u, ∑ s, Ymat G (pdens n j) u s / n * x s = (∑ s, cen j G (u, s) * x s) / j := by
    intro x u
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    unfold Ymat cen pdens
    split_ifs <;> field_simp
    ring
  unfold NormBound
  refine forall_congr' fun x => ?_
  rw [sum_congr rfl fun u _ => by rw [row x u, div_pow], ← sum_div, div_le_iff₀ (pow_pos hj0 2)]
  have e : (c * (j : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * (∑ u, x u ^ 2) * (j : ℝ) ^ 2 =
      (c * ((j : ℝ) ^ (-(1 / 3 : ℝ)) * j)) ^ 2 * ∑ u, x u ^ 2 := by ring
  rw [e]

lemma scale_eq (hj1 : 1 ≤ j) : (j : ℝ) ^ (-(1 / 3 : ℝ)) * j = (j : ℝ) ^ (2 / 3 : ℝ) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  nth_rewrite 2 [← Real.rpow_one (j : ℝ)]
  rw [← Real.rpow_add hj0]
  norm_num

/-- Adding a perfect matching to a graph of degree `j - 1`. -/
lemma norm_transfer (hj : 2 ≤ j) (hjn : j ≤ n) {G : Bip n} {σ : Perm (Fin n)} (hσ : ∀ c, ¬G c (σ c))
    (h : NormBound (1 / 2) n (j - 1) G) : NormBound 2 n j (G ⊔ mg σ) := by
  rw [normBound_iff (by omega) (by omega), scale_eq (by omega)] at h
  rw [normBound_iff (by omega) hjn, scale_eq (by omega)]
  intro x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hi : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  set S := ∑ u, x u ^ 2 with hS
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  set μ := (∑ u, x u) / n with hμ
  have ent : ∀ u s, cen j (G ⊔ mg σ) (u, s) = cen (j - 1) G (u, s) + ((if σ u = s then 1 else 0) - 1 / n) := by
    intro u s
    have pd : pdens n j = pdens n (j - 1) + 1 / n := by rw [pdens, pdens, hi]; ring
    unfold cen
    rw [pd]
    have q : (G ⊔ mg σ) u s ↔ G u s ∨ σ u = s := Iff.rfl
    simp only [q]
    by_cases h2 : σ u = s
    · have h1 : ¬G u s := h2 ▸ hσ u
      rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
    · by_cases h1 : G u s
      · rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]; ring
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
  have row : ∀ u, ∑ s, cen j (G ⊔ mg σ) (u, s) * x s = (∑ s, cen (j - 1) G (u, s) * x s) + (x (σ u) - μ) := by
    intro u
    simp only [ent, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_univ _), ← mul_sum, hμ]
    ring
  have b : ∑ u, (x (σ u) - μ) ^ 2 ≤ S := by
    rw [Equiv.sum_comp σ fun u => (x u - μ) ^ 2]
    have e : ∑ u, (x u - μ) ^ 2 = S - n * μ ^ 2 := by
      have e1 : ∑ u, x u = n * μ := by rw [hμ]; field_simp
      have e2 : ∀ u, (x u - μ) ^ 2 = x u ^ 2 - 2 * μ * x u + μ ^ 2 := fun u => by ring
      simp only [e2]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hS]
      ring
    rw [e]
    have : 0 ≤ (n : ℝ) * μ ^ 2 := by positivity
    linarith
  set J := (j : ℝ) ^ (2 / 3 : ℝ) with hJ
  have J1 : 1 ≤ J := Real.one_le_rpow hj1r (by norm_num)
  have IJ : ((j - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ J :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) (by norm_num)
  have I0 : 0 ≤ ((j - 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have a := (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left IJ (by norm_num : (0 : ℝ) ≤ 1 / 2)) 2) S0)
  rw [sum_congr rfl fun u _ => by rw [row u]]
  have two : ∀ α β : ℝ, (α + β) ^ 2 ≤ 2 * α ^ 2 + 2 * β ^ 2 := fun α β => by nlinarith [sq_nonneg (α - β)]
  refine (sum_le_sum fun u _ => two _ _).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have J2 : 1 ≤ J ^ 2 := one_le_pow₀ J1
  have := mul_le_mul_of_nonneg_right J2 S0
  nlinarith

/-! ## Elementary facts -/

/-- `Z G = n! p^n W_G(1)`. -/
lemma Z_eq (hj1 : 1 ≤ j) (hjn : j ≤ n) (G : Bip n) :
    (Z G : ℝ) = n.factorial * pdens n j ^ n * (Wpoly G (pdens n j)).eval 1 := by
  have hp := pdens_pos hj1 hjn
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have e : ∀ σ : Perm (Fin n), (∏ c, (1 + Ymat G (pdens n j) c (σ c))) =
      if ∀ c, G c (σ c) then ((pdens n j)⁻¹) ^ n else 0 := by
    intro σ
    by_cases h : ∀ c, G c (σ c)
    · rw [if_pos h, prod_congr rfl fun c _ => show 1 + Ymat G (pdens n j) c (σ c) = (pdens n j)⁻¹ by
        rw [Ymat, if_pos (h c)]; ring]
      rw [prod_const, card_univ, Fintype.card_fin]
    · rw [if_neg h]
      push Not at h
      obtain ⟨c, hc⟩ := h
      exact prod_eq_zero (mem_univ c) (by rw [Ymat, if_neg hc]; ring)
  have ev : (Wpoly G (pdens n j)).eval 1 = (n.factorial : ℝ)⁻¹ * (Z G * ((pdens n j)⁻¹) ^ n) := by
    unfold Wpoly
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    have : ∀ σ : Perm (Fin n), Polynomial.eval 1
        (∏ c, (1 + Polynomial.C (Ymat G (pdens n j) c (σ c)) * Polynomial.X)) =
        if ∀ c, G c (σ c) then ((pdens n j)⁻¹) ^ n else 0 := by
      intro σ
      rw [← e σ, Polynomial.eval_prod]
      exact prod_congr rfl fun c _ => by simp
    rw [sum_congr rfl fun σ _ => this σ, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [ev, inv_pow]
  field_simp

lemma log_bound {z A l V ν : ℝ} (hz : 0 < z) (hA : 0 < A) (h : z ≤ A * Real.exp l * (1 + V) + ν * z)
    (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 2) : Real.log z ≤ Real.log A + l + V + 2 * ν := by
  have h1 : 1 ≤ (1 - ν) * Real.exp (2 * ν) := by
    have a := Real.add_one_le_exp (2 * ν)
    have b := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1 - ν)
    nlinarith
  have h2 : (1 - ν) * z ≤ A * Real.exp l * Real.exp V := by
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp V) (by positivity : 0 ≤ A * Real.exp l)
    linarith
  have h3 : z ≤ A * Real.exp (l + V + 2 * ν) := by
    calc z ≤ z * ((1 - ν) * Real.exp (2 * ν)) := le_mul_of_one_le_right hz.le h1
      _ = (1 - ν) * z * Real.exp (2 * ν) := by ring
      _ ≤ A * Real.exp l * Real.exp V * Real.exp (2 * ν) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have h4 := Real.log_le_log hz h3
  rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h4
  linarith

lemma sum_pow_four {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    (∑ a, y a) ^ 4 ≤ (Fintype.card ι : ℝ) ^ 3 * ∑ a, y a ^ 4 := by
  have h1 : (∑ a, y a) ^ 2 ≤ Fintype.card ι * ∑ a, y a ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ a, y a ^ 2) ^ 2 ≤ Fintype.card ι * ∑ a, (y a ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
  calc (∑ a, y a) ^ 4 = ((∑ a, y a) ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card ι * ∑ a, y a ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (Fintype.card ι : ℝ) ^ 2 * (∑ a, y a ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι * ∑ a, (y a ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by simp only [← pow_mul]; ring

/-- `j^(-3/2)`. -/
def sj (j : ℕ) : ℝ := (j : ℝ) ^ (-(3 / 2 : ℝ))

lemma sj_nonneg (j : ℕ) : 0 ≤ sj j := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma sj_sq (hj1 : 1 ≤ j) : sj j ^ 2 = ((j : ℝ)⁻¹) ^ 3 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  rw [sj, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hj0.le]
  norm_num

lemma sj_le (hj1 : 1 ≤ j) : sj j ≤ (j : ℝ)⁻¹ := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  rw [sj, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hj0 (by norm_num)

lemma tendsto_delta (D : ℝ) :
    Tendsto (fun n : ℕ => ∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), D * (((n : ℝ) ^ 2)⁻¹ + sj j))
      atTop (𝓝 0) := by
  have sm : Summable sj := Real.summable_nat_rpow.2 (by norm_num)
  have t1 : Tendsto (fun n : ℕ => |D| * (2 * (n : ℝ)⁻¹ + ∑' k, sj (k + bsize n))) atTop (𝓝 0) := by
    have a := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
    have b := (tendsto_sum_nat_add sj).comp tendsto_bsize
    have c := (a.add b).const_mul |D|
    simpa using c
  refine squeeze_zero_norm' ?_ t1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, ← mul_sum, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have nn : ∀ j : ℕ, 0 ≤ ((n : ℝ) ^ 2)⁻¹ + sj j := fun j => add_nonneg (by positivity) (sj_nonneg j)
  rw [abs_of_nonneg (sum_nonneg fun j _ => nn j)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => nn j).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add ?_ ?_
  · have c : ((Icc (bsize n) n).card : ℝ) ≤ 2 * n := by
      have : (Icc (bsize n) n).card ≤ 2 * n := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    field_simp
  · have dis : Disjoint (range (bsize n)) (Icc (bsize n) n) :=
      disjoint_left.2 fun x h1 h2 => by rw [mem_range] at h1; rw [mem_Icc] at h2; omega
    have h1 := sm.sum_le_tsum (range (bsize n) ∪ Icc (bsize n) n) fun j _ => sj_nonneg j
    rw [sum_union dis, ← sm.sum_add_tsum_nat_add (bsize n)] at h1
    linarith

end

end LatinSeq.MeanUpper
