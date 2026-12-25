module

public import OneFactorizations.GaussEstimate.Global

@[expose] public section

/-!
# Second order expansion of `log per` near the all-ones matrix
-/

namespace OneFactorizations.GaussEstimate

open Finset Equiv
open scoped Nat

noncomputable section

variable {k : ℕ}

/-! ## Counting permutations with prescribed values -/

lemma card_one_value (i j : Fin k) :
    (univ.filter fun σ : Perm (Fin k) => σ i = j).card * k = k ! := by
  have eq : ∀ j' : Fin k, (univ.filter fun σ : Perm (Fin k) => σ i = j').card =
      (univ.filter fun σ : Perm (Fin k) => σ i = j).card := by
    intro j'
    refine card_equiv (Equiv.mulLeft (swap j' j)) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, coe_mulLeft, Perm.mul_apply]
    constructor
    · rintro rfl; simp
    · intro h
      have := congrArg (swap j' j) h
      rwa [swap_apply_self, swap_apply_right] at this
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin k))))
    (t := (univ : Finset (Fin k))) (f := fun σ => σ i) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h, sum_congr rfl fun j' _ => eq j', sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm]

lemma card_two_values {i i' j j' : Fin k} (hi : i ≠ i') (hj : j ≠ j') :
    (univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j').card * (k * (k - 1)) = k ! := by
  set c := (univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j').card with hc
  have eq : ∀ l ∈ univ.erase j, ((univ.filter fun σ : Perm (Fin k) => σ i = j).filter
      fun σ => σ i' = l).card = c := by
    intro l hl
    rw [filter_filter, hc]
    have lj : l ≠ j := (mem_erase.1 hl).1
    refine card_equiv (Equiv.mulLeft (swap l j')) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, coe_mulLeft, Perm.mul_apply]
    have f : swap l j' j = j := swap_apply_of_ne_of_ne lj.symm hj
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, f], by rw [h2, swap_apply_left]⟩
    · rintro ⟨h1, h2⟩
      have a := congrArg (swap l j') h1
      have b := congrArg (swap l j') h2
      rw [swap_apply_self, f] at a
      rw [swap_apply_self, swap_apply_right] at b
      exact ⟨a, b⟩
  have h := card_eq_sum_card_fiberwise
    (s := univ.filter fun σ : Perm (Fin k) => σ i = j)
    (t := univ.erase j) (f := fun σ => σ i') (fun σ hσ => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ
      refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
      exact hi (σ.injective (hσ.trans e.symm)))
  rw [sum_congr rfl eq, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← card_one_value i j, h]
  ring

/-! ## First and second moments -/

/-- Total sum, row sums, column sums. -/
def tot (U : Mat k) : ℝ := ∑ p, U p
def rsum (U : Mat k) (i : Fin k) : ℝ := ∑ j, U (i, j)
def csum (U : Mat k) (j : Fin k) : ℝ := ∑ i, U (i, j)
def R2 (U : Mat k) : ℝ := ∑ i, rsum U i ^ 2
def C2 (U : Mat k) : ℝ := ∑ j, csum U j ^ 2

/-- The Hessian quadratic form of the exponent. -/
def Qf (U : Mat k) : ℝ :=
  sq U / k - (tot U ^ 2 - R2 U - C2 U + sq U) / (k * (k - 1)) + tot U ^ 2 / k ^ 2

lemma tot_eq_rsum (U : Mat k) : tot U = ∑ i, rsum U i := Fintype.sum_prod_type _

lemma sq_eq_sum (U : Mat k) : sq U = ∑ i, ∑ j, U (i, j) ^ 2 := Fintype.sum_prod_type _

lemma sum_perm_one (hk : 0 < k) (f : Fin k → ℝ) (i : Fin k) :
    ∑ σ : Perm (Fin k), f (σ i) = (k ! : ℝ) / k * ∑ j, f j := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← sum_fiberwise' univ (fun σ : Perm (Fin k) => σ i) f, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 1
  rw [eq_div_iff k0]
  exact_mod_cast card_one_value i j

lemma sum_perm_two (hk : 2 ≤ k) (f g : Fin k → ℝ) {i i' : Fin k} (hi : i ≠ i') :
    ∑ σ : Perm (Fin k), f (σ i) * g (σ i') =
      (k ! : ℝ) / (k * (k - 1)) * ((∑ j, f j) * (∑ j, g j) - ∑ j, f j * g j) := by
  have k0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  have k1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have fib : ∑ σ : Perm (Fin k), f (σ i) * g (σ i') =
      ∑ p : Fin k × Fin k,
        ((univ.filter fun σ : Perm (Fin k) => σ i = p.1 ∧ σ i' = p.2).card : ℝ) *
          (f p.1 * g p.2) := by
    rw [← sum_fiberwise' univ (fun σ : Perm (Fin k) => (σ i, σ i')) (fun p => f p.1 * g p.2)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_const, nsmul_eq_mul]
    simp only [Prod.ext_iff]
  have val : ∀ j j' : Fin k,
      ((univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j').card : ℝ) * (f j * g j') =
        (k ! : ℝ) / (k * (k - 1)) * (f j * g j' - if j = j' then f j * g j' else 0) := by
    intro j j'
    split_ifs with h
    · have : (univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j') = ∅ := by
        refine filter_eq_empty_iff.2 fun σ _ ⟨a, b⟩ => hi (σ.injective ?_)
        rw [a, b, h]
      rw [this]
      simp
    · have := card_two_values hi h
      have e : ((univ.filter fun σ : Perm (Fin k) => σ i = j ∧ σ i' = j').card : ℝ) =
          (k ! : ℝ) / (k * (k - 1)) := by
        rw [eq_div_iff (mul_ne_zero k0 k1)]
        have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [← h1]
        exact_mod_cast this
      rw [e, sub_zero]
  rw [fib, Fintype.sum_prod_type]
  simp only [val, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_mul]

lemma sum_s (hk : 0 < k) (U : Mat k) :
    ∑ σ : Perm (Fin k), ∑ i, U (i, σ i) = (k ! : ℝ) / k * tot U := by
  rw [sum_comm, tot_eq_rsum, mul_sum]
  exact sum_congr rfl fun i _ => sum_perm_one hk (fun j => U (i, j)) i

lemma sum_q (hk : 0 < k) (U : Mat k) :
    ∑ σ : Perm (Fin k), ∑ i, U (i, σ i) ^ 2 = (k ! : ℝ) / k * sq U := by
  rw [sum_comm, sq_eq_sum, mul_sum]
  exact sum_congr rfl fun i _ => sum_perm_one hk (fun j => U (i, j) ^ 2) i

lemma sum_s2 (hk : 2 ≤ k) (U : Mat k) :
    ∑ σ : Perm (Fin k), (∑ i, U (i, σ i)) ^ 2 =
      (k ! : ℝ) / k * sq U +
        (k ! : ℝ) / (k * (k - 1)) * (tot U ^ 2 - R2 U - C2 U + sq U) := by
  have k0 : 0 < k := by omega
  have e : ∀ σ : Perm (Fin k), (∑ i, U (i, σ i)) ^ 2 =
      ∑ i, U (i, σ i) ^ 2 + ∑ i, ∑ i' ∈ univ.erase i, U (i, σ i) * U (i', σ i') := by
    intro σ
    rw [pow_two, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_two, add_sum_erase _ (fun i' => U (i, σ i) * U (i', σ i')) (mem_univ i)]
  rw [sum_congr rfl fun σ _ => e σ, sum_add_distrib, sum_q k0]
  congr 1
  rw [sum_comm]
  have inner : ∀ i : Fin k, ∑ σ : Perm (Fin k), ∑ i' ∈ univ.erase i, U (i, σ i) * U (i', σ i') =
      (k ! : ℝ) / (k * (k - 1)) *
        ∑ i' ∈ univ.erase i, (rsum U i * rsum U i' - ∑ j, U (i, j) * U (i', j)) := by
    intro i
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i' hi' => ?_
    exact sum_perm_two hk (fun j => U (i, j)) (fun j => U (i', j)) (mem_erase.1 hi').1.symm
  rw [sum_congr rfl fun i _ => inner i, ← mul_sum]
  congr 1
  have off : ∀ F : Fin k → Fin k → ℝ, ∑ i, ∑ i' ∈ univ.erase i, F i i' =
      ∑ i, ∑ i', F i i' - ∑ i, F i i := by
    intro F
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_erase_eq_sub (mem_univ i)
  rw [off]
  simp only [sum_sub_distrib]
  have a : ∑ i, ∑ i', rsum U i * rsum U i' = tot U ^ 2 := by
    rw [← sum_mul_sum, tot_eq_rsum, pow_two]
  have b : ∑ i, rsum U i * rsum U i = R2 U := sum_congr rfl fun i _ => (pow_two _).symm
  have c : ∑ i, ∑ i', ∑ j, U (i, j) * U (i', j) = C2 U := by
    unfold C2 csum
    simp only [pow_two, sum_mul_sum]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  have d : ∑ i, ∑ j, U (i, j) * U (i, j) = sq U := by
    rw [sq_eq_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (pow_two _).symm
  rw [a, b, c, d]
  ring

/-! ## The expansion -/

lemma log_one_add_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at h
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h
  have e : Real.log (1 + u) - (u - u ^ 2 / 2) = -u + u ^ 2 / 2 + Real.log (1 + u) := by ring
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_nonneg (abs_nonneg u) 3
  nlinarith

/-- One permutation product. -/
lemma prod_one_add_bound (u : Fin k → ℝ) {ρ m : ℝ} (hρ : 0 ≤ ρ) (hm : m ≤ 1 / 10) (hρm : ρ ≤ m)
    (hu : ∀ i, |u i| ≤ ρ) (hq : ∑ i, u i ^ 2 ≤ ρ ^ 2) (hs : |∑ i, u i| ≤ m) :
    |∏ i, (1 + u i) - (1 + ∑ i, u i - (∑ i, u i ^ 2) / 2 + (∑ i, u i) ^ 2 / 2)| ≤ 5 * m ^ 3 := by
  set s := ∑ i, u i with hsdef
  set q := ∑ i, u i ^ 2 with hqdef
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have m0 : 0 ≤ m := hρ.trans hρm
  have pos : ∀ i, 0 < 1 + u i := fun i => by
    have := (abs_le.1 (hu i)).1
    linarith
  set z := ∑ i, Real.log (1 + u i) with hz
  have hP : ∏ i, (1 + u i) = Real.exp z := by
    rw [hz, Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (pos i)).symm
  have hz1 : |z - (s - q / 2)| ≤ 2 * ρ ^ 3 := by
    have e : z - (s - q / 2) = ∑ i, (Real.log (1 + u i) - (u i - u i ^ 2 / 2)) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_div]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ univ, |Real.log (1 + u i) - (u i - u i ^ 2 / 2)| ≤ 2 * ρ * u i ^ 2 := by
      intro i _
      refine (log_one_add_bound ((hu i).trans (by linarith))).trans ?_
      have : |u i| ^ 3 = |u i| * u i ^ 2 := by rw [← sq_abs (u i)]; ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _))
        (by norm_num)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, ← hqdef]
    have := mul_le_mul_of_nonneg_left hq hρ
    nlinarith
  have r2 : ρ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hρ hρm 2
  have r3 : ρ ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hρ hρm 3
  have m2 : m ^ 2 ≤ m / 10 := by nlinarith
  have m3 : m ^ 3 ≤ m / 100 := by nlinarith
  have hzs : |z - s| ≤ 7 / 10 * ρ ^ 2 := by
    have e : z - s = (z - (s - q / 2)) - q / 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ q / 2)]
    have : ρ ^ 3 ≤ ρ ^ 2 / 10 := by
      have := mul_le_mul_of_nonneg_left (hρm.trans hm) (sq_nonneg ρ)
      nlinarith
    linarith
  have habs : |z| ≤ 11 / 10 * m := by
    have e : z = (z - s) + s := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have h3 := Real.exp_bound (x := z) (habs.trans (by linarith)) (n := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h3
  norm_num at h3
  have h3' : |Real.exp z - (1 + z + z ^ 2 / 2)| ≤ 1 * m ^ 3 := by
    refine h3.trans ?_
    have := pow_le_pow_left₀ (abs_nonneg z) habs 3
    have : 0 ≤ m ^ 3 := by positivity
    nlinarith [pow_nonneg (abs_nonneg z) 3]
  have h4 : |(z ^ 2 - s ^ 2) / 2| ≤ 2 * m ^ 3 := by
    have e : z ^ 2 - s ^ 2 = (z - s) * (z + s) := by ring
    rw [e, abs_div, abs_mul, abs_two]
    have a : |z + s| ≤ 21 / 10 * m := (abs_add_le _ _).trans (by linarith)
    have b : |z - s| ≤ 7 / 10 * m ^ 2 := hzs.trans (by linarith)
    have := mul_le_mul b a (abs_nonneg _) (by positivity)
    have : 0 ≤ m ^ 3 := by positivity
    nlinarith
  have e : ∏ i, (1 + u i) - (1 + s - q / 2 + s ^ 2 / 2) =
      (Real.exp z - (1 + z + z ^ 2 / 2)) + (z - (s - q / 2)) + (z ^ 2 - s ^ 2) / 2 := by
    rw [hP]; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith [hz1]

set_option maxHeartbeats 1000000 in
theorem local_expansion (hk : 2 ≤ k) (U : Mat k) {ρ : ℝ} (hρ : 0 ≤ ρ) (hU : sq U ≤ ρ ^ 2)
    (hsmall : Real.sqrt k * ρ ≤ 1 / 10) :
    0 < per (1 + U) ∧
    |Real.log (per (1 + U) / k !) - ((2 * tot U + sq U) / (2 * k) - Qf U / 2)| ≤
      40 * (Real.sqrt k * ρ) ^ 3 := by
  set m := Real.sqrt k * ρ with hm
  have k0 : 0 < k := by omega
  have kR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have m0 : 0 ≤ m := by positivity
  have hρm : ρ ≤ m := by
    have : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.2 (by linarith)
    exact le_mul_of_one_le_left hρ this
  have hm2 : m ^ 2 = k * ρ ^ 2 := by
    rw [hm, mul_pow, Real.sq_sqrt (by positivity)]
  have hU1 : ∀ p, |U p| ≤ ρ := by
    intro p
    refine abs_le_of_sq_le_sq ?_ hρ
    exact (single_le_sum (f := fun p => U p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)).trans hU
  have hq : ∀ σ : Perm (Fin k), ∑ i, U (i, σ i) ^ 2 ≤ sq U := by
    intro σ
    rw [sq_eq_sum]
    exact sum_le_sum fun i _ => single_le_sum (f := fun j => U (i, j) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ (σ i))
  have hs : ∀ σ : Perm (Fin k), |∑ i, U (i, σ i)| ≤ m := by
    intro σ
    refine abs_le_of_sq_le_sq ?_ m0
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun i => U (i, σ i))
    rw [card_univ, Fintype.card_fin] at this
    rw [hm2]
    exact this.trans (mul_le_mul_of_nonneg_left ((hq σ).trans hU) (by positivity))
  have F0 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  set a := tot U / k with ha
  set Es2 := sq U / k + (tot U ^ 2 - R2 U - C2 U + sq U) / (k * (k - 1)) with hE
  set b := -(sq U / k) / 2 + Es2 / 2 with hb
  -- averages
  have E1 : (∑ σ : Perm (Fin k), ∑ i, U (i, σ i)) = k ! * a := by
    rw [sum_s k0, ha]; ring
  have E2 : (∑ σ : Perm (Fin k), (∑ i, U (i, σ i)) ^ 2) = k ! * Es2 := by
    rw [sum_s2 hk, hE]; ring
  have E3 : (∑ σ : Perm (Fin k), ∑ i, U (i, σ i) ^ 2) = k ! * (sq U / k) := by
    rw [sum_q k0]; ring
  have hcard : (univ : Finset (Perm (Fin k))).card = k ! := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have δbound : |per (1 + U) / (k ! : ℝ) - (1 + a + b)| ≤ 5 * m ^ 3 := by
    have h1 : ∀ σ ∈ (univ : Finset (Perm (Fin k))),
        |tp (1 + U) σ - (1 + ∑ i, U (i, σ i) - (∑ i, U (i, σ i) ^ 2) / 2 +
          (∑ i, U (i, σ i)) ^ 2 / 2)| ≤ 5 * m ^ 3 := by
      intro σ _
      exact prod_one_add_bound (fun i => U (i, σ i)) hρ hsmall hρm (fun i => hU1 _)
        ((hq σ).trans hU) (hs σ)
    have h2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h1)
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_const,
      ← sum_div, ← sum_div, sum_const, E1, E2, E3, hcard, nsmul_eq_mul, nsmul_eq_mul,
      mul_one] at h2
    have e : per (1 + U) / (k ! : ℝ) - (1 + a + b) =
        (per (1 + U) - (k ! + k ! * a - k ! * (sq U / k) / 2 + k ! * Es2 / 2)) / k ! := by
      rw [hb]; field_simp; ring
    rw [e, abs_div, abs_of_pos F0, div_le_iff₀ F0, mul_comm (5 * m ^ 3)]
    exact h2
  have ha1 : |a| ≤ m := by
    rw [ha, ← mul_div_cancel_left₀ (tot U) F0.ne']
    have : (k ! : ℝ) * tot U / k ! / k = (∑ σ : Perm (Fin k), ∑ i, U (i, σ i)) / k ! := by
      rw [E1, ha]; field_simp
    rw [this, abs_div, abs_of_pos F0, div_le_iff₀ F0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun σ _ => hs σ).trans_eq ?_)
    rw [sum_const, hcard, nsmul_eq_mul, mul_comm]
  have r2 : ρ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hρ hρm 2
  have hsqk : 0 ≤ sq U / k ∧ sq U / k ≤ m ^ 2 := by
    refine ⟨div_nonneg (sq_nonneg' _) (by positivity), ?_⟩
    refine le_trans ?_ (hU.trans r2)
    exact div_le_self (sq_nonneg' _) (by linarith)
  have hE2 : 0 ≤ Es2 ∧ Es2 ≤ m ^ 2 := by
    have h0 : 0 ≤ (k ! : ℝ) * Es2 := E2 ▸ sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨nonneg_of_mul_nonneg_right h0 F0, le_of_mul_le_mul_left ?_ F0⟩
    rw [← E2]
    refine (sum_le_sum (g := fun _ => m ^ 2) fun σ _ => ?_).trans_eq ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs σ) 2
    · rw [sum_const, hcard, nsmul_eq_mul]
  have hb1 : |b| ≤ m ^ 2 / 2 := by
    rw [hb, abs_le]
    constructor <;> linarith [hsqk.1, hsqk.2, hE2.1, hE2.2]
  set D := per (1 + U) / (k ! : ℝ) - 1 with hD
  have m2 : m ^ 2 ≤ m / 10 := by nlinarith
  have m3 : m ^ 3 ≤ m ^ 2 / 10 := by
    have := mul_le_mul_of_nonneg_left hsmall (sq_nonneg m)
    nlinarith
  have m30 : 0 ≤ m ^ 3 := by positivity
  have hDab : |D - (a + b)| ≤ 5 * m ^ 3 := by
    have e : D - (a + b) = per (1 + U) / (k ! : ℝ) - (1 + a + b) := by rw [hD]; ring
    rw [e]; exact δbound
  have hDa : |D - a| ≤ m ^ 2 := by
    have e : D - a = (D - (a + b)) + b := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hDm : |D| ≤ 11 / 10 * m := by
    have e : D = (D - a) + a := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hD1 : 0 < 1 + D := by
    have := (abs_le.1 hDm).1
    linarith
  have e1 : per (1 + U) / k ! = 1 + D := by rw [hD]; ring
  refine ⟨?_, ?_⟩
  · have : 0 < per (1 + U) / k ! := e1 ▸ hD1
    exact (div_pos_iff_of_pos_right F0).1 this
  have hlog := log_one_add_bound (u := D) (hDm.trans (by linarith))
  have hcube : |D| ^ 3 ≤ 2 * m ^ 3 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hDm 3).trans ?_
    nlinarith
  have hsqd : |(D ^ 2 - a ^ 2) / 2| ≤ 2 * m ^ 3 := by
    have e : D ^ 2 - a ^ 2 = (D - a) * (D + a) := by ring
    rw [e, abs_div, abs_mul, abs_two]
    have h : |D + a| ≤ 21 / 10 * m := (abs_add_le _ _).trans (by linarith)
    have := mul_le_mul hDa h (abs_nonneg _) (by positivity)
    nlinarith
  have target : (2 * tot U + sq U) / (2 * k) - Qf U / 2 = a + b - a ^ 2 / 2 := by
    have k1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have kne : (k : ℝ) ≠ 0 := by linarith
    unfold Qf
    rw [ha, hb, hE]
    field_simp
    ring
  rw [e1, target]
  have e2 : Real.log (1 + D) - (a + b - a ^ 2 / 2) =
      (Real.log (1 + D) - (D - D ^ 2 / 2)) + (D - (a + b)) + -((D ^ 2 - a ^ 2) / 2) := by ring
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  linarith

end

end OneFactorizations.GaussEstimate
