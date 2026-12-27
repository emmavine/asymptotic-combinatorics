module

public import HamBip.Long.Count

/-!
# The size of the integral

`Iv π = ∫_0^1 F π`. For `π ≠ 1` with `s` points which are not fixed, `s · Iv π = 1 + sgn π + O(1/s)` (`Iv_asym`); `0 ≤ Iv π ≤ 1`, and
`Iv π ≥ 1/(s-1)!` if it is positive.
-/

@[expose] public section

namespace HamBip.LongC

open Finset Equiv

noncomputable section

/-! ## The products -/

/-- `∏ (a^l - (-b)^l)` and `∏ (a^l + b^l)`. -/
def pm' (a b : ℝ) (M : Multiset ℕ) : ℝ := (M.map fun l => a ^ l - (-b) ^ l).prod
def pp' (a b : ℝ) (M : Multiset ℕ) : ℝ := (M.map fun l => a ^ l + b ^ l).prod

section products
variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem abs_neg_pow_le (l : ℕ) : |(-b) ^ l| = b ^ l := by rw [abs_pow, abs_neg, abs_of_nonneg hb]

theorem pp'_ge (M : Multiset ℕ) : a ^ M.sum ≤ pp' a b M := by
  induction M using Multiset.induction_on with
  | empty => simp [pp']
  | cons l M ih =>
    unfold pp' at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) ih (by positivity) (by positivity)

/-- `|∏ (a^l - (-b)^l) - a^s| ≤ ∏ (a^l + b^l) - a^s`. -/
theorem pm'_close (M : Multiset ℕ) : |pm' a b M - a ^ M.sum| ≤ pp' a b M - a ^ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp [pm', pp']
  | cons l M ih =>
    have e1 : pm' a b (l ::ₘ M) = (a ^ l - (-b) ^ l) * pm' a b M := by unfold pm'; rw [Multiset.map_cons, Multiset.prod_cons]
    have e2 : pp' a b (l ::ₘ M) = (a ^ l + b ^ l) * pp' a b M := by unfold pp'; rw [Multiset.map_cons, Multiset.prod_cons]
    have hl := abs_neg_pow_le ha hb l
    rw [e1, e2, Multiset.sum_cons, pow_add]
    have e3 : (a ^ l - (-b) ^ l) * pm' a b M - a ^ l * a ^ M.sum = (a ^ l - (-b) ^ l) * (pm' a b M - a ^ M.sum) - (-b) ^ l * a ^ M.sum := by ring
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, hl, abs_of_nonneg (pow_nonneg ha M.sum)]
    have h1 : |a ^ l - (-b) ^ l| ≤ a ^ l + b ^ l := (abs_sub _ _).trans (by rw [hl, abs_of_nonneg (pow_nonneg ha l)])
    have h2 := mul_le_mul h1 ih (abs_nonneg _) (by positivity)
    linarith

/-- `a² (∏ (a^l + b^l) - a^s) ≤ (s/2) b² ∏ (a^l + b^l)` if all `l ≥ 2` and `b ≤ a`. -/
theorem pp'_close (hab : b ≤ a) (M : Multiset ℕ) (hM : ∀ l ∈ M, 2 ≤ l) :
    a ^ 2 * (pp' a b M - a ^ M.sum) ≤ (M.sum / 2 : ℝ) * b ^ 2 * pp' a b M := by
  induction M using Multiset.induction_on with
  | empty => simp [pp']
  | cons l M ih =>
    have ih := ih fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    have hl : 2 ≤ l := hM l (Multiset.mem_cons_self l M)
    have e2 : pp' a b (l ::ₘ M) = (a ^ l + b ^ l) * pp' a b M := by unfold pp'; rw [Multiset.map_cons, Multiset.prod_cons]
    have ge := pp'_ge ha hb M
    have P0 : 0 ≤ pp' a b M := (pow_nonneg ha _).trans ge
    -- `a² b^l ≤ b² a^l`
    have pw : a ^ 2 * b ^ l ≤ b ^ 2 * a ^ l := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [pow_add, pow_add]
      have := pow_le_pow_left₀ hb hab m
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ a ^ 2 * b ^ 2 by positivity)
      linarith
    rw [e2, Multiset.sum_cons, pow_add]
    have t1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ a ^ l + b ^ l by positivity)
    have t2 := mul_le_mul_of_nonneg_right pw (pow_nonneg ha M.sum)
    have t3 : a ^ l * a ^ M.sum ≤ (a ^ l + b ^ l) * pp' a b M :=
      mul_le_mul (le_add_of_nonneg_right (by positivity)) ge (by positivity) (by positivity)
    have t4 := mul_le_mul_of_nonneg_left t3 (sq_nonneg b)
    have t5 : (1 : ℝ) ≤ l / 2 := by have : (2 : ℝ) ≤ l := by exact_mod_cast hl
                                    linarith
    have t6 := mul_le_mul_of_nonneg_right t5 (show 0 ≤ b ^ 2 * ((a ^ l + b ^ l) * pp' a b M) by positivity)
    rw [Nat.cast_add]
    linarith [show a ^ 2 * ((a ^ l + b ^ l) * pp' a b M - a ^ l * a ^ M.sum) =
      (a ^ l + b ^ l) * (a ^ 2 * (pp' a b M - a ^ M.sum)) + a ^ 2 * b ^ l * a ^ M.sum by ring,
      show ((l : ℝ) + M.sum) / 2 * b ^ 2 * ((a ^ l + b ^ l) * pp' a b M) = l / 2 * (b ^ 2 * ((a ^ l + b ^ l) * pp' a b M)) +
        (a ^ l + b ^ l) * ((M.sum : ℝ) / 2 * b ^ 2 * pp' a b M) by ring]

/-- `(∏ (a^l + b^l))² ≤ (a² + b²)^s` if all `l ≥ 2`. -/
theorem pp'_sq (M : Multiset ℕ) (hM : ∀ l ∈ M, 2 ≤ l) : pp' a b M ^ 2 ≤ (a ^ 2 + b ^ 2) ^ M.sum := by
  have one : ∀ m, (a ^ (2 + m) + b ^ (2 + m)) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ (2 + m) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have key : (a ^ (2 + m + 1) + b ^ (2 + m + 1)) ^ 2 ≤ (a ^ (2 + m) + b ^ (2 + m)) ^ 2 * (a ^ 2 + b ^ 2) := by
        rw [pow_succ a, pow_succ b]
        set A := a ^ (2 + m)
        set B := b ^ (2 + m)
        have A0 : 0 ≤ A := by positivity
        have B0 : 0 ≤ B := by positivity
        nlinarith [mul_nonneg A0 B0, sq_nonneg (A * b - B * a), sq_nonneg (a - b), mul_nonneg (mul_nonneg A0 B0) (sq_nonneg (a - b)),
          mul_nonneg (sq_nonneg A) (sq_nonneg b), mul_nonneg (sq_nonneg B) (sq_nonneg a)]
      rw [← add_assoc, pow_succ (a ^ 2 + b ^ 2)]
      exact key.trans (mul_le_mul_of_nonneg_right ih (by positivity))
  induction M using Multiset.induction_on with
  | empty => simp [pp']
  | cons l M ih =>
    have ih := ih fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hM l (Multiset.mem_cons_self l M))
    have e2 : pp' a b ((2 + m) ::ₘ M) = (a ^ (2 + m) + b ^ (2 + m)) * pp' a b M := by
      unfold pp'; rw [Multiset.map_cons, Multiset.prod_cons]
    rw [e2, Multiset.sum_cons, pow_add _ (2 + m), mul_pow]
    exact mul_le_mul (one m) ih (sq_nonneg _) (by positivity)

end products

/-- The main pointwise estimate, `0 ≤ x ≤ 1/2`. -/
theorem pointwise {M : Multiset ℕ} (hM : ∀ l ∈ M, 2 ≤ l) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |pm' (1 - x) x M - (1 - x) ^ M.sum| ≤ 2 * M.sum * (x ^ 2 * (1 - x) ^ (M.sum / 2)) := by
  have ha : (0 : ℝ) ≤ 1 - x := by linarith
  have hab : x ≤ 1 - x := by linarith
  set P := pp' (1 - x) x M with hP
  have P0 : 0 ≤ P := (pow_nonneg ha _).trans (pp'_ge ha hx0 M)
  have h1 := pm'_close ha hx0 M
  have h2 := pp'_close ha hx0 hab M hM
  have h3 : P ≤ (1 - x) ^ (M.sum / 2) := by
    have s1 := pp'_sq ha hx0 M hM
    have s2 : (1 - x) ^ 2 + x ^ 2 ≤ 1 - x := by nlinarith
    have s3 : ((1 - x) ^ 2 + x ^ 2) ^ M.sum ≤ (1 - x) ^ M.sum := pow_le_pow_left₀ (by positivity) s2 _
    have s4 : (1 - x) ^ M.sum ≤ (1 - x) ^ (M.sum / 2 * 2) := pow_le_pow_of_le_one ha (by linarith) (Nat.div_mul_le_self _ _)
    rw [pow_mul] at s4
    exact le_of_sq_le_sq ((s1.trans s3).trans s4) (pow_nonneg ha _)
  have h4 : P - (1 - x) ^ M.sum ≤ 2 * M.sum * (x ^ 2 * P) := by
    have q : (1 / 4 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
    have d0 : 0 ≤ P - (1 - x) ^ M.sum := sub_nonneg.2 (pp'_ge ha hx0 M)
    have := mul_le_mul_of_nonneg_right q d0
    linarith
  refine h1.trans (h4.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (by positivity)
where
  le_of_sq_le_sq {u v : ℝ} (h : u ^ 2 ≤ v ^ 2) (hv : 0 ≤ v) : u ≤ v := abs_le_of_sq_le_sq' h hv |>.2

/-! ## The integrals -/

theorem int_pow (k : ℕ) : ∫ x in (0 : ℝ)..1, (1 - x) ^ k = 1 / (k + 1) := by
  have := intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ k) (a := 0) (b := 1) 1
  rw [this]; simp [integral_pow]

theorem int_pow_half (k : ℕ) : ∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ k = (1 - (1 / 2) ^ (k + 1)) / (k + 1) := by
  have := intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ k) (a := 0) (b := 1 / 2) 1
  rw [this]; rw [integral_pow]; norm_num

theorem int_sq (m : ℕ) : ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) ^ m = (2 : ℝ) / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
  have e : ∀ x : ℝ, x ^ 2 * (1 - x) ^ m = (1 - x) ^ m - 2 * (1 - x) ^ (m + 1) + (1 - x) ^ (m + 2) := fun x => by ring
  have c : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ => (1 - x) ^ k) MeasureTheory.volume 0 1 := fun k =>
    ((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1
  simp only [e]
  rw [intervalIntegral.integral_add ((c m).sub ((c (m + 1)).const_mul 2)) (c (m + 2)),
    intervalIntegral.integral_sub (c m) ((c (m + 1)).const_mul 2), intervalIntegral.integral_const_mul, int_pow, int_pow, int_pow]
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
  rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, show (m : ℝ) + 2 + 1 = m + 3 by ring]
  field_simp; ring

section perm
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `∫_0^1 F π`. -/
def Iv (π : Perm X) : ℝ := ∫ x in (0 : ℝ)..1, F π x

theorem F_pm (π : Perm X) (x : ℝ) : F π x = pm' (1 - x) x π.cycleType := F_eq π x

theorem F_symm (π : Perm X) (x : ℝ) : F π (1 - x) = ((Perm.sign π : ℤ) : ℝ) * F π x := by
  rw [F_eq, F_eq, Perm.sign_of_cycleType']
  have e : (((π.cycleType.map fun l => -(-1 : ℤˣ) ^ l).prod : ℤˣ) : ℤ) = (π.cycleType.map fun l => (-(-1 : ℤ) ^ l)).prod := by
    rw [← Units.coeHom_apply, ← Multiset.prod_hom, Multiset.map_map]; congr 1
  have e' : (((π.cycleType.map fun l => (-(-1 : ℤ) ^ l)).prod : ℤ) : ℝ) = (π.cycleType.map fun l => (-(-1 : ℝ) ^ l)).prod := by
    rw [Int.cast_multiset_prod, Multiset.map_map]
    congr 1; refine Multiset.map_congr rfl fun l _ => ?_; simp
  rw [e, e', ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun l _ => ?_
  rw [show 1 - (1 - x) = x by ring, neg_pow (1 - x), neg_pow x]
  have : (-1 : ℝ) ^ l * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(x ^ l)) * this

theorem Iv_half (π : Perm X) : Iv π = (1 + ((Perm.sign π : ℤ) : ℝ)) * ∫ x in (0 : ℝ)..(1 / 2), F π x := by
  have c : ∀ a b : ℝ, IntervalIntegrable (F π) MeasureTheory.volume a b := fun a b => (continuous_F π).intervalIntegrable a b
  have h := intervalIntegral.integral_comp_sub_left (F π) (a := 0) (b := 1 / 2) 1
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
  unfold Iv
  rw [← intervalIntegral.integral_add_adjacent_intervals (c 0 (1 / 2)) (c (1 / 2) 1), ← h]
  simp only [F_symm]
  rw [intervalIntegral.integral_const_mul]; ring

/-- **The size of the integral.** -/
theorem Iv_asym (π : Perm X) (hπ : π ≠ 1) :
    |π.support.card * Iv π - (1 + ((Perm.sign π : ℤ) : ℝ))| ≤ 70 / π.support.card := by
  set s := π.support.card with hs
  have hs2 : 2 ≤ s := by
    have := Perm.card_support_ne_one π
    have : s ≠ 0 := fun h => hπ (Perm.support_eq_empty_iff.1 (card_eq_zero.1 h))
    omega
  have s0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have sum : π.cycleType.sum = s := Perm.sum_cycleType π
  have hM : ∀ l ∈ π.cycleType, 2 ≤ l := fun l hl => Perm.two_le_of_mem_cycleType hl
  set J := ∫ x in (0 : ℝ)..(1 / 2), F π x with hJ
  have cF := continuous_F π
  have cp : ∀ k : ℕ, Continuous fun x : ℝ => (1 - x) ^ k := fun k => (continuous_const.sub continuous_id).pow k
  -- comparison with the integral of `(1 - x)^s`
  have h1 : |J - ∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ s| ≤ 32 / (s : ℝ) ^ 2 := by
    rw [hJ, ← intervalIntegral.integral_sub (cF.intervalIntegrable _ _) ((cp s).intervalIntegrable _ _)]
    have cg : Continuous fun x : ℝ => 2 * (s : ℝ) * (x ^ 2 * (1 - x) ^ (s / 2)) :=
      continuous_const.mul ((continuous_pow 2).mul (cp _))
    have b1 : |∫ x in (0 : ℝ)..(1 / 2), (F π x - (1 - x) ^ s)| ≤ ∫ x in (0 : ℝ)..(1 / 2), 2 * (s : ℝ) * (x ^ 2 * (1 - x) ^ (s / 2)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num) ((cF.sub (cp s)).abs.intervalIntegrable _ _) (cg.intervalIntegrable _ _) fun x hx => ?_
      have := pointwise hM hx.1 hx.2
      rw [sum] at this
      rw [F_pm]; exact this
    have b2 : ∫ x in (0 : ℝ)..(1 / 2), 2 * (s : ℝ) * (x ^ 2 * (1 - x) ^ (s / 2)) ≤ ∫ x in (0 : ℝ)..1, 2 * (s : ℝ) * (x ^ 2 * (1 - x) ^ (s / 2)) := by
      refine intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num) ?_ (cg.intervalIntegrable _ _)
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
      change (0 : ℝ) ≤ _; positivity
    refine b1.trans (b2.trans ?_)
    rw [intervalIntegral.integral_const_mul, int_sq]
    set m : ℝ := ((s / 2 : ℕ) : ℝ) with hm
    have hm2 : (s : ℝ) / 2 ≤ m + 1 := by
      have : s ≤ 2 * (s / 2) + 2 := by omega
      have : (s : ℝ) ≤ 2 * m + 2 := by rw [hm]; exact_mod_cast this
      linarith
    have q : (s / 2 : ℝ) ^ 3 ≤ (m + 1) * (m + 2) * (m + 3) := by
      have m0 : (0 : ℝ) ≤ m := by rw [hm]; positivity
      calc (s / 2 : ℝ) ^ 3 = s / 2 * (s / 2) * (s / 2) := by ring
        _ ≤ (m + 1) * (m + 2) * (m + 3) := by gcongr <;> linarith
    calc 2 * (s : ℝ) * (2 / ((m + 1) * (m + 2) * (m + 3))) ≤ 2 * s * (2 / (s / 2 : ℝ) ^ 3) := by gcongr
      _ = 32 / (s : ℝ) ^ 2 := by field_simp; norm_num
  -- the main integral
  have h2 : |s * (∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ s) - 1| ≤ 3 / s := by
    rw [int_pow_half]
    have pw : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / s := by
      have : (s : ℝ) ≤ 2 ^ (s + 1) := by
        have h : s < 2 ^ s := Nat.lt_two_pow_self
        have : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast h.le
        rw [pow_succ]; linarith [show (0 : ℝ) ≤ 2 ^ s by positivity]
      rw [one_div_pow]; exact one_div_le_one_div_of_le s0 this
    have e : (s : ℝ) * ((1 - (1 / 2) ^ (s + 1)) / (s + 1)) - 1 = -(1 / (s + 1) + s / (s + 1) * (1 / 2) ^ (s + 1)) := by field_simp; ring
    have pos : (0 : ℝ) ≤ 1 / (s + 1) + s / (s + 1) * (1 / 2) ^ (s + 1) := by positivity
    rw [e, abs_neg, abs_of_nonneg pos]
    have a1 : (1 : ℝ) / (s + 1) ≤ 1 / s := one_div_le_one_div_of_le s0 (by linarith)
    have a2 : (s : ℝ) / (s + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have a3 := mul_le_mul a2 pw (by positivity) zero_le_one
    calc _ ≤ 1 / (s : ℝ) + 1 * (1 / s) := add_le_add a1 a3
      _ ≤ 3 / s := by rw [one_mul, ← add_div]; gcongr; norm_num
  rw [Iv_half π, ← hJ]
  have sg : |1 + ((Perm.sign π : ℤ) : ℝ)| ≤ 2 := by
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> rw [h] <;> norm_num
  have e : (s : ℝ) * ((1 + ((Perm.sign π : ℤ) : ℝ)) * J) - (1 + ((Perm.sign π : ℤ) : ℝ)) =
      (1 + ((Perm.sign π : ℤ) : ℝ)) * (s * (J - ∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ s) + (s * (∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ s) - 1)) := by ring
  rw [e, abs_mul]
  have t : |(s : ℝ) * (J - ∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ s) + (s * (∫ x in (0 : ℝ)..(1 / 2), (1 - x) ^ s) - 1)| ≤ 35 / s := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos s0]
    have := mul_le_mul_of_nonneg_left h1 s0.le
    calc _ ≤ (s : ℝ) * (32 / (s : ℝ) ^ 2) + 3 / s := add_le_add this h2
      _ = 35 / s := by field_simp; norm_num
  calc _ ≤ 2 * (35 / (s : ℝ)) := mul_le_mul sg t (abs_nonneg _) zero_le_two
    _ = 70 / s := by ring

end perm

end

end HamBip.LongC
