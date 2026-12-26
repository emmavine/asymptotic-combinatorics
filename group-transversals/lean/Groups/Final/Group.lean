module

public import Groups.Final.Upper
public import Groups.General

/-!
# `StepCompletionGroup` and `StepCountGroup`
-/

@[expose] public section

namespace Groups.GroupProof

open Finset
open scoped Classical

theorem stepCompletionGroup : StepCompletionGroup := by
  intro upper core paths
  obtain ⟨c, c0, Ck, core⟩ := core
  refine ⟨min c (1 / 4), lt_min c0 (by norm_num), fun K => ?_⟩
  obtain ⟨Cp, n1, hp⟩ := paths Ck
  obtain ⟨Cl, n2, hl⟩ := core Cp K
  obtain ⟨Cu, hu⟩ := upper K
  refine ⟨max |Cl| |Cu|, max (max n1 n2) 1, fun G _ _ ι _ E U hn gaps bal => ?_⟩
  have n1' : n1 ≤ Fintype.card G := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hn
  have n2' : n2 ≤ Fintype.card G := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hn
  have npos : 1 ≤ Fintype.card G := le_trans (le_max_right _ _) hn
  set M := grModel G with hM
  have S : Setting M K E U := by
    refine ⟨gaps.card, fun v => ?_, fun v => ?_, fun i k => ?_, fun i => ?_⟩
    · have h := gaps.name v
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype] at h
      unfold Model.deg
      convert h using 2
      ext e
      simp only [mem_filter, mem_compl, mem_univ, true_and]
      rfl
    · have h := gaps.name v
      have q := gaps.name_le v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at q
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype] at h
      refine le_trans (le_of_eq ?_) q
      unfold Model.deg
      convert h using 2
      ext e
      simp only [mem_filter, mem_compl, mem_univ, true_and]
      rfl
    · convert gaps.kind i k
    · convert gaps.kind_le i
  have B : Balanced M U := by
    intro i
    have h := bal i
    unfold ProdBalanced at h
    have h' := congrArg Additive.ofMul h
    simp only [ofMul_mul, ofMul_prod] at h'
    have split : ∑ v ∈ U i, M.lab v =
        ∑ v ∈ (U i).filter (fun v => v.1 = 0), Additive.ofMul (Abelianization.of v.2) +
        ∑ v ∈ (U i).filter (fun v => v.1 = 1), Additive.ofMul (Abelianization.of v.2) -
        ∑ v ∈ (U i).filter (fun v => v.1 = 2), Additive.ofMul (Abelianization.of v.2) := by
      change ∑ v ∈ U i, (if v.1 = 2 then -Additive.ofMul (Abelianization.of v.2)
        else Additive.ofMul (Abelianization.of v.2)) = _
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨k, x⟩ := v
      fin_cases k <;> simp
    have s : M.sigma = ∑ g : G, Additive.ofMul (Abelianization.of g) := rfl
    have h'' : ∑ v ∈ (U i).filter (fun v => v.1 = 0), Additive.ofMul (Abelianization.of v.2) +
        ∑ v ∈ (U i).filter (fun v => v.1 = 1), Additive.ofMul (Abelianization.of v.2) =
        ∑ v ∈ (U i).filter (fun v => v.1 = 2), Additive.ofMul (Abelianization.of v.2) +
        ∑ g : G, Additive.ofMul (Abelianization.of g) := by convert h'
    rw [split, s, h'']
    exact add_sub_cancel_left _ _
  obtain ⟨num, low⟩ := hl M n2' (hp G n1') ι E U S B
  have up := hu M ι E U S num
  have e : numCompletions M.L E U = numCompletions (fun x y : G => x * y) E U := rfl
  have nM : M.n = Fintype.card G := rfl
  rw [e, nM] at low up
  unfold EstimateN
  have nR : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast npos
  have p1 : (Fintype.card G : ℝ) ^ (2 - c) ≤ (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_left c (1 / 4)])
  have p2 : (Fintype.card G : ℝ) ^ (2 - 1 / 4 : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_right c (1 / 4)])
  have q1 : Cl * (Fintype.card G : ℝ) ^ (2 - c) ≤
      max |Cl| |Cu| * (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_abs_self _).trans (le_max_left _ _)) p1 (by positivity)
      ((abs_nonneg _).trans (le_max_left _ _))
  have q2 : Cu * (Fintype.card G : ℝ) ^ (2 - 1 / 4 : ℝ) ≤
      max |Cl| |Cu| * (Fintype.card G : ℝ) ^ (2 - min c (1 / 4)) :=
    mul_le_mul ((le_abs_self _).trans (le_max_right _ _)) p2 (by positivity)
      ((abs_nonneg _).trans (le_max_left _ _))
  rw [abs_le]
  constructor <;> linarith

theorem stepCountGroup : StepCountGroup := by
  intro h
  obtain ⟨c, c0, h⟩ := h
  obtain ⟨C, n0, h⟩ := h 0
  refine ⟨min c (1 / 2), lt_min c0 (by norm_num), |C| + 2, n0, fun G _ _ hn sum => ?_⟩
  set n := Fintype.card G with hndef
  have npos : 0 < n := Fintype.card_pos
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast npos
  have gaps : Gaps 0 (fun x y : G => x * y) (univ : Finset (G × G)) (fun _ : Fin n => ∅) := by
    have z : ∀ v : Name G, Nat.card {i : Fin n // v ∈ (∅ : Finset (Name G))} = 0 := fun v => by
      have : IsEmpty {i : Fin n // v ∈ (∅ : Finset (Name G))} := ⟨fun i => notMem_empty _ i.2⟩
      exact Nat.card_of_isEmpty
    refine ⟨by rw [Fintype.card_fin], fun v => ?_, fun v => (z v).le, fun i k => by simp, fun i => by simp⟩
    have : IsEmpty {c : G × G // c ∉ (univ : Finset (G × G)) ∧ nm (fun x y : G => x * y) c v.1 = v.2} :=
      ⟨fun c => c.2.1 (mem_univ _)⟩
    rw [z, Nat.card_of_isEmpty]
  have bal : ∀ i : Fin n, ProdBalanced (G := G) ((fun _ : Fin n => ∅) i) := by
    intro i
    unfold ProdBalanced
    simp [sum]
  have hcount : numCompletions (fun x y : G => x * y) (univ : Finset (G × G)) (fun _ : Fin n => ∅) =
      numDecomp (fun x y : G => x * y) * n.factorial := UpperCor.count _
  have est := h G (Fin n) univ (fun _ => ∅) hn gaps bal
  unfold EstimateN at est
  rw [← hndef, hcount] at est
  unfold Estimate
  rw [Nat.card_eq_fintype_card, ← hndef]
  set D := numDecomp (fun x y : G => x * y) with hD
  have p1 : (n : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - min c (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_left c (1 / 2)])
  have P0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 2)) := by positivity
  have fact : Real.log (n.factorial : ℝ) ≤ 2 * (n : ℝ) ^ (2 - min c (1 / 2)) := by
    have n0' : (0 : ℝ) < n := by linarith
    have a : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have b := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) a
    rw [Real.log_pow] at b
    have l : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have q := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos n0' (1 / 2 : ℝ))
      rw [Real.log_rpow n0'] at q
      linarith
    have m := mul_le_mul_of_nonneg_left l n0'.le
    have e : (n : ℝ) * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have : (n : ℝ) ^ (3 / 2 : ℝ) = n * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add n0', Real.rpow_one]
      rw [this]; ring
    have r : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 - min c (1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le nR (by linarith [min_le_right c (1 / 2)])
    linarith
  have fact0 : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_natCast_nonneg _
  have main : C * (n : ℝ) ^ (2 - c) ≤ |C| * (n : ℝ) ^ (2 - min c (1 / 2)) :=
    mul_le_mul (le_abs_self _) p1 (by positivity) (abs_nonneg _)
  have e : (|C| + 2) * (n : ℝ) ^ (2 - min c (1 / 2)) =
      |C| * (n : ℝ) ^ (2 - min c (1 / 2)) + 2 * (n : ℝ) ^ (2 - min c (1 / 2)) := by ring
  rw [e]
  rcases Nat.eq_zero_or_pos D with z | z
  · rw [z, Nat.zero_mul] at est
    rw [z]
    have q : C * (n : ℝ) ^ (2 - c) ≤ |C| * (n : ℝ) ^ (2 - min c (1 / 2)) + 2 * (n : ℝ) ^ (2 - min c (1 / 2)) := by
      linarith
    exact le_trans (by convert est) q
  have s : Real.log ((D * n.factorial : ℕ) : ℝ) = Real.log D + Real.log (n.factorial : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast z.ne') (by exact_mod_cast (Nat.factorial_pos n).ne')]
  rw [s] at est
  have a := abs_le.1 est
  rw [abs_le]
  constructor <;> linarith [a.1, a.2]

end Groups.GroupProof
